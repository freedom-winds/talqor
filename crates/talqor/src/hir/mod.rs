//! HIR — High-level Intermediate Representation
//!
//! Responsibilities (ADR 0012 / Milestone 1B):
//! - Lexical name resolution and session-scoped symbol environments (zero thread-local globals)
//! - Structured static type resolution (`list[T]`, nominal `Class(Name)`, nullable `T?`)
//! - Flow-sensitive non-null narrowing and explicit cast lowering
//! - Table-driven stdlib intrinsics and cross-module import resolution
//! - Fail-fast static type checking with exact source `Span` diagnostics

mod closures;
mod intrinsics;
mod lower;
mod modules;
mod nodes;
mod ty;

pub use nodes::{
    HirClass, HirExpr, HirExternFunction, HirField, HirFunction, HirLowering, HirModule, HirParam,
    HirStmt, ModuleResolutionContext, ResolvedPackageEnvironment, ResolvedPackageModule,
};
pub use ty::TyKind;

#[cfg(test)]
mod tests {
    use super::modules::ModuleSource;
    use super::*;
    use crate::ast;
    use crate::common::{DiagnosticBag, Span};
    use std::fs;
    use std::path::PathBuf;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn unique_temp_dir(label: &str) -> PathBuf {
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time before unix epoch")
            .as_nanos();
        std::env::temp_dir().join(format!(
            "talqor-resolver-{}-{}-{}",
            std::process::id(),
            label,
            stamp
        ))
    }

    fn source_to_hir(src: &str) -> HirModule {
        let (program, diag) = crate::parser::parse(src);
        assert!(
            !diag.has_errors(),
            "parse errors: {}",
            diag.format(src, "<test>")
        );
        HirLowering::new_with_module_context(None)
            .lower(&program)
            .unwrap_or_else(|d| panic!("HIR errors: {}", d.format(src, "<test>")))
    }

    fn expect_hir_err(src: &str) -> DiagnosticBag {
        let (program, diag) = crate::parser::parse(src);
        assert!(
            !diag.has_errors(),
            "unexpected parse errors: {}",
            diag.format(src, "<test>")
        );
        let bag = HirLowering::new_with_module_context(None)
            .lower(&program)
            .expect_err(&format!("expected HIR error for:\n{}", src));
        assert!(bag.has_errors());
        for d in &bag.diagnostics {
            assert!(
                d.span.start > 0 || d.span.end > 0,
                "diagnostic must carry an exact non-dummy Span, got {:?} for '{}'",
                d.span,
                d.message
            );
        }
        bag
    }

    #[test]
    fn package_environment_is_consulted_before_extra_roots() {
        let root = unique_temp_dir("package-env");
        let extra_root = root.join("extra");
        let package_root = root.join("package");
        fs::create_dir_all(&extra_root).unwrap();
        fs::create_dir_all(&package_root).unwrap();

        let extra_source = "export who;\ndef func who() -> Number.int64 { return 1; }\n";
        let package_source = "export who;\ndef func who() -> Number.int64 { return 2; }\n";
        fs::write(extra_root.join("tool.tq"), extra_source).unwrap();

        let mut package_env = ResolvedPackageEnvironment::new();
        package_env.insert_module(
            "tool",
            ResolvedPackageModule::new(package_source, "<package>/tool.tq", "package:tool")
                .with_base_dir(&package_root),
        );

        let lowering = HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None)
                .with_extra_search_root(&extra_root)
                .with_package_env(package_env),
        );

        let module_path = vec![ast::Spanned::new("tool".to_string(), Span::new(0, 4))];
        let module_source = lowering
            .resolve_module_source(&module_path)
            .expect("module should resolve");

        match module_source {
            ModuleSource::Package {
                source,
                display_path,
                canonical_id,
                base_dir,
            } => {
                assert_eq!(source, package_source);
                assert_eq!(display_path, "<package>/tool.tq");
                assert_eq!(canonical_id, "package:tool");
                assert_eq!(base_dir, Some(package_root.clone()));
            }
            other => panic!("expected package module, got {:?}", other),
        }

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn embedded_stdlib_still_wins_over_extra_roots() {
        let root = unique_temp_dir("stdlib-priority");
        let extra_root = root.join("extra");
        fs::create_dir_all(&extra_root).unwrap();
        fs::write(extra_root.join("math.tq"), "export custom;\n").unwrap();

        let lowering = HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None).with_extra_search_root(&extra_root),
        );
        let module_path = vec![ast::Spanned::new("math".to_string(), Span::new(0, 4))];
        let module_source = lowering
            .resolve_module_source(&module_path)
            .expect("stdlib module should resolve");

        match module_source {
            ModuleSource::Embedded { virtual_name, .. } => {
                assert_eq!(virtual_name, "<stdlib>/math.tq");
            }
            other => panic!("expected embedded stdlib module, got {:?}", other),
        }

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn range_for_lowers_to_dedicated_hir_node() {
        let hir = source_to_hir(
            r#"
            let limit = 10;
            let step = 2;
            for i in range(2, limit, step) run {
                print(i);
            }
            "#,
        );

        match hir.main_body.as_slice() {
            [HirStmt::Let { .. }, HirStmt::Let { .. }, HirStmt::ForRange {
                var,
                start,
                stop,
                step,
                ..
            }] => {
                assert_eq!(var, "i");
                assert!(matches!(start, HirExpr::IntLit(2)));
                assert!(matches!(stop, HirExpr::Var { name, .. } if name == "limit"));
                assert!(matches!(step, HirExpr::Var { name, .. } if name == "step"));
            }
            other => panic!("expected dedicated ForRange, got {:?}", other),
        }
    }

    #[test]
    fn non_range_for_remains_generic_iterable_loop() {
        let hir = source_to_hir(
            r#"
            let items = [1, 2, 3];
            for item in items run {
                print(item);
            }
            "#,
        );

        match hir.main_body.as_slice() {
            [HirStmt::Let { .. }, HirStmt::For {
                var,
                var_ty,
                iterable,
                ..
            }] => {
                assert_eq!(var, "item");
                assert_eq!(*var_ty, TyKind::Int64);
                assert!(matches!(iterable, HirExpr::Var { name, .. } if name == "items"));
            }
            other => panic!("expected generic For, got {:?}", other),
        }
    }

    #[test]
    fn unescape_handles_multibyte_and_malformed_literals_without_panicking() {
        let lowering = HirLowering::new_with_module_context(None);

        assert_eq!(lowering.unescape_string("\"hello\\nworld\""), "hello\nworld");
        assert_eq!(lowering.unescape_string("\"中文\\t🚀\""), "中文\t🚀");
        assert_eq!(lowering.unescape_string("\"\""), "");
        assert_eq!(lowering.unescape_char("'a'"), 'a');
        assert_eq!(lowering.unescape_char("'\\n'"), '\n');
        assert_eq!(lowering.unescape_char("'中'"), '中');
        assert_eq!(lowering.unescape_char("''"), '\0');

        assert_eq!(lowering.unescape_string("\"中"), "中");
        assert_eq!(lowering.unescape_string("\"中文"), "中文");
        assert_eq!(lowering.unescape_string("中\""), "中");
        assert_eq!(lowering.unescape_string("中"), "中");
        assert_eq!(lowering.unescape_string("\""), "");
        assert_eq!(lowering.unescape_string(""), "");

        assert_eq!(lowering.unescape_char("'中"), '中');
        assert_eq!(lowering.unescape_char("中'"), '中');
        assert_eq!(lowering.unescape_char("中"), '中');
        assert_eq!(lowering.unescape_char("'"), '\0');
        assert_eq!(lowering.unescape_char(""), '\0');

        for bad_src in ["let s = \"中文", "let c = '中"] {
            let (program, diag) = crate::parser::parse(bad_src);
            assert!(
                diag.has_errors(),
                "expected lex/parse diagnostic for {bad_src:?}"
            );
            let _ = HirLowering::new_with_module_context(None).lower(&program);
        }
    }

    #[test]
    fn half_open_range_lowers_to_for_range() {
        let hir = source_to_hir(
            r#"
            let n = 8
            for i in 0..n {
                print(i)
            }
            "#,
        );

        match hir.main_body.as_slice() {
            [HirStmt::Let { .. }, HirStmt::ForRange {
                var,
                start,
                stop,
                step,
                ..
            }] => {
                assert_eq!(var, "i");
                assert!(matches!(start, HirExpr::IntLit(0)));
                assert!(matches!(stop, HirExpr::Var { name, .. } if name == "n"));
                assert!(matches!(step, HirExpr::IntLit(1)));
            }
            other => panic!("expected ForRange from 0..n, got {:?}", other),
        }
    }

    #[test]
    fn compound_assignments_evaluate_side_effecting_targets_once() {
        let hir = source_to_hir(
            r#"
            class Boxed {
                val = 10
            }
            fn get_box() -> Boxed {
                return Boxed()
            }
            fn idx() -> int {
                return 0
            }
            let x = 5
            x += 3
            x -= 2
            let f = 1.5
            f *= 2
            let arr = [10, 20]
            arr[idx()] += 1
            get_box().val += 7
            "#,
        );

        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Assign {
                name,
                value: HirExpr::Binary { op: ast::BinaryOp::Add, ty: TyKind::Int64, .. }
            } if name == "x"
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Assign {
                name,
                value: HirExpr::Binary { op: ast::BinaryOp::Mul, ty: TyKind::Float64, .. }
            } if name == "f"
        )));

        let mut idx_calls = 0usize;
        let mut box_calls = 0usize;
        fn count_calls_expr(expr: &HirExpr, idx_calls: &mut usize, box_calls: &mut usize) {
            match expr {
                HirExpr::Call { func, args, .. } => {
                    if func == "idx" {
                        *idx_calls += 1;
                    }
                    if func == "get_box" {
                        *box_calls += 1;
                    }
                    for a in args {
                        count_calls_expr(a, idx_calls, box_calls);
                    }
                }
                HirExpr::Binary { left, right, .. } => {
                    count_calls_expr(left, idx_calls, box_calls);
                    count_calls_expr(right, idx_calls, box_calls);
                }
                HirExpr::IndexGet { object, index, .. } => {
                    count_calls_expr(object, idx_calls, box_calls);
                    count_calls_expr(index, idx_calls, box_calls);
                }
                HirExpr::FieldGet { object, .. } => {
                    count_calls_expr(object, idx_calls, box_calls);
                }
                _ => {}
            }
        }
        for stmt in &hir.main_body {
            match stmt {
                HirStmt::Let { init, .. } => count_calls_expr(init, &mut idx_calls, &mut box_calls),
                HirStmt::IndexAssign {
                    object,
                    index,
                    value,
                    ..
                } => {
                    count_calls_expr(object, &mut idx_calls, &mut box_calls);
                    count_calls_expr(index, &mut idx_calls, &mut box_calls);
                    count_calls_expr(value, &mut idx_calls, &mut box_calls);
                }
                HirStmt::FieldAssign { object, value, .. } => {
                    count_calls_expr(object, &mut idx_calls, &mut box_calls);
                    count_calls_expr(value, &mut idx_calls, &mut box_calls);
                }
                _ => {}
            }
        }
        assert_eq!(idx_calls, 1, "arr[idx()] += 1 must evaluate idx() once");
        assert_eq!(
            box_calls, 1,
            "get_box().val += 7 must evaluate get_box() once"
        );
    }

    #[test]
    fn list_fill_lowers_to_hir_list_fill_with_list_ty() {
        let hir = source_to_hir("let n = 4\nlet xs = [7; n]\n");
        match hir.main_body.as_slice() {
            [HirStmt::Let { .. }, HirStmt::Let { name, ty, init }] => {
                assert_eq!(name, "xs");
                assert_eq!(*ty, TyKind::list_of(TyKind::Int64));
                assert!(matches!(
                    init,
                    HirExpr::ListFill { value, count, elem_ty }
                        if matches!(value.as_ref(), HirExpr::IntLit(7))
                            && matches!(count.as_ref(), HirExpr::Var { name, .. } if name == "n")
                            && *elem_ty == TyKind::Int64
                ));
            }
            other => panic!("expected ListFill Let, got {:?}", other),
        }
    }

    #[test]
    fn enum_discriminants_imports_and_diagnostics_work() {
        let pkg_src = "export Mode\nenum Mode { Fast = 4, Safe }\n";
        let mut package_env = ResolvedPackageEnvironment::new();
        package_env.insert_module(
            "modes",
            ResolvedPackageModule::new(pkg_src, "<package>/modes.tq", "package:modes"),
        );

        let src = r#"
            from modes import Mode
            enum Color {
                Red,
                Green = 10,
                Blue,
                Neg = -2,
            }
            fn pick(c: Color, m: Mode) -> int {
                return c + m
            }
            let a = Color.Red
            let b = Color.Green
            let c = Color.Blue
            let d = Color.Neg
            let e = Mode.Safe
        "#;
        let (program, parse_diag) = crate::parser::parse(src);
        assert!(!parse_diag.has_errors());
        let hir = HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None).with_package_env(package_env),
        )
        .lower(&program)
        .expect("enum HIR lowering should succeed");

        let pick = hir.functions.iter().find(|f| f.name == "pick").unwrap();
        assert_eq!(pick.params[0].ty, TyKind::Int64);
        assert_eq!(pick.params[1].ty, TyKind::Int64);

        let expected = [("a", 0), ("b", 10), ("c", 11), ("d", -2), ("e", 5)];
        for (var_name, disc) in expected {
            assert!(
                hir.main_body.iter().any(|s| matches!(
                    s,
                    HirStmt::Let { name, init: HirExpr::IntLit(v), .. }
                        if name == var_name && *v == disc
                )),
                "expected {var_name} == {disc} in {:?}",
                hir.main_body
            );
        }

        let err = expect_hir_err("enum Color { Red }\nlet x = Color.Missing\n");
        assert!(err
            .diagnostics
            .iter()
            .any(|d| d.message.contains("has no variant 'Missing'")));

        let payload_err = expect_hir_err("enum Shape { Circle(float) }\n");
        assert!(payload_err.diagnostics.iter().any(|d| {
            d.message
                .contains("enum payload variants are not supported yet (scheduled for Phase 4)")
        }));
    }

    #[test]
    fn short_types_and_list_type_arg_validation_work() {
        let hir = source_to_hir(
            r#"
            struct Pair { a: int, b: float }
            enum Flag { Off, On }
            fn check(
                a: int,
                b: i64,
                c: u8,
                d: float,
                e: f32,
                f: bool,
                g: str,
                h: list[int],
                i: vec,
                j: dict,
                k: tuple,
                l: tensor,
                m: Flag,
                n: Pair,
            ) -> none {
                return none
            }
            "#,
        );
        let check = hir.functions.iter().find(|f| f.name == "check").unwrap();
        let param_tys: Vec<TyKind> = check.params.iter().map(|p| p.ty.clone()).collect();
        assert_eq!(
            param_tys,
            vec![
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Float64,
                TyKind::Float64,
                TyKind::Bool,
                TyKind::String,
                TyKind::list_of(TyKind::Int64),
                TyKind::Vector,
                TyKind::Dict,
                TyKind::Tuple,
                TyKind::Tensor,
                TyKind::Int64,
                TyKind::Class("Pair".to_string()),
            ]
        );
        assert_eq!(check.return_ty, TyKind::None);

        let err = expect_hir_err("fn bad(xs: list[NoSuchType]) { print(len(xs)) }\n");
        assert!(err
            .diagnostics
            .iter()
            .any(|d| d.message.contains("NoSuchType")));
    }

    #[test]
    fn field_and_return_type_inference_and_constructor_sugar_work() {
        let hir = source_to_hir(
            r#"
            class Counter {
                count = 0
                label = ""
                fn _init(label: str) {
                    self.label = label
                }
                fn inc() {
                    self.count += 1
                    return self.count
                }
                fn describe() {
                    return self.label
                }
            }

            fn double(x: int) {
                return x * 2
            }

            fn clamp(x: float) {
                if x < 0.0 {
                    return 0
                }
                return x
            }

            fn clamp_hi(x: float) {
                if x < 1.0 {
                    return x
                }
                return 1
            }

            fn noop(x: int) {
                if x < 0 {
                    return
                }
                print(x)
            }

            let c = Counter("ticks")
            let next_val = c.inc()
            let name = c.describe()
            let doubled = double(next_val)
            let clamped = clamp(-2.5)
            "#,
        );

        let counter = hir.classes.iter().find(|c| c.name == "Counter").unwrap();
        assert_eq!(counter.fields[0].name, "count");
        assert_eq!(counter.fields[0].ty, TyKind::Int64);
        assert!(matches!(counter.fields[0].default, Some(HirExpr::IntLit(0))));
        assert_eq!(counter.fields[1].name, "label");
        assert_eq!(counter.fields[1].ty, TyKind::String);
        assert!(matches!(
            counter.fields[1].default,
            Some(HirExpr::StringLit(ref s)) if s.is_empty()
        ));
        assert_eq!(
            counter.init_method.as_ref().unwrap().return_ty,
            TyKind::Void
        );

        let inc_fn = hir
            .functions
            .iter()
            .find(|f| f.name == "Counter_inc")
            .unwrap();
        assert_eq!(inc_fn.return_ty, TyKind::Int64);
        let desc_fn = hir
            .functions
            .iter()
            .find(|f| f.name == "Counter_describe")
            .unwrap();
        assert_eq!(desc_fn.return_ty, TyKind::String);
        let double_fn = hir.functions.iter().find(|f| f.name == "double").unwrap();
        assert_eq!(double_fn.return_ty, TyKind::Int64);
        let clamp_fn = hir.functions.iter().find(|f| f.name == "clamp").unwrap();
        assert_eq!(clamp_fn.return_ty, TyKind::Float64);
        let clamp_hi_fn = hir.functions.iter().find(|f| f.name == "clamp_hi").unwrap();
        assert_eq!(clamp_hi_fn.return_ty, TyKind::Float64);
        let noop_fn = hir.functions.iter().find(|f| f.name == "noop").unwrap();
        assert_eq!(noop_fn.return_ty, TyKind::Void);

        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                ty: TyKind::Class(cls_ty),
                init: HirExpr::NewObject { class_name, has_init: true, .. }
            } if name == "c" && cls_ty == "Counter" && class_name == "Counter"
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let { name, ty: TyKind::Int64, .. } if name == "next_val"
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let { name, ty: TyKind::String, .. } if name == "name"
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let { name, ty: TyKind::Int64, .. } if name == "doubled"
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let { name, ty: TyKind::Float64, .. } if name == "clamped"
        )));
    }

    #[test]
    fn compound_assign_rejects_await_rhs_and_bare_ast_field_emits_diagnostic() {
        let await_err = expect_hir_err(
            r#"
            async fn g() -> int {
                return 1
            }
            async fn f() -> int {
                let x = 1
                x += await g()
                return x
            }
            "#,
        );
        assert!(
            await_err
                .diagnostics
                .iter()
                .any(|d| d.message.contains("`await` only allowed at statement position")),
            "expected ADR 0003 await-position diagnostic, got: {:?}",
            await_err.diagnostics
        );

        let span = Span::new(1, 6);
        let manual_prog = ast::Program {
            decls: vec![ast::TopLevelDecl::Class(ast::ClassDecl {
                annotations: vec![],
                name: ast::Spanned::new("Broken".to_string(), span),
                members: vec![ast::ClassMember::Field(ast::FieldDecl {
                    annotations: vec![],
                    mutable: true,
                    name: ast::Spanned::new("missing".to_string(), span),
                    type_ann: None,
                    default: None,
                    span,
                })],
                span,
            })],
            span,
        };
        let field_err = HirLowering::new_with_module_context(None)
            .lower(&manual_prog)
            .expect_err("AST field without type_ann or default must emit diagnostic");
        assert!(
            field_err.diagnostics.iter().any(|d| d
                .message
                .contains("field declaration requires a type annotation or default value")),
            "unexpected field diagnostics: {:?}",
            field_err.diagnostics
        );
    }

    // -----------------------------------------------------------------------
    // Milestone 1B tests: parameterized list[T], class propagation, T?, casts,
    // and fail-fast span-accurate diagnostics
    // -----------------------------------------------------------------------

    #[test]
    fn parameterized_lists_and_dataset_list_compatibility_work() {
        let hir = source_to_hir(
            r#"
            struct Point { x: float, y: float }

            let empty_ints: list[int] = []
            let promoted_floats: list[float] = [1, 2.5, 3]
            let pts: list[Point] = [Point { x: 1.0, y: 2.0 }]
            append(pts, Point(3.0, 4.0))
            let first_x = pts[0].x
            let sub_pts = pts[0:1]

            let sum_x = 0.0
            for p in pts {
                sum_x += p.x
            }

            // Legacy Dataset.list remains dynamically heterogeneous (storage.tq pattern)
            let raw: Dataset.list = [0, 0, 0, 0]
            raw[0] = [1, 2]
            raw[1] = "mixed"
            "#,
        );

        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                ty,
                init: HirExpr::ListLit { elem_ty: TyKind::Int64, elements }
            } if name == "empty_ints" && *ty == TyKind::list_of(TyKind::Int64) && elements.is_empty()
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let { name, ty: TyKind::Float64, .. } if name == "first_x"
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let { name, ty, .. }
                if name == "sub_pts" && *ty == TyKind::list_of(TyKind::Class("Point".to_string()))
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::For { var, var_ty: TyKind::Class(cls), .. }
                if var == "p" && cls == "Point"
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                ty,
                init: HirExpr::ListLit { elem_ty: TyKind::Any, .. }
            } if name == "raw" && *ty == TyKind::untyped_list()
        )));

        // Reject incompatible element assignment, append, and non-int list index
        let bad_elem = expect_hir_err("let xs: list[int] = [1, \"nope\"]\n");
        assert!(bad_elem
            .diagnostics
            .iter()
            .any(|d| d.message.contains("list element type mismatch")));

        let bad_set = expect_hir_err("let xs = [1, 2]\nxs[0] = none\n");
        assert!(bad_set
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot assign 'none' to element of 'list[int]'")));

        let bad_append = expect_hir_err("let xs: list[int] = []\nappend(xs, \"bad\")\n");
        assert!(bad_append
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot append 'str' to 'list[int]'")));

        let bad_idx = expect_hir_err("let xs = [10, 20]\nlet v = xs[\"zero\"]\n");
        assert!(bad_idx
            .diagnostics
            .iter()
            .any(|d| d.message.contains("list index must be 'int'")));
    }

    #[test]
    fn compositional_class_propagation_and_lexical_shadowing_work() {
        let hir = source_to_hir(
            r#"
            class Leaf {
                val: int = 42
                fn get_val() -> int {
                    return self.val
                }
            }
            class Branch {
                leaf: Leaf
                fn _init(l: Leaf) {
                    self.leaf = l
                }
                fn child() -> Leaf {
                    return self.leaf
                }
            }
            class Root {
                branch: Branch
                items: list[Leaf]
                fn _init(b: Branch) {
                    self.branch = b
                    self.items = [b.child()]
                }
                fn next_branch() -> Branch {
                    return self.branch
                }
            }

            class Alpha { a_only = 1 }
            class Beta { b_only = "ok" }

            fn use_alpha(item: Alpha) -> int {
                return item.a_only
            }
            fn use_beta(item: Beta) -> str {
                return item.b_only
            }

            let r = Root(Branch(Leaf()))
            let chained_field = r.branch.leaf.val
            let chained_calls = r.next_branch().child().get_val()
            let indexed_field = r.items[0].val

            let item = Alpha()
            let v1 = item.a_only
            if true {
                let item = Beta()
                let v2 = item.b_only
                print(v2)
            }
            let v3 = item.a_only + use_alpha(item) + len(use_beta(Beta()))
            "#,
        );

        for var_name in ["chained_field", "chained_calls", "indexed_field", "v1", "v3"] {
            assert!(
                hir.main_body.iter().any(|s| matches!(
                    s,
                    HirStmt::Let { name, ty: TyKind::Int64, .. } if name == var_name
                )),
                "expected {var_name}: Int64"
            );
        }
    }

    #[test]
    fn nullable_types_and_flow_sensitive_narrowing_work() {
        let hir = source_to_hir(
            r#"
            class Node {
                val: int
                next: Node? = none
                fn _init(val: int, next: Node?) {
                    self.val = val
                    self.next = next
                }
            }

            fn sum_list(head: Node?) -> int {
                let total = 0
                let cur: Node? = head
                while cur != none {
                    total += cur.val
                    cur = cur.next
                }
                return total
            }

            fn guard_early_return(p: Node?) -> int {
                if p == none {
                    return -1
                }
                return p.val
            }

            fn guard_if_and_short_circuit(p: Node?) -> int {
                if p != none && p.val > 0 {
                    return p.val
                }
                return 0
            }

            let opt_i: int? = none
            opt_i = 0
            if opt_i != none {
                let plus_one: int = opt_i + 1
                print(plus_one)
            }

            let piles: list[Node?] = [none; 3]
            piles[0] = Node(1, none)
            piles[0] = none
            print(sum_list(piles[0]), guard_early_return(none), guard_if_and_short_circuit(none))
            "#,
        );

        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                ty,
                init: HirExpr::ListFill { elem_ty, .. }
            } if name == "piles"
                && *ty == TyKind::list_of(TyKind::nullable(TyKind::Class("Node".to_string())))
                && *elem_ty == TyKind::nullable(TyKind::Class("Node".to_string()))
        )));

        // Reject unnarrowed member access (with zero cascading return-type noise),
        // non-nullable none assignment, and unannotated `let x = none`
        let unnarrowed = expect_hir_err(
            "class Node { x = 1 }\nfn bad(p: Node?) -> int { return p.x }\n",
        );
        assert_eq!(
            unnarrowed.diagnostics.len(),
            1,
            "expected single root-cause diagnostic, got {:?}",
            unnarrowed.diagnostics
        );
        assert!(unnarrowed
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot access member 'x' on nullable type 'Node?'")));

        let non_null_none = expect_hir_err("class Node { x = 1 }\nlet p: Node = none\n");
        assert!(non_null_none
            .diagnostics
            .iter()
            .any(|d| d.message.contains("expected 'Node', found 'none'")));

        let bare_none = expect_hir_err("let mystery = none\n");
        assert!(bare_none
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot infer type for 'mystery' from 'none'")));
    }

    #[test]
    fn explicit_casts_lower_valid_conversions_and_reject_invalid_casts() {
        let hir = source_to_hir(
            r#"
            class Widget { id = 7 }
            let raw: Dataset.list = [Widget(), 99]
            let w = (Widget)(raw[0])
            let wid = w.id
            let n = (int)(raw[1])
            let f = (float)(n)
            let s = (str)(true)
            let opt_w = (Widget?)(w)
            let typed_list = (list[int])([1, 2])
            "#,
        );

        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                ty: TyKind::Class(cls),
                init: HirExpr::BitCast { .. }
            } if name == "w" && cls == "Widget"
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let { name, ty: TyKind::Int64, .. } if name == "wid"
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                ty: TyKind::Nullable(_),
                init: HirExpr::BitCast { .. }
            } if name == "opt_w"
        )));

        let unrelated_cls = expect_hir_err(
            "class A { x = 1 }\nclass B { y = 2 }\nlet b = (B)(A())\n",
        );
        assert!(unrelated_cls
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot cast 'A' to 'B'")));

        let list_to_vec = expect_hir_err("let xs = [1, 2]\nlet v = (vec)(xs)\n");
        assert!(list_to_vec
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot cast 'list[int]' to 'vec'")));

        let vec_to_list = expect_hir_err("let v = vector[1.0, 2.0]\nlet xs = (list[float])(v)\n");
        assert!(vec_to_list
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot cast 'vec' to 'list[float]'")));
    }

    #[test]
    fn fail_fast_diagnostics_report_exact_non_dummy_spans() {
        // 1. Undefined variable
        let src_undef = "let a = 1\nlet b = missing_var + a\n";
        let err_undef = expect_hir_err(src_undef);
        let d = &err_undef.diagnostics[0];
        assert!(d.message.contains("undefined variable 'missing_var'"));
        assert_eq!(
            &src_undef[d.span.start as usize..d.span.end as usize],
            "missing_var"
        );

        // 2. Missing `self.` hint inside instance method
        let src_self_hint = "class Counter {\n    count = 0\n    fn bad() -> int {\n        return count\n    }\n}\n";
        let err_self_hint = expect_hir_err(src_self_hint);
        assert!(err_self_hint
            .diagnostics
            .iter()
            .any(|d| d.message.contains("did you mean 'self.count'?")));

        // 3. `const` variable & captured `const` variable & `const` field immutability
        // (`const` field initialization inside `_init` IS permitted)
        let _ok_init = source_to_hir(
            r#"
            class Config {
                const limit: int
                fn _init(limit: int) {
                    self.limit = limit
                }
            }
            let cfg = Config(10)
            "#,
        );

        let err_const_var = expect_hir_err("const MAX = 10\nMAX = 20\n");
        assert!(err_const_var
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot assign to const variable 'MAX'")));

        let err_const_cap = expect_hir_err(
            "const BASE = 5\nlet f = fn () -> int {\n    BASE += 1\n    return BASE\n}\n",
        );
        assert!(err_const_cap
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot assign to const variable 'BASE'")));

        let err_const_field = expect_hir_err(
            "class Config {\n    const limit = 10\n    fn mutate() {\n        self.limit = 20\n    }\n}\n",
        );
        assert!(err_const_field
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot assign to const field 'limit'")));

        // 4. Unknown type & unexpected type args
        let err_unk_ty = expect_hir_err("let x: GhostType = 1\n");
        assert!(err_unk_ty
            .diagnostics
            .iter()
            .any(|d| d.message.contains("unknown type 'GhostType'")));

        let err_bad_generic = expect_hir_err("let x: int[float] = 1\n");
        assert!(err_bad_generic
            .diagnostics
            .iter()
            .any(|d| d.message.contains("does not accept type arguments")));

        // 5. Call arity mismatch & argument type mismatch
        let err_arity = expect_hir_err("fn add(a: int, b: int) -> int { return a + b }\nlet z = add(1)\n");
        assert!(err_arity
            .diagnostics
            .iter()
            .any(|d| d.message.contains("'add' expects 2 argument(s), found 1")));

        let err_arg_ty =
            expect_hir_err("fn take_int(a: int) -> int { return a }\nlet z = take_int(\"oops\")\n");
        assert!(err_arg_ty
            .diagnostics
            .iter()
            .any(|d| d.message.contains("expected 'int', found 'str'")));

        // 6. Non-bool `if` condition (semantics.md §1.3 forbids integer truthiness)
        let err_cond = expect_hir_err("let x = 1\nif x {\n    print(x)\n}\n");
        assert!(err_cond
            .diagnostics
            .iter()
            .any(|d| d.message.contains("condition must be 'bool', found 'int'")));

        // 7. Table-driven intrinsic arity & argument type mismatch
        let err_intr_arity = expect_hir_err("let y = sqrt(1.0, 2.0)\n");
        assert!(err_intr_arity
            .diagnostics
            .iter()
            .any(|d| d.message.contains("intrinsic 'sqrt' expects 1 argument(s), got 2")));

        let err_intr_ty = expect_hir_err("let s = upper(123)\n");
        assert!(err_intr_ty
            .diagnostics
            .iter()
            .any(|d| d.message.contains("intrinsic 'upper' argument 1 expects str, got int")));
    }

    #[test]
    fn await_timer_sleep_and_none_returning_calls_infer_none_while_bare_none_fails() {
        let hir = source_to_hir(
            r#"
            fn noop_none() -> none {
                return none
            }
            async fn wait_once() -> int {
                let ignored = await timer_sleep(-1)
                let also_none = noop_none()
                return 7
            }
            let r = run_task(wait_once())
            "#,
        );

        let wait_fn = hir
            .functions
            .iter()
            .find(|f| f.name == "wait_once")
            .expect("missing wait_once");
        assert!(wait_fn.body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                ty: TyKind::None,
                init: HirExpr::Await { ret_ty: TyKind::None, .. }
            } if name == "ignored"
        )));
        assert!(wait_fn.body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                ty: TyKind::None,
                ..
            } if name == "also_none"
        )));

        let bare_none = expect_hir_err("let bad = none\n");
        assert!(bare_none
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot infer type for 'bad' from 'none'")));
    }

    #[test]
    fn scalar_nullable_coercions_pack_float_int_bool_and_none_via_bitcast() {
        let hir = source_to_hir(
            r#"
            fn accept_opt(x: float?) -> int {
                if x != none {
                    return 1
                }
                return 0
            }
            fn accept_opt_bool(b: bool?) -> int {
                if b != none {
                    return 1
                }
                return 0
            }
            let a = accept_opt(1.5)
            let b = accept_opt(2)
            let c = accept_opt(none)
            let d = accept_opt_bool(true)
            "#,
        );

        let opt_f64 = TyKind::nullable(TyKind::Float64);
        let opt_bool = TyKind::nullable(TyKind::Bool);

        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                init: HirExpr::Call { func, args, .. },
                ..
            } if name == "a"
                && func == "accept_opt"
                && matches!(
                    args.as_slice(),
                    [HirExpr::BitCast { expr, ty }]
                        if *ty == opt_f64 && matches!(expr.as_ref(), HirExpr::FloatLit(v) if (*v - 1.5).abs() < 1e-12)
                )
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                init: HirExpr::Call { func, args, .. },
                ..
            } if name == "b"
                && func == "accept_opt"
                && matches!(
                    args.as_slice(),
                    [HirExpr::BitCast { expr, ty }]
                        if *ty == opt_f64 && matches!(expr.as_ref(), HirExpr::FloatLit(v) if (*v - 2.0).abs() < 1e-12)
                )
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                init: HirExpr::Call { func, args, .. },
                ..
            } if name == "c"
                && func == "accept_opt"
                && matches!(
                    args.as_slice(),
                    [HirExpr::BitCast { expr, ty }]
                        if *ty == opt_f64 && matches!(expr.as_ref(), HirExpr::NoneLit)
                )
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                init: HirExpr::Call { func, args, .. },
                ..
            } if name == "d"
                && func == "accept_opt_bool"
                && matches!(
                    args.as_slice(),
                    [HirExpr::BitCast { expr, ty }]
                        if *ty == opt_bool && matches!(expr.as_ref(), HirExpr::BoolLit(true))
                )
        )));
    }

    #[test]
    fn closure_local_shadowing_resolves_to_var_inside_nested_blocks() {
        let hir = source_to_hir(
            r#"
            let x = 10
            let f = fn () -> int {
                let before_shadow = x
                let x = 99
                if true {
                    return x + before_shadow
                }
                return x
            }
            print(f())
            "#,
        );

        let closure_fn = hir
            .functions
            .iter()
            .find(|f| f.is_closure_body)
            .expect("missing synthesized closure function");

        // First statement reads captured outer `x` via `CaptureGet`
        assert!(matches!(
            closure_fn.body.first(),
            Some(HirStmt::Let {
                name,
                init: HirExpr::CaptureGet { idx: 0, .. },
                ..
            }) if name == "before_shadow"
        ));

        // Nested `if true { return x + before_shadow }` must resolve `x` to local `HirExpr::Var`,
        // NEVER `HirExpr::CaptureGet`!
        let if_stmt = closure_fn
            .body
            .iter()
            .find(|s| matches!(s, HirStmt::If { .. }))
            .expect("missing If inside closure");
        match if_stmt {
            HirStmt::If { then_body, .. } => match then_body.as_slice() {
                [HirStmt::Return(Some(HirExpr::Binary { left, right, .. }))] => {
                    assert!(
                        matches!(left.as_ref(), HirExpr::Var { name, .. } if name == "x"),
                        "expected shadowed local HirExpr::Var('x'), got {:?}",
                        left
                    );
                    assert!(
                        matches!(right.as_ref(), HirExpr::Var { name, .. } if name == "before_shadow"),
                        "expected local HirExpr::Var('before_shadow'), got {:?}",
                        right
                    );
                }
                other => panic!("unexpected then_body in closure: {:?}", other),
            },
            _ => unreachable!(),
        }
    }

    #[test]
    fn diamond_imports_and_unexported_helper_classes_preserve_unique_class_ids() {
        use std::collections::HashSet;

        let common_src = r#"
            export Shared, read_internal
            class InternalHelper {
                secret = 42
            }
            class Shared {
                tag = 7
            }
            fn read_internal() -> int {
                let h = InternalHelper()
                return h.secret
            }
        "#;
        let left_src = r#"
            from common import Shared, read_internal
            export LeftItem, left_val, left_tag
            class LeftUnexported {
                v = 1
            }
            class LeftItem {
                shared: Shared
                fn _init() {
                    self.shared = Shared()
                }
            }
            fn left_val() -> int {
                let u = LeftUnexported()
                return u.v + read_internal()
            }
            fn left_tag(item: LeftItem) -> int {
                return item.shared.tag
            }
        "#;
        let right_src = r#"
            from common import Shared, read_internal
            export RightItem, right_val, right_tag
            class RightUnexported {
                v = 2
            }
            class RightItem {
                shared: Shared
                fn _init() {
                    self.shared = Shared()
                }
            }
            fn right_val() -> int {
                let u = RightUnexported()
                return u.v + read_internal()
            }
            fn right_tag(item: RightItem) -> int {
                return item.shared.tag
            }
        "#;

        let mut package_env = ResolvedPackageEnvironment::new();
        package_env.insert_module(
            "common",
            ResolvedPackageModule::new(common_src, "<pkg>/common.tq", "pkg:common"),
        );
        package_env.insert_module(
            "left",
            ResolvedPackageModule::new(left_src, "<pkg>/left.tq", "pkg:left"),
        );
        package_env.insert_module(
            "right",
            ResolvedPackageModule::new(right_src, "<pkg>/right.tq", "pkg:right"),
        );

        let main_src = r#"
            from left import LeftItem, left_val, left_tag
            from right import RightItem, right_val, right_tag
            class LocalOwner {
                l: LeftItem
                r: RightItem
                fn _init() {
                    self.l = LeftItem()
                    self.r = RightItem()
                }
            }
            let owner = LocalOwner()
            let total = left_tag(owner.l) + right_tag(owner.r) + left_val() + right_val()
        "#;

        let (program, parse_diag) = crate::parser::parse(main_src);
        assert!(!parse_diag.has_errors());
        let hir = HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None).with_package_env(package_env),
        )
        .lower(&program)
        .expect("diamond import HIR lowering should succeed");

        let mut seen_names = HashSet::new();
        let mut seen_ids = HashSet::new();
        for cls in &hir.classes {
            assert!(
                seen_names.insert(cls.name.clone()),
                "duplicate class '{}' in HIR classes: {:?}",
                cls.name,
                hir.classes
            );
            assert!(
                seen_ids.insert(cls.class_id),
                "duplicate class_id {} on '{}' across diamond imports: {:?}",
                cls.class_id,
                cls.name,
                hir.classes
            );
        }
        for expected_cls in [
            "InternalHelper",
            "Shared",
            "LeftUnexported",
            "LeftItem",
            "RightUnexported",
            "RightItem",
            "LocalOwner",
        ] {
            assert!(
                seen_names.contains(expected_cls),
                "expected class '{}' to be retained in HIR module, got {:?}",
                expected_cls,
                seen_names
            );
        }
    }

    #[test]
    fn recursive_value_structs_fail_fast_with_exact_spans_while_indirection_succeeds() {
        // 1. Direct recursive value struct fails fast with exact non-dummy field Span
        let direct_src = "struct Bad {\n    next: Bad\n}\n";
        let direct_err = expect_hir_err(direct_src);
        assert_eq!(
            direct_err.diagnostics.len(),
            1,
            "expected single root-cause diagnostic for direct recursive struct, got {:?}",
            direct_err.diagnostics
        );
        let d0 = &direct_err.diagnostics[0];
        assert!(
            d0.message.contains("infinite size") && d0.message.contains("'Bad'"),
            "unexpected diagnostic message: {}",
            d0.message
        );
        assert_eq!(
            &direct_src[d0.span.start as usize..d0.span.end as usize],
            "next: Bad"
        );

        // 2. Mutually recursive value structs fail fast with exact non-dummy field Span
        let mutual_src = "struct A {\n    b: B\n}\nstruct B {\n    a: A\n}\n";
        let mutual_err = expect_hir_err(mutual_src);
        assert_eq!(
            mutual_err.diagnostics.len(),
            1,
            "expected single root-cause diagnostic for mutual recursive cycle, got {:?}",
            mutual_err.diagnostics
        );
        let m0 = &mutual_err.diagnostics[0];
        assert!(
            m0.message.contains("infinite size") && m0.message.contains("A -> B -> A"),
            "unexpected mutual cycle diagnostic message: {}",
            m0.message
        );
        assert_eq!(
            &mutual_src[m0.span.start as usize..m0.span.end as usize],
            "b: B"
        );

        // Non-cyclic outer struct referencing a mutually recursive cycle blames the cycle, not Outer
        let lollipop_src =
            "struct Outer {\n    entry: A\n}\nstruct A {\n    b: B\n}\nstruct B {\n    a: A\n}\n";
        let lollipop_err = expect_hir_err(lollipop_src);
        assert!(lollipop_err
            .diagnostics
            .iter()
            .any(|d| d.message.contains("recursive struct 'A' has infinite size")
                && &lollipop_src[d.span.start as usize..d.span.end as usize] == "b: B"));

        // 3. Indirection via `?`, `list[...]`, or heap `class` breaks the by-value cycle
        let ok_hir = source_to_hir(
            r#"
            struct OkOpt {
                val: int
                next: OkOpt?
            }

            struct OkList {
                children: list[OkList]
            }

            class Holder {
                s: Inner
                fn _init(s: Inner) {
                    self.s = s
                }
            }

            struct Inner {
                h: Holder?
            }

            class DirectHolder {
                s: DirectInner
                fn _init(s: DirectInner) {
                    self.s = s
                }
            }

            struct DirectInner {
                h: DirectHolder
            }

            let n1 = OkOpt(1, none)
            let n2 = OkOpt(2, n1)
            let tree = OkList([])
            let inner = Inner(none)
            let holder = Holder(inner)
            "#,
        );
        assert!(ok_hir
            .classes
            .iter()
            .any(|c| c.name == "OkOpt" && c.is_structure));
        assert!(ok_hir
            .classes
            .iter()
            .any(|c| c.name == "OkList" && c.is_structure));
        assert!(ok_hir
            .classes
            .iter()
            .any(|c| c.name == "Inner" && c.is_structure));
        assert!(ok_hir
            .classes
            .iter()
            .any(|c| c.name == "Holder" && !c.is_structure));
    }

    #[test]
    fn value_struct_equality_and_const_binding_immutability_are_enforced() {
        let _ok = source_to_hir(
            r#"
            struct Vec2 {
                x: float = 0.0
                y: float = 0.0
                fn _init(x: float, y: float) {
                    self.x = x
                    self.y = y
                }
                fn translate(dx: float, dy: float) {
                    self.x += dx
                    self.y += dy
                }
            }

            let a = Vec2(1.0, 2.0)
            let b = Vec2(1.0, 2.0)
            a.x = 3.0
            a.y += 1.0
            a.translate(0.5, 0.5)
            let same = a == b
            let diff = a != b

            let opt_v: Vec2? = a
            if opt_v != none {
                let eq_opt = opt_v == b
                print(eq_opt)
            }
            let is_null = opt_v == none
            print(same, diff, is_null)
            "#,
        );

        let unrelated_eq = expect_hir_err(
            "struct A { x: int = 1 }\nstruct B { x: int = 1 }\nlet bad = A() == B()\n",
        );
        assert!(unrelated_eq
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot compare 'A' and 'B' for equality")));

        let non_null_struct_none =
            expect_hir_err("struct A { x: int = 1 }\nlet a = A()\nlet bad = a == none\n");
        assert!(non_null_struct_none
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot compare 'A' and 'none' for equality")));

        let const_field_assign = expect_hir_err(
            "struct Vec2 { x: float = 0.0, y: float = 0.0 }\nconst v = Vec2(1.0, 2.0)\nv.x = 5.0\n",
        );
        assert!(const_field_assign
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot assign to field 'x' of const struct variable 'v'")));

        let const_compound_assign = expect_hir_err(
            "struct Inner { x: int = 0 }\nstruct Outer { inner: Inner }\nconst o = Outer(Inner(1))\no.inner.x += 2\n",
        );
        assert!(const_compound_assign
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot assign to field 'x' of const struct variable 'o'")));
    }

    #[test]
    fn closure_return_type_propagates_for_local_captured_and_inline_closures() {
        let hir = source_to_hir(
            r#"
            struct Vec2 {
                x: int
                y: int
            }

            let base = 10
            let shifter = fn (d: int) -> Vec2 {
                return Vec2(base + d, base + d * 2)
            }
            let shifted = shifter(3)
            let sx = shifted.x

            let runner = fn () -> Vec2 {
                return shifter(5)
            }
            let captured_res = runner()

            let inline_res = (fn (d: int) -> Vec2 {
                return Vec2(d, d + 1)
            })(7)

            let arrow_shifter = (d: int) => Vec2(d, d * 3)
            let arrow_res = arrow_shifter(4)

            fn invoke_erased(cb: Extended.Function) -> int {
                return cb(1)
            }
            "#,
        );

        let vec2_ty = TyKind::Class("Vec2".to_string());
        for var_name in ["shifted", "captured_res", "inline_res", "arrow_res"] {
            let binding = hir
                .main_body
                .iter()
                .find_map(|stmt| match stmt {
                    HirStmt::Let { name, ty, init } if name == var_name => Some((ty, init)),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("missing Let '{}' in {:?}", var_name, hir.main_body));
            assert_eq!(
                *binding.0, vec2_ty,
                "expected '{}' to have type Vec2",
                var_name
            );
            assert!(
                matches!(
                    binding.1,
                    HirExpr::ClosureCall { ret_ty, .. } if *ret_ty == vec2_ty
                ),
                "expected ClosureCall with ret_ty Vec2 for '{}', got {:?}",
                var_name,
                binding.1
            );
        }

        let runner_closure = hir
            .functions
            .iter()
            .find(|f| {
                f.is_closure_body
                    && f.captures.iter().any(|(cap_name, _)| cap_name == "shifter")
            })
            .expect("expected synthesized closure capturing 'shifter'");
        assert!(
            matches!(
                runner_closure.body.as_slice(),
                [HirStmt::Return(Some(HirExpr::ClosureCall { ret_ty, .. }))] if *ret_ty == vec2_ty
            ),
            "expected captured closure call to preserve ret_ty Vec2, got {:?}",
            runner_closure.body
        );

        let erased_fn = hir
            .functions
            .iter()
            .find(|f| f.name == "invoke_erased")
            .expect("expected invoke_erased function");
        assert!(
            matches!(
                erased_fn.body.as_slice(),
                [HirStmt::Return(Some(HirExpr::ClosureCall {
                    ret_ty: TyKind::Int64,
                    ..
                }))]
            ),
            "expected unannotated Extended.Function param fallback to Int64, got {:?}",
            erased_fn.body
        );
    }

    #[test]
    fn compound_field_assignment_preserves_index_and_capture_places_and_runs_effects_once() {
        let hir = source_to_hir(
            r#"
            struct Entry {
                score: int
            }
            struct Nested {
                entry: Entry
            }

            fn get_nested_list() -> list[Nested] {
                return [Nested(Entry(1))]
            }
            fn next_idx() -> int {
                return 0
            }

            let items = [Entry(10)]
            items[0].score += 5
            get_nested_list()[next_idx()].entry.score += 7

            let p = Entry(2)
            let bump = fn () {
                p.score += 3
            }
            "#,
        );

        // 1. `items[0].score += 5` keeps `IndexGet` directly as the `FieldAssign` receiver
        // without hoisting the value-struct element into a temp `Let`.
        assert!(
            !hir.main_body.iter().any(|s| matches!(
                s,
                HirStmt::Let { name, ty: TyKind::Class(cls), .. }
                    if name.starts_with("__target_") && (cls == "Entry" || cls == "Nested")
            )),
            "compound field assignment must not hoist value-struct IndexGet into a copy Let: {:?}",
            hir.main_body
        );
        assert!(
            hir.main_body.iter().any(|s| matches!(
                s,
                HirStmt::FieldAssign {
                    object: HirExpr::IndexGet {
                        object: container,
                        index: idx,
                        ..
                    },
                    ..
                } if matches!(container.as_ref(), HirExpr::Var { name, .. } if name == "items")
                    && matches!(idx.as_ref(), HirExpr::IntLit(0))
            )),
            "expected direct IndexGet-rooted FieldAssign for items[0].score += 5, got {:?}",
            hir.main_body
        );

        // 2. `get_nested_list()[next_idx()].entry.score += 7` hoists container & index once
        // while keeping `FieldGet { object: IndexGet { .. } }` as the `FieldAssign` receiver.
        assert!(
            hir.main_body.iter().any(|s| matches!(
                s,
                HirStmt::FieldAssign {
                    object: HirExpr::FieldGet { object: inner, .. },
                    ..
                } if matches!(inner.as_ref(), HirExpr::IndexGet { .. })
            )),
            "expected FieldGet(IndexGet)-rooted FieldAssign for nested element field +=, got {:?}",
            hir.main_body
        );

        let mut list_calls = 0usize;
        let mut idx_calls = 0usize;
        fn count_calls(expr: &HirExpr, list_calls: &mut usize, idx_calls: &mut usize) {
            match expr {
                HirExpr::Call { func, args, .. } => {
                    if func == "get_nested_list" {
                        *list_calls += 1;
                    }
                    if func == "next_idx" {
                        *idx_calls += 1;
                    }
                    for a in args {
                        count_calls(a, list_calls, idx_calls);
                    }
                }
                HirExpr::Binary { left, right, .. } => {
                    count_calls(left, list_calls, idx_calls);
                    count_calls(right, list_calls, idx_calls);
                }
                HirExpr::IndexGet { object, index, .. } => {
                    count_calls(object, list_calls, idx_calls);
                    count_calls(index, list_calls, idx_calls);
                }
                HirExpr::FieldGet { object, .. } => {
                    count_calls(object, list_calls, idx_calls);
                }
                _ => {}
            }
        }
        for stmt in &hir.main_body {
            match stmt {
                HirStmt::Let { init, .. } => count_calls(init, &mut list_calls, &mut idx_calls),
                HirStmt::FieldAssign { object, value, .. } => {
                    count_calls(object, &mut list_calls, &mut idx_calls);
                    count_calls(value, &mut list_calls, &mut idx_calls);
                }
                _ => {}
            }
        }
        assert_eq!(list_calls, 1, "container expression must run once");
        assert_eq!(idx_calls, 1, "index expression must run once");

        // 3. Captured struct `p.score += 3` inside closure keeps `CaptureGet` place root directly.
        let bump_closure = hir
            .functions
            .iter()
            .find(|f| f.is_closure_body)
            .expect("expected synthesized bump closure");
        assert!(
            matches!(
                bump_closure.body.as_slice(),
                [HirStmt::FieldAssign {
                    object: HirExpr::CaptureGet { idx: 0, .. },
                    ..
                }]
            ),
            "expected CaptureGet-rooted FieldAssign without temp copy in closure, got {:?}",
            bump_closure.body
        );
    }

    #[test]
    fn mutating_struct_methods_on_const_receivers_fail_fast_with_exact_spans() {
        // Non-mutating struct methods (`v.sum()`, `item.sum()` in `for`) and mutating methods
        // on `let` struct variables succeed.
        let _ok = source_to_hir(
            r#"
            struct Vec2 {
                x: int = 0
                y: int = 0
                fn _init(x: int, y: int) {
                    self.x = x
                    self.y = y
                }
                fn translate(dx: int, dy: int) {
                    self.x += dx
                    self.y += dy
                }
                fn nudge(d: int) {
                    self.translate(d, d)
                }
                fn sum() -> int {
                    return self.x + self.y
                }
            }

            const v = Vec2(1, 2)
            let s1 = v.sum()
            let grid = [Vec2(1, 2), Vec2(3, 4)]
            for item in grid {
                let s2 = item.sum()
                print(s2)
            }
            let m = Vec2(5, 6)
            m.translate(1, 2)
            m.nudge(3)
            print(s1, m.sum())
            "#,
        );

        // Direct mutating method on `const v` fails fast with exact call Span.
        let direct_src = concat!(
            "struct Vec2 {\n",
            "    x: int = 0\n",
            "    y: int = 0\n",
            "    fn _init(x: int, y: int) {\n",
            "        self.x = x\n",
            "        self.y = y\n",
            "    }\n",
            "    fn translate(dx: int, dy: int) {\n",
            "        self.x += dx\n",
            "        self.y += dy\n",
            "    }\n",
            "}\n",
            "const v = Vec2(1, 2)\n",
            "v.translate(3, 4)\n",
        );
        let direct_err = expect_hir_err(direct_src);
        assert_eq!(
            direct_err.diagnostics.len(),
            1,
            "expected single diagnostic, got {:?}",
            direct_err.diagnostics
        );
        let d0 = &direct_err.diagnostics[0];
        assert!(
            d0.message
                .contains("cannot call mutating method 'translate' on const struct variable 'v'"),
            "unexpected diagnostic message: {}",
            d0.message
        );
        assert_eq!(
            &direct_src[d0.span.start as usize..d0.span.end as usize],
            "v.translate(3, 4)"
        );

        // Transitively mutating method (`self.translate(d, d)`) on `const v` also fails fast with exact Span.
        let transitive_src = concat!(
            "struct Vec2 {\n",
            "    x: int = 0\n",
            "    y: int = 0\n",
            "    fn translate(dx: int, dy: int) {\n",
            "        self.x += dx\n",
            "        self.y += dy\n",
            "    }\n",
            "    fn nudge(d: int) {\n",
            "        self.translate(d, d)\n",
            "    }\n",
            "}\n",
            "const v = Vec2(1, 2)\n",
            "v.nudge(5)\n",
        );
        let transitive_err = expect_hir_err(transitive_src);
        assert_eq!(transitive_err.diagnostics.len(), 1);
        let t0 = &transitive_err.diagnostics[0];
        assert!(
            t0.message
                .contains("cannot call mutating method 'nudge' on const struct variable 'v'"),
            "unexpected transitive diagnostic message: {}",
            t0.message
        );
        assert_eq!(
            &transitive_src[t0.span.start as usize..t0.span.end as usize],
            "v.nudge(5)"
        );

        // Mutating method on `for` loop variable (`item` is `const`) also fails fast with exact Span.
        let loop_src = concat!(
            "struct Vec2 {\n",
            "    x: int = 0\n",
            "    y: int = 0\n",
            "    fn translate(dx: int, dy: int) {\n",
            "        self.x += dx\n",
            "        self.y += dy\n",
            "    }\n",
            "}\n",
            "let grid = [Vec2(1, 2)]\n",
            "for item in grid {\n",
            "    item.translate(1, 2)\n",
            "}\n",
        );
        let loop_err = expect_hir_err(loop_src);
        assert_eq!(loop_err.diagnostics.len(), 1);
        let l0 = &loop_err.diagnostics[0];
        assert!(
            l0.message
                .contains("cannot call mutating method 'translate' on const struct variable 'item'"),
            "unexpected loop diagnostic message: {}",
            l0.message
        );
        assert_eq!(
            &loop_src[l0.span.start as usize..l0.span.end as usize],
            "item.translate(1, 2)"
        );
    }

    #[test]
    fn tensor_module_add_parameter_guards_mutated_list_type_with_exact_span() {
        let ok_hir = source_to_hir(
            r#"
            let p = tensor_parameter(tensor_zeros([2, 2]))
            let mod_untyped: Extended.Module = tensor_module_new()
            let raw_list: list = []
            let tensor_list: list[tensor] = []
            tensor_module_add_parameter(mod_untyped, p)
            tensor_module_add_parameter(raw_list, p)
            tensor_module_add_parameter(tensor_list, p)
            let params = tensor_module_parameters(tensor_list)
            print(len(params))
            "#,
        );
        let add_calls = ok_hir
            .main_body
            .iter()
            .filter(|s| {
                matches!(
                    s,
                    HirStmt::Expr(HirExpr::RuntimeIntrinsic { func, .. })
                        if func == "talqor_tensor_module_add_parameter"
                )
            })
            .count();
        assert_eq!(add_calls, 3);

        for (decl, expected_got) in [
            ("let xs: list[int] = [1, 2]\n", "list[int]"),
            ("let xs: list[float] = [1.0, 2.0]\n", "list[float]"),
            ("let xs: list[str] = [\"a\"]\n", "list[str]"),
        ] {
            let src = format!(
                "let t = tensor_zeros([2])\n{}tensor_module_add_parameter(xs, t)\n",
                decl
            );
            let err = expect_hir_err(&src);
            assert_eq!(
                err.diagnostics.len(),
                1,
                "expected single diagnostic for {}, got {:?}",
                expected_got,
                err.diagnostics
            );
            let d = &err.diagnostics[0];
            assert!(
                d.message.contains("tensor_module_add_parameter")
                    && d.message.contains("module list or list[tensor]")
                    && d.message.contains(expected_got),
                "unexpected diagnostic message for {}: {}",
                expected_got,
                d.message
            );
            assert_eq!(&src[d.span.start as usize..d.span.end as usize], "xs");
        }
    }

    #[test]
    fn list_boundary_coercions_and_mixed_nested_list_literals_insert_bitcast() {
        let hir = source_to_hir(
            r#"
            let typed_xs: list[int] = [1, 2, 3]
            let raw: list = typed_xs
            raw = typed_xs
            let typed: list[int] = raw
            let mixed_nested = [[1, 2], ["a", "b"]]
            let opt_typed: list[int]? = typed_xs
            let opt_raw: list? = opt_typed
            let opt_back: list[int]? = opt_raw
            let bag = {"k": [1, 2]}
            let from_any: list[int] = bag["k"]
            let opt_from_any: list[int]? = bag["k"]
            "#,
        );

        let list_int = TyKind::list_of(TyKind::Int64);
        let list_any = TyKind::untyped_list();
        let opt_list_int = TyKind::nullable(list_int.clone());
        let opt_list_any = TyKind::nullable(list_any.clone());

        assert!(
            hir.main_body.iter().any(|s| matches!(
                s,
                HirStmt::Let {
                    name,
                    ty,
                    init: HirExpr::BitCast { expr, ty: cast_ty }
                } if name == "raw"
                    && *ty == list_any
                    && *cast_ty == list_any
                    && matches!(
                        expr.as_ref(),
                        HirExpr::Var { name: src_name, ty: src_ty }
                            if src_name == "typed_xs" && *src_ty == list_int
                    )
            )),
            "expected BitCast on `let raw: list = typed_xs` in {:?}",
            hir.main_body
        );

        assert!(
            hir.main_body.iter().any(|s| matches!(
                s,
                HirStmt::Assign {
                    name,
                    value: HirExpr::BitCast { expr, ty: cast_ty }
                } if name == "raw"
                    && *cast_ty == list_any
                    && matches!(
                        expr.as_ref(),
                        HirExpr::Var { name: src_name, ty: src_ty }
                            if src_name == "typed_xs" && *src_ty == list_int
                    )
            )),
            "expected BitCast on `raw = typed_xs` in {:?}",
            hir.main_body
        );

        assert!(
            hir.main_body.iter().any(|s| matches!(
                s,
                HirStmt::Let {
                    name,
                    ty,
                    init: HirExpr::BitCast { expr, ty: cast_ty }
                } if name == "typed"
                    && *ty == list_int
                    && *cast_ty == list_int
                    && matches!(
                        expr.as_ref(),
                        HirExpr::Var { name: src_name, ty: src_ty }
                            if src_name == "raw" && *src_ty == list_any
                    )
            )),
            "expected BitCast on `let typed: list[int] = raw` in {:?}",
            hir.main_body
        );

        let mixed_init = hir
            .main_body
            .iter()
            .find_map(|s| match s {
                HirStmt::Let { name, ty, init } if name == "mixed_nested" => Some((ty, init)),
                _ => None,
            })
            .expect("missing mixed_nested binding");
        assert_eq!(*mixed_init.0, TyKind::list_of(list_any.clone()));
        match mixed_init.1 {
            HirExpr::ListLit { elements, elem_ty } => {
                assert_eq!(*elem_ty, list_any);
                assert_eq!(elements.len(), 2);
                assert!(matches!(
                    &elements[0],
                    HirExpr::BitCast { expr, ty }
                        if *ty == list_any
                            && matches!(expr.as_ref(), HirExpr::ListLit { elem_ty: TyKind::Int64, .. })
                ));
                assert!(matches!(
                    &elements[1],
                    HirExpr::BitCast { expr, ty }
                        if *ty == list_any
                            && matches!(expr.as_ref(), HirExpr::ListLit { elem_ty: TyKind::String, .. })
                ));
            }
            other => panic!("expected ListLit for mixed_nested, got {:?}", other),
        }

        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                ty,
                init: HirExpr::BitCast { expr, ty: cast_ty }
            } if name == "opt_raw"
                && *ty == opt_list_any
                && *cast_ty == opt_list_any
                && matches!(expr.as_ref(), HirExpr::Var { name: n, .. } if n == "opt_typed")
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                ty,
                init: HirExpr::BitCast { expr, ty: cast_ty }
            } if name == "opt_back"
                && *ty == opt_list_int
                && *cast_ty == opt_list_int
                && matches!(expr.as_ref(), HirExpr::Var { name: n, .. } if n == "opt_raw")
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                init: HirExpr::BitCast { expr, ty: cast_ty },
                ..
            } if name == "from_any"
                && *cast_ty == list_int
                && matches!(expr.as_ref(), HirExpr::IndexGet { .. })
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                init: HirExpr::BitCast { expr, ty: cast_ty },
                ..
            } if name == "opt_from_any"
                && *cast_ty == opt_list_int
                && matches!(expr.as_ref(), HirExpr::IndexGet { .. })
        )));
    }

    #[test]
    fn unannotated_function_method_and_closure_returns_rewrite_empty_and_raw_lists() {
        let hir = source_to_hir(
            r#"
            class Picker {
                fn pick_ints(flag: bool) {
                    if flag {
                        return []
                    }
                    return [1, 2]
                }
            }

            fn choose_ints(flag: bool) {
                if flag {
                    return []
                }
                return [1, 2]
            }

            fn choose_with_raw(flag: bool, raw_xs: list) {
                if flag {
                    return raw_xs
                }
                return [1, 2]
            }

            fn choose_nullable_ints(mode: int) {
                if mode == 0 {
                    return none
                }
                if mode == 1 {
                    return []
                }
                return [1, 2]
            }

            let closure_empty = fn (flag: bool) {
                if flag {
                    return []
                }
                return [1, 2]
            }

            let closure_raw = fn (flag: bool, raw_xs: list) {
                if flag {
                    return raw_xs
                }
                return [1, 2]
            }

            let called_closure = closure_empty(true)
            "#,
        );

        let list_int = TyKind::list_of(TyKind::Int64);

        for fn_name in ["choose_ints", "Picker_pick_ints"] {
            let func = hir
                .functions
                .iter()
                .find(|f| f.name == fn_name)
                .unwrap_or_else(|| panic!("missing function '{}'", fn_name));
            assert_eq!(func.return_ty, list_int);
            match func.body.first() {
                Some(HirStmt::If { then_body, .. }) => assert!(
                    matches!(
                        then_body.as_slice(),
                        [HirStmt::Return(Some(HirExpr::ListLit {
                            elements,
                            elem_ty: TyKind::Int64
                        }))] if elements.is_empty()
                    ),
                    "expected empty `[]` return in '{}' to rewrite elem_ty to Int64, got {:?}",
                    fn_name,
                    then_body
                ),
                other => panic!("expected If in '{}', got {:?}", fn_name, other),
            }
        }

        let choose_raw = hir
            .functions
            .iter()
            .find(|f| f.name == "choose_with_raw")
            .expect("missing choose_with_raw");
        assert_eq!(choose_raw.return_ty, list_int);
        match choose_raw.body.first() {
            Some(HirStmt::If { then_body, .. }) => assert!(
                matches!(
                    then_body.as_slice(),
                    [HirStmt::Return(Some(HirExpr::BitCast { expr, ty }))]
                        if *ty == list_int
                            && matches!(expr.as_ref(), HirExpr::Var { name, .. } if name == "raw_xs")
                ),
                "expected `return raw_xs` in choose_with_raw to carry BitCast -> list[int], got {:?}",
                then_body
            ),
            other => panic!("expected If in choose_with_raw, got {:?}", other),
        }

        let choose_nullable = hir
            .functions
            .iter()
            .find(|f| f.name == "choose_nullable_ints")
            .expect("missing choose_nullable_ints");
        assert_eq!(
            choose_nullable.return_ty,
            TyKind::nullable(list_int.clone())
        );
        match choose_nullable.body.get(1) {
            Some(HirStmt::If { then_body, .. }) => assert!(
                matches!(
                    then_body.as_slice(),
                    [HirStmt::Return(Some(HirExpr::ListLit {
                        elements,
                        elem_ty: TyKind::Int64
                    }))] if elements.is_empty()
                ),
                "expected empty `[]` return in nullable list[int]? fn to rewrite elem_ty to Int64, got {:?}",
                then_body
            ),
            other => panic!("expected second If in choose_nullable_ints, got {:?}", other),
        }

        let closure_empty_name = hir
            .main_body
            .iter()
            .find_map(|s| match s {
                HirStmt::Let {
                    name,
                    init: HirExpr::ClosureCreate { func_name, .. },
                    ..
                } if name == "closure_empty" => Some(func_name.clone()),
                _ => None,
            })
            .expect("missing closure_empty ClosureCreate");
        let closure_empty_fn = hir
            .functions
            .iter()
            .find(|f| f.name == closure_empty_name)
            .expect("missing synthesized closure_empty function");
        assert_eq!(closure_empty_fn.return_ty, list_int);
        match closure_empty_fn.body.first() {
            Some(HirStmt::If { then_body, .. }) => assert!(
                matches!(
                    then_body.as_slice(),
                    [HirStmt::Return(Some(HirExpr::ListLit {
                        elements,
                        elem_ty: TyKind::Int64
                    }))] if elements.is_empty()
                ),
                "expected empty `[]` return in closure_empty to rewrite elem_ty to Int64, got {:?}",
                then_body
            ),
            other => panic!("expected If in closure_empty, got {:?}", other),
        }

        let closure_raw_name = hir
            .main_body
            .iter()
            .find_map(|s| match s {
                HirStmt::Let {
                    name,
                    init: HirExpr::ClosureCreate { func_name, .. },
                    ..
                } if name == "closure_raw" => Some(func_name.clone()),
                _ => None,
            })
            .expect("missing closure_raw ClosureCreate");
        let closure_raw_fn = hir
            .functions
            .iter()
            .find(|f| f.name == closure_raw_name)
            .expect("missing synthesized closure_raw function");
        assert_eq!(closure_raw_fn.return_ty, list_int);
        match closure_raw_fn.body.first() {
            Some(HirStmt::If { then_body, .. }) => assert!(
                matches!(
                    then_body.as_slice(),
                    [HirStmt::Return(Some(HirExpr::BitCast { expr, ty }))]
                        if *ty == list_int
                            && matches!(expr.as_ref(), HirExpr::Var { name, .. } if name == "raw_xs")
                ),
                "expected `return raw_xs` in closure_raw to carry BitCast -> list[int], got {:?}",
                then_body
            ),
            other => panic!("expected If in closure_raw, got {:?}", other),
        }

        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let { name, ty, .. } if name == "called_closure" && *ty == list_int
        )));
    }

    #[test]
    fn conditional_and_loop_closure_reassignment_intersects_closure_signature() {
        let hir = source_to_hir(
            r#"
            let cb = fn () {
                return ["a"]
            }
            if false {
                cb = fn () {
                    return [1]
                }
            }
            let after_if = cb()

            let same_cb = fn (x: int) {
                return ["a"]
            }
            if false {
                same_cb = fn (y: int) {
                    return ["b"]
                }
            }
            let kept_same = same_cb(1)

            let param_cb = fn (xs: list[int]) -> int {
                return len(xs)
            }
            if false {
                param_cb = fn (xs: list) -> int {
                    append(xs, "boom")
                    return len(xs)
                }
            }
            let typed_ints: list[int] = [1, 2]
            let param_erased_res = param_cb(typed_ints)

            let loop_cb = fn () {
                return ["a"]
            }
            let k = 0
            while k < 2 {
                let in_loop = loop_cb()
                loop_cb = fn () {
                    return [1]
                }
                k += 1
            }
            "#,
        );

        let list_str = TyKind::list_of(TyKind::String);
        let list_any = TyKind::untyped_list();

        // `cb` return type differs across branches (`list[str]` vs `list[int]`), so `closure_ret_ty`
        // must intersect to `None` (`TyKind::Int64` erased return), never stale `list[int]`.
        assert!(
            hir.main_body.iter().any(|s| matches!(
                s,
                HirStmt::Let {
                    name,
                    ty: TyKind::Int64,
                    init: HirExpr::ClosureCall {
                        ret_ty: TyKind::Int64,
                        ..
                    }
                } if name == "after_if"
            )),
            "expected `after_if` to lower with erased Int64 ClosureCall return, got {:?}",
            hir.main_body
        );

        // `same_cb` has identical `([int]) -> list[str]` signature on both paths, so `list[str]` is kept.
        assert!(
            hir.main_body.iter().any(|s| matches!(
                s,
                HirStmt::Let {
                    name,
                    ty,
                    init: HirExpr::ClosureCall { ret_ty, .. }
                } if name == "kept_same" && *ty == list_str && *ret_ty == list_str
            )),
            "expected `kept_same` to retain list[str] return type, got {:?}",
            hir.main_body
        );

        // `param_cb` diverges in parameter type (`list[int]` vs `list`) while preserving `int` return,
        // so calling `param_cb(typed_ints)` must isolate `typed_ints` via `BitCast -> list`.
        assert!(
            hir.main_body.iter().any(|s| matches!(
                s,
                HirStmt::Let {
                    name,
                    ty: TyKind::Int64,
                    init: HirExpr::ClosureCall {
                        args,
                        ret_ty: TyKind::Int64,
                        ..
                    }
                } if name == "param_erased_res"
                    && matches!(
                        args.as_slice(),
                        [HirExpr::BitCast { expr, ty }]
                            if *ty == list_any
                                && matches!(expr.as_ref(), HirExpr::Var { name: vn, .. } if vn == "typed_ints")
                    )
            )),
            "expected `param_cb(typed_ints)` to wrap argument in BitCast -> list, got {:?}",
            hir.main_body
        );

        // Inside `while`, `in_loop = loop_cb()` precedes `loop_cb = fn () { return [1] }` lexically
        // but executes after it on iteration 2; back-edge convergence must also erase `ret_ty` to Int64.
        let while_body = hir
            .main_body
            .iter()
            .find_map(|s| match s {
                HirStmt::While { body, .. } => Some(body),
                _ => None,
            })
            .expect("missing While in main_body");
        assert!(
            while_body.iter().any(|s| matches!(
                s,
                HirStmt::Let {
                    name,
                    ty: TyKind::Int64,
                    init: HirExpr::ClosureCall {
                        ret_ty: TyKind::Int64,
                        ..
                    }
                } if name == "in_loop"
            )),
            "expected `in_loop` inside while body to lower with erased Int64 return, got {:?}",
            while_body
        );
    }

    #[test]
    fn closure_parameter_coercion_validation_and_erased_list_isolation_work() {
        let hir = source_to_hir(
            r#"
            let raw_list: list = [10, 20]
            let f = fn (xs: list[int]) -> int {
                return xs[0]
            }
            let local_res = f(raw_list)

            let captured_caller = fn () -> int {
                return f(raw_list)
            }
            let cap_res = captured_caller()

            let inline_res = (fn (xs: list[int]) -> int {
                return xs[0]
            })(raw_list)

            fn invoke_erased(cb: Extended.Function, typed_ints: list[int]) -> int {
                return cb(typed_ints)
            }
            "#,
        );

        let list_int = TyKind::list_of(TyKind::Int64);
        let list_any = TyKind::untyped_list();

        for var_name in ["local_res", "inline_res"] {
            assert!(
                hir.main_body.iter().any(|s| matches!(
                    s,
                    HirStmt::Let {
                        name,
                        ty: TyKind::Int64,
                        init: HirExpr::ClosureCall {
                            args,
                            ret_ty: TyKind::Int64,
                            ..
                        }
                    } if name == var_name
                        && matches!(
                            args.as_slice(),
                            [HirExpr::BitCast { expr, ty }]
                                if *ty == list_int
                                    && matches!(expr.as_ref(), HirExpr::Var { name: vn, .. } if vn == "raw_list")
                        )
                )),
                "expected '{}' ClosureCall to coerce raw_list via BitCast -> list[int], got {:?}",
                var_name,
                hir.main_body
            );
        }

        let captured_caller_fn = hir
            .functions
            .iter()
            .find(|func| {
                func.is_closure_body && func.captures.iter().any(|(n, _)| n == "f")
            })
            .expect("missing captured_caller closure body");
        assert!(
            matches!(
                captured_caller_fn.body.as_slice(),
                [HirStmt::Return(Some(HirExpr::ClosureCall {
                    args,
                    ret_ty: TyKind::Int64,
                    ..
                }))] if matches!(
                    args.as_slice(),
                    [HirExpr::BitCast { expr, ty }]
                        if *ty == list_int && matches!(expr.as_ref(), HirExpr::CaptureGet { .. })
                )
            ),
            "expected captured closure call to coerce raw_list via BitCast -> list[int], got {:?}",
            captured_caller_fn.body
        );

        let erased_fn = hir
            .functions
            .iter()
            .find(|func| func.name == "invoke_erased")
            .expect("missing invoke_erased");
        assert!(
            matches!(
                erased_fn.body.as_slice(),
                [HirStmt::Return(Some(HirExpr::ClosureCall {
                    args,
                    ret_ty: TyKind::Int64,
                    ..
                }))] if matches!(
                    args.as_slice(),
                    [HirExpr::BitCast { expr, ty }]
                        if *ty == list_any
                            && matches!(expr.as_ref(), HirExpr::Var { name, .. } if name == "typed_ints")
                )
            ),
            "expected erased `cb: Extended.Function` call to wrap typed_ints in BitCast -> list, got {:?}",
            erased_fn.body
        );

        let bad_ty_src = "let f = fn (xs: list[int]) -> int { return xs[0] }\nf(\"bad\")\n";
        let bad_ty_err = expect_hir_err(bad_ty_src);
        assert_eq!(bad_ty_err.diagnostics.len(), 1);
        let d_ty = &bad_ty_err.diagnostics[0];
        assert!(
            d_ty.message.contains("expected 'list[int]', found 'str'"),
            "unexpected closure arg type error: {}",
            d_ty.message
        );
        assert_eq!(
            &bad_ty_src[d_ty.span.start as usize..d_ty.span.end as usize],
            "\"bad\""
        );

        let bad_arity_src = "let f = fn (xs: list[int]) -> int { return xs[0] }\nf()\n";
        let bad_arity_err = expect_hir_err(bad_arity_src);
        assert_eq!(bad_arity_err.diagnostics.len(), 1);
        let d_arity = &bad_arity_err.diagnostics[0];
        assert!(
            d_arity.message.contains("'f' expects 1 argument(s), found 0"),
            "unexpected closure arity error: {}",
            d_arity.message
        );
        assert_eq!(
            &bad_arity_src[d_arity.span.start as usize..d_arity.span.end as usize],
            "f()"
        );

        let bad_inline_src = "(fn (xs: list[int]) -> int { return xs[0] })(\"bad\")\n";
        let bad_inline_err = expect_hir_err(bad_inline_src);
        assert_eq!(bad_inline_err.diagnostics.len(), 1);
        assert!(bad_inline_err.diagnostics[0]
            .message
            .contains("expected 'list[int]', found 'str'"));
    }

    #[test]
    fn variadic_functions_pack_trailing_args_into_list_lit() {
        let hir = source_to_hir(
            r#"
            fn sum_all(...nums: list[int]) -> int {
                let total = 0
                for n in nums {
                    total += n
                }
                return total
            }

            fn tag_vals(prefix: str, ...vals: list[float]) -> str {
                return prefix
            }

            fn bag(...args: list) -> int {
                return len(args)
            }

            let s0 = sum_all()
            let s1 = sum_all(42)
            let s3 = sum_all(1, 2, 3)

            let t0 = tag_vals("empty")
            let t2 = tag_vals("pair", 1, 2.5)

            let typed_xs: list[int] = [7, 8]
            let b0 = bag()
            let b_typed = bag(typed_xs)
            "#,
        );

        let list_any = TyKind::untyped_list();

        for (binding_name, expected_len) in [("s0", 0usize), ("s1", 1usize), ("s3", 3usize)] {
            let init = hir
                .main_body
                .iter()
                .find_map(|s| match s {
                    HirStmt::Let { name, init, .. } if name == binding_name => Some(init),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("missing Let '{}'", binding_name));
            match init {
                HirExpr::Call { func, args, ty } => {
                    assert_eq!(func, "sum_all");
                    assert_eq!(*ty, TyKind::Int64);
                    assert_eq!(args.len(), 1, "variadic call must pack into 1 list param");
                    match &args[0] {
                        HirExpr::ListLit { elements, elem_ty } => {
                            assert_eq!(*elem_ty, TyKind::Int64);
                            assert_eq!(elements.len(), expected_len);
                        }
                        other => panic!("expected packed ListLit for '{}', got {:?}", binding_name, other),
                    }
                }
                other => panic!("expected Call for '{}', got {:?}", binding_name, other),
            }
        }

        for (binding_name, expected_prefix, expected_len) in [
            ("t0", "empty", 0usize),
            ("t2", "pair", 2usize),
        ] {
            let init = hir
                .main_body
                .iter()
                .find_map(|s| match s {
                    HirStmt::Let { name, init, .. } if name == binding_name => Some(init),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("missing Let '{}'", binding_name));
            match init {
                HirExpr::Call { func, args, .. } => {
                    assert_eq!(func, "tag_vals");
                    assert_eq!(args.len(), 2);
                    assert!(
                        matches!(&args[0], HirExpr::StringLit(s) if s == expected_prefix),
                        "expected StringLit('{}'), got {:?}",
                        expected_prefix,
                        args[0]
                    );
                    match &args[1] {
                        HirExpr::ListLit { elements, elem_ty } => {
                            assert_eq!(*elem_ty, TyKind::Float64);
                            assert_eq!(elements.len(), expected_len);
                        }
                        other => panic!("expected packed float ListLit, got {:?}", other),
                    }
                }
                other => panic!("expected Call for '{}', got {:?}", binding_name, other),
            }
        }

        let b_typed_init = hir
            .main_body
            .iter()
            .find_map(|s| match s {
                HirStmt::Let { name, init, .. } if name == "b_typed" => Some(init),
                _ => None,
            })
            .expect("missing b_typed");
        match b_typed_init {
            HirExpr::Call { func, args, .. } => {
                assert_eq!(func, "bag");
                assert_eq!(args.len(), 1);
                assert!(
                    matches!(
                        &args[0],
                        HirExpr::ListLit {
                            elements,
                            elem_ty: TyKind::Any
                        } if matches!(
                            elements.as_slice(),
                            [HirExpr::BitCast { expr, ty }]
                                if *ty == list_any
                                    && matches!(expr.as_ref(), HirExpr::Var { name, .. } if name == "typed_xs")
                        )
                    ),
                    "expected bag(typed_xs) to isolate typed_xs in BitCast -> list inside ListLit(Any), got {:?}",
                    args[0]
                );
            }
            other => panic!("expected Call for b_typed, got {:?}", other),
        }

        let too_few_src =
            "fn tag_vals(prefix: str, ...vals: list[int]) -> str { return prefix }\ntag_vals()\n";
        let too_few_err = expect_hir_err(too_few_src);
        assert!(too_few_err
            .diagnostics
            .iter()
            .any(|d| d.message.contains("'tag_vals' expects at least 1 argument(s), found 0")));

        let bad_vararg_src =
            "fn sum_all(...nums: list[int]) -> int { return len(nums) }\nsum_all(1, \"bad\")\n";
        let bad_vararg_err = expect_hir_err(bad_vararg_src);
        assert_eq!(bad_vararg_err.diagnostics.len(), 1);
        let dv = &bad_vararg_err.diagnostics[0];
        assert!(dv.message.contains("expected 'int', found 'str'"));
        assert_eq!(
            &bad_vararg_src[dv.span.start as usize..dv.span.end as usize],
            "\"bad\""
        );
    }
}
