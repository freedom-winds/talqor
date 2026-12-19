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
    HirClass, HirConstValue, HirEnum, HirEnumVariant, HirExpr, HirExternFunction, HirField,
    HirFunction, HirLowering, HirMatchExprArm, HirMatchPattern, HirMatchStmtArm, HirModule,
    HirParam, HirStmt, HirVtableSlot, ModuleConstInfo, ModuleResolutionContext,
    ResolvedPackageEnvironment, ResolvedPackageModule,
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

        let payload_hir = source_to_hir("enum Shape { Circle(float), Unit }\nlet s = Shape.Circle(2.5)\n");
        let shape_def = payload_hir
            .enum_defs
            .iter()
            .find(|e| e.name == "Shape")
            .expect("payload enum Shape should exist");
        assert!(shape_def.has_payload);
        assert_eq!(shape_def.variants.len(), 2);
        assert_eq!(shape_def.variants[0].payload_tys, vec![TyKind::Float64]);
        assert!(shape_def.variants[1].payload_tys.is_empty());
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
                super_class: None,
                members: vec![ast::ClassMember::Field(ast::FieldDecl {
                    annotations: vec![],
                    mutable: true,
                    is_weak: false,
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

    // -----------------------------------------------------------------------
    // Milestone 2C tests: cross-function & cross-module two-tier `const`,
    // O(1) string byte intrinsics, and string slice step validation
    // -----------------------------------------------------------------------

    #[test]
    fn tier1_module_consts_fold_across_functions_methods_and_closures_with_zero_captures() {
        let hir = source_to_hir(
            r#"
            class Node {
                val: int = 0
            }

            enum Mode {
                Fast = 4,
                Safe,
            }

            // Function declared ABOVE top-level `const`s with unannotated return type!
            fn solar_energy(scale: float) {
                return SOLAR_MASS * scale
            }

            class Orbit {
                fn mask_plus(x: int) -> int {
                    return x + MASK
                }
            }

            const PI = 3.141592653589793
            const SOLAR_MASS = 4.0 * PI * PI
            const MASK = (1 << Mode.Fast) | 3
            const LABEL = "tq-" + "v1.8"
            const FLAG = (3 < 5) && !false
            const WIDENED: float = 4
            const OPT_F: float? = 2.5
            const EMPTY_NODE: Node? = none
            const ANY_C: Extended.Any = 42
            const CASTED = (int)(3.75) + (int)('A')
            const DIV_ZERO = 10 / 0

            fn make_adder() -> Extended.Function {
                return (x: int) => x + MASK
            }

            fn shadowed_pi(PI: float) -> float {
                let local_cb = () => PI + 1.0
                return local_cb()
            }

            let top_closure = fn () -> str {
                return LABEL
            }

            let read_opt = OPT_F
            let read_empty = EMPTY_NODE
            let read_any = ANY_C
            "#,
        );

        // 1. Verify `hir.consts` Tier-1 folded values and `slot_key == None`
        assert!(matches!(
            hir.consts.get("PI"),
            Some(ModuleConstInfo {
                ty: TyKind::Float64,
                value: Some(HirConstValue::Float(v)),
                slot_key: None,
                is_imported: false,
                ..
            }) if (*v - 3.141592653589793).abs() < 1e-15
        ));
        assert!(matches!(
            hir.consts.get("SOLAR_MASS"),
            Some(ModuleConstInfo {
                ty: TyKind::Float64,
                value: Some(HirConstValue::Float(v)),
                slot_key: None,
                is_imported: false,
                ..
            }) if (*v - (4.0 * 3.141592653589793 * 3.141592653589793)).abs() < 1e-12
        ));
        assert_eq!(
            hir.consts.get("MASK").and_then(|c| c.value.as_ref()),
            Some(&HirConstValue::Int((1 << 4) | 3))
        );
        assert_eq!(
            hir.consts.get("LABEL").and_then(|c| c.value.as_ref()),
            Some(&HirConstValue::Str("tq-v1.8".to_string()))
        );
        assert_eq!(
            hir.consts.get("FLAG").and_then(|c| c.value.as_ref()),
            Some(&HirConstValue::Bool(true))
        );
        assert!(matches!(
            hir.consts.get("WIDENED"),
            Some(ModuleConstInfo {
                ty: TyKind::Float64,
                value: Some(HirConstValue::Float(v)),
                slot_key: None,
                is_imported: false,
                ..
            }) if (*v - 4.0).abs() < 1e-12
        ));
        assert_eq!(
            hir.consts.get("CASTED").and_then(|c| c.value.as_ref()),
            Some(&HirConstValue::Int(3 + 65))
        );
        // Division by zero must NOT be silently mis-folded into Tier-1
        assert!(matches!(
            hir.consts.get("DIV_ZERO"),
            Some(ModuleConstInfo {
                ty: TyKind::Int64,
                value: None,
                slot_key: Some(k),
                is_imported: false,
                ..
            }) if *k > 0
        ));

        // Pure Tier-1 `const`s emit no `Let` in `main_body`
        assert!(!hir
            .main_body
            .iter()
            .any(|s| matches!(s, HirStmt::Let { name, .. } if name == "PI" || name == "SOLAR_MASS")));

        // 2. Function declared ABOVE `const`s inferred `Float64` and folded `SOLAR_MASS` inline
        let solar_fn = hir
            .functions
            .iter()
            .find(|f| f.name == "solar_energy")
            .expect("missing solar_energy");
        assert_eq!(solar_fn.return_ty, TyKind::Float64);
        assert!(matches!(
            solar_fn.body.as_slice(),
            [HirStmt::Return(Some(HirExpr::Binary {
                left,
                ty: TyKind::Float64,
                ..
            }))] if matches!(left.as_ref(), HirExpr::FloatLit(_))
        ));

        // 3. Method declared ABOVE `const` folded `MASK` inline
        let orbit_method = hir
            .functions
            .iter()
            .find(|f| f.name == "Orbit_mask_plus")
            .expect("missing Orbit_mask_plus");
        assert!(matches!(
            orbit_method.body.as_slice(),
            [HirStmt::Return(Some(HirExpr::Binary {
                right,
                ty: TyKind::Int64,
                ..
            }))] if matches!(right.as_ref(), HirExpr::IntLit(19))
        ));

        // 4. Closures referencing unshadowed module `const`s have `captures.is_empty()`!
        let closure_fns: Vec<&HirFunction> = hir
            .functions
            .iter()
            .filter(|f| f.is_closure_body)
            .collect();
        assert_eq!(closure_fns.len(), 3);
        // `make_adder`'s arrow closure `(x: int) => x + MASK`
        assert!(
            closure_fns[0].captures.is_empty(),
            "expected empty captures for closure reading module const MASK, got {:?}",
            closure_fns[0].captures
        );
        // `shadowed_pi`'s closure `() => PI + 1.0` captures local parameter `PI`!
        assert_eq!(
            closure_fns[1].captures,
            vec![("PI".to_string(), TyKind::Float64)]
        );
        // `top_closure` reading `LABEL` at top level
        assert!(
            closure_fns[2].captures.is_empty(),
            "expected empty captures for top-level closure reading LABEL, got {:?}",
            closure_fns[2].captures
        );

        // 5. Annotated `T?` and `Extended.Any` Tier-1 reads wrap raw literals in `BitCast`
        let opt_f64 = TyKind::nullable(TyKind::Float64);
        let opt_node = TyKind::nullable(TyKind::Class("Node".to_string()));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                init: HirExpr::BitCast { expr, ty },
                ..
            } if name == "read_opt"
                && *ty == opt_f64
                && matches!(expr.as_ref(), HirExpr::FloatLit(v) if (*v - 2.5).abs() < 1e-12)
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                init: HirExpr::BitCast { expr, ty },
                ..
            } if name == "read_empty"
                && *ty == opt_node
                && matches!(expr.as_ref(), HirExpr::NoneLit)
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                init: HirExpr::BitCast { expr, ty },
                ..
            } if name == "read_any"
                && *ty == TyKind::Any
                && matches!(expr.as_ref(), HirExpr::IntLit(42))
        )));

        // 6. Const-to-const forward reference fails fast with exact `Span`
        let fwd_src = "const A = B + 1\nconst B = 10\n";
        let fwd_err = expect_hir_err(fwd_src);
        assert_eq!(fwd_err.diagnostics.len(), 1);
        let df = &fwd_err.diagnostics[0];
        assert!(df.message.contains("undefined variable 'B'"));
        assert_eq!(&fwd_src[df.span.start as usize..df.span.end as usize], "B");

        // 7. Const reassignment inside function fails fast with exact `Span`
        let reassign_src = "const LIMIT = 100\nfn bad() {\n    LIMIT = 200\n}\n";
        let reassign_err = expect_hir_err(reassign_src);
        assert_eq!(reassign_err.diagnostics.len(), 1);
        let dr = &reassign_err.diagnostics[0];
        assert!(dr.message.contains("cannot assign to const variable 'LIMIT'"));
        assert_eq!(
            &reassign_src[dr.span.start as usize..dr.span.end as usize],
            "LIMIT = 200"
        );

        let compound_reassign_src = "const LIMIT = 100\nfn bad() {\n    LIMIT += 5\n}\n";
        let compound_err = expect_hir_err(compound_reassign_src);
        assert_eq!(compound_err.diagnostics.len(), 1);
        let dc = &compound_err.diagnostics[0];
        assert!(dc.message.contains("cannot assign to const variable 'LIMIT'"));
        assert_eq!(
            &compound_reassign_src[dc.span.start as usize..dc.span.end as usize],
            "LIMIT += 5"
        );
    }

    #[test]
    fn tier2_module_consts_cross_module_imports_and_immutability_work() {
        let pkg_src = r#"
            export Vec2, TAU, PRIMES, read_secret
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
                fn norm2() -> float {
                    return self.x * self.x + self.y * self.y
                }
            }
            const TAU = 6.283185307179586
            export const EULER = 2.718281828459045
            export const UNIT_X = Vec2(1.0, 0.0)
            const PRIMES: list[int] = [2, 3, 5, 7]
            const SECRET_OFFSET: list[int] = [99]
            fn read_secret() -> int {
                return SECRET_OFFSET[0]
            }
        "#;

        let mut package_env = ResolvedPackageEnvironment::new();
        package_env.insert_module(
            "consts_pkg",
            ResolvedPackageModule::new(pkg_src, "<pkg>/consts_pkg.tq", "pkg:consts_pkg"),
        );

        let main_src = r#"
            from consts_pkg import Vec2, TAU, EULER, UNIT_X, PRIMES, read_secret

            // Function declared ABOVE local Tier-2 `const`s
            fn sum_first_two() {
                return LUT[0] + PRIMES[1]
            }

            const LUT: list[int] = [10, 20, 30]
            const ORIGIN = Vec2(0.0, 0.0)

            fn check_all() -> float {
                let f = () => LUT[2]
                return TAU + EULER + UNIT_X.norm2() + ORIGIN.x + (float)(f() + read_secret())
            }
        "#;

        let (program, parse_diag) = crate::parser::parse(main_src);
        assert!(
            !parse_diag.has_errors(),
            "parse errors: {}",
            parse_diag.format(main_src, "<test>")
        );
        let hir = HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None).with_package_env(package_env.clone()),
        )
        .lower(&program)
        .unwrap_or_else(|d| panic!("HIR errors: {}", d.format(main_src, "<test>")));

        // Verify `hir.consts` retains only this module's own constants (`LUT`, `ORIGIN`)
        // and does not transitively leak privately imported constants (`PRIMES`, `UNIT_X`, `TAU`).
        let lut_key = hir
            .consts
            .get("LUT")
            .and_then(|c| c.slot_key)
            .expect("expected Tier-2 slot_key for LUT");
        let origin_key = hir
            .consts
            .get("ORIGIN")
            .and_then(|c| c.slot_key)
            .expect("expected Tier-2 slot_key for ORIGIN");
        assert!(lut_key > 0 && origin_key > 0 && lut_key != origin_key);
        assert!(!hir.consts.contains_key("PRIMES"));
        assert!(!hir.consts.contains_key("UNIT_X"));
        assert!(!hir.consts.contains_key("TAU"));
        assert!(!hir.consts.contains_key("SECRET_OFFSET"));

        // Function declared above `LUT` inferred `Int64` and emitted `ModuleConstGet` for both `LUT` and imported `PRIMES`
        let sum_fn = hir
            .functions
            .iter()
            .find(|f| f.name == "sum_first_two")
            .expect("missing sum_first_two");
        assert_eq!(sum_fn.return_ty, TyKind::Int64);
        let primes_key = match sum_fn.body.as_slice() {
            [HirStmt::Return(Some(HirExpr::Binary { left, right, .. }))] => {
                assert!(matches!(
                    left.as_ref(),
                    HirExpr::IndexGet { object, .. }
                        if matches!(object.as_ref(), HirExpr::ModuleConstGet { slot_key, .. } if *slot_key == lut_key)
                ));
                match right.as_ref() {
                    HirExpr::IndexGet { object, .. } => match object.as_ref() {
                        HirExpr::ModuleConstGet { slot_key, .. } => *slot_key,
                        other => panic!("expected ModuleConstGet for PRIMES, got {:?}", other),
                    },
                    other => panic!("expected IndexGet for PRIMES[1], got {:?}", other),
                }
            }
            other => panic!("unexpected sum_first_two body: {:?}", other),
        };
        assert!(primes_key > 0 && primes_key != lut_key);

        // Verify `ModuleConstInit` statements exist in `main_body` for both imported and local Tier-2 consts
        for expected_key in [primes_key, lut_key, origin_key] {
            let init_count = hir
                .main_body
                .iter()
                .filter(|s| {
                    matches!(
                        s,
                        HirStmt::ModuleConstInit { slot_key, .. } if *slot_key == expected_key
                    )
                })
                .count();
            assert_eq!(
                init_count, 1,
                "expected exactly one ModuleConstInit for slot_key {}",
                expected_key
            );
        }

        // Closure reading Tier-2 `LUT` has zero captures and reads via `ModuleConstGet`
        let closure_fn = hir
            .functions
            .iter()
            .find(|f| f.is_closure_body)
            .expect("missing synthesized closure");
        assert!(closure_fn.captures.is_empty());

        // Unexported `SECRET_OFFSET` cannot be imported explicitly
        let unexp_src = "from consts_pkg import SECRET_OFFSET\n";
        let (unexp_prog, unexp_pdiag) = crate::parser::parse(unexp_src);
        assert!(!unexp_pdiag.has_errors());
        let unexp_err = HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None).with_package_env(package_env),
        )
        .lower(&unexp_prog)
        .expect_err("importing unexported const must fail");
        assert!(unexp_err
            .diagnostics
            .iter()
            .any(|d| d.message.contains("'SECRET_OFFSET' is not exported from module")));

        // Tier-2 container & value-struct immutability diagnostics with exact `Span`s
        let idx_mut_src = "const LUT: list[int] = [1, 2, 3]\nfn bad() {\n    LUT[0] = 9\n}\n";
        let idx_err = expect_hir_err(idx_mut_src);
        assert_eq!(idx_err.diagnostics.len(), 1);
        let d_idx = &idx_err.diagnostics[0];
        assert!(d_idx.message.contains("cannot mutate const variable 'LUT'"));
        assert_eq!(
            &idx_mut_src[d_idx.span.start as usize..d_idx.span.end as usize],
            "LUT[0] = 9"
        );

        let append_mut_src = "const LUT: list[int] = [1, 2, 3]\nfn bad() {\n    append(LUT, 4)\n}\n";
        let append_err = expect_hir_err(append_mut_src);
        assert_eq!(append_err.diagnostics.len(), 1);
        let d_app = &append_err.diagnostics[0];
        assert!(d_app.message.contains("cannot mutate const variable 'LUT'"));
        assert_eq!(
            &append_mut_src[d_app.span.start as usize..d_app.span.end as usize],
            "append(LUT, 4)"
        );

        let struct_mut_src = concat!(
            "struct Vec2 {\n",
            "    x: float = 0.0\n",
            "    y: float = 0.0\n",
            "    fn translate(dx: float, dy: float) {\n",
            "        self.x += dx\n",
            "        self.y += dy\n",
            "    }\n",
            "}\n",
            "const ORIGIN = Vec2(1.0, 2.0)\n",
            "fn bad() {\n",
            "    ORIGIN.translate(1.0, 1.0)\n",
            "}\n",
        );
        let struct_err = expect_hir_err(struct_mut_src);
        assert_eq!(struct_err.diagnostics.len(), 1);
        let d_st = &struct_err.diagnostics[0];
        assert!(d_st
            .message
            .contains("cannot call mutating method 'translate' on const struct variable 'ORIGIN'"));
        assert_eq!(
            &struct_mut_src[d_st.span.start as usize..d_st.span.end as usize],
            "ORIGIN.translate(1.0, 1.0)"
        );
    }

    #[test]
    fn string_byte_intrinsics_return_inference_and_slice_step_diagnostic_work() {
        let hir = source_to_hir(
            r#"
            from string import str_byte_len, str_byte_at, str_slice, byte_len, byte_at, byte_slice

            fn infer_blen(s: str) {
                return str_byte_len(s)
            }
            fn infer_bat(s: str, i: int) {
                return str_byte_at(s, i)
            }
            fn infer_bslice(s: str) {
                return str_slice(s, 0, byte_len(s))
            }
            fn infer_alias_slice(s: str) {
                return byte_slice(s, 0, byte_at(s, 0))
            }

            let s = "hello"
            let n1 = infer_blen(s)
            let b0 = infer_bat(s, 0)
            let sub1 = infer_bslice(s)
            let sub2 = infer_alias_slice(s)
            let ok_slice = s[1:4]
            "#,
        );

        for (fn_name, expected_ret, expected_sym) in [
            ("infer_blen", TyKind::Int64, "talqor_str_byte_len"),
            ("infer_bat", TyKind::Int64, "talqor_str_byte_at"),
            (
                "infer_bslice",
                TyKind::String,
                "talqor_str_byte_slice_checked",
            ),
            (
                "infer_alias_slice",
                TyKind::String,
                "talqor_str_byte_slice_checked",
            ),
        ] {
            let func = hir
                .functions
                .iter()
                .find(|f| f.name == fn_name)
                .unwrap_or_else(|| panic!("missing function '{}'", fn_name));
            assert_eq!(func.return_ty, expected_ret);
            assert!(
                matches!(
                    func.body.as_slice(),
                    [HirStmt::Return(Some(HirExpr::RuntimeIntrinsic {
                        func: sym,
                        ret_ty,
                        ..
                    }))] if sym == expected_sym && *ret_ty == expected_ret
                ),
                "unexpected body for '{}': {:?}",
                fn_name,
                func.body
            );
        }

        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let { name, ty: TyKind::Int64, .. } if name == "n1"
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let { name, ty: TyKind::String, .. } if name == "sub1"
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                ty: TyKind::String,
                init: HirExpr::SliceGet { obj_ty: TyKind::String, .. },
            } if name == "ok_slice"
        )));

        // `s[0:4:2]` must emit a compile-time diagnostic at `ste.span` ("2")
        let step_src = "let s = \"abcdef\"\nlet bad = s[0:4:2]\n";
        let step_err = expect_hir_err(step_src);
        assert_eq!(step_err.diagnostics.len(), 1);
        let ds = &step_err.diagnostics[0];
        assert_eq!(ds.message, "string slice step is not supported");
        assert_eq!(
            &step_src[ds.span.start as usize..ds.span.end as usize],
            "2"
        );
    }

    // -----------------------------------------------------------------------
    // Milestone 2C conformance fixes: [P0-1], [P0-4], [P1-1], [P1-2], [P1-3],
    // [P1-5], and [P1-6]
    // -----------------------------------------------------------------------

    #[test]
    fn closure_const_abi_signatures_propagate_across_modules_forward_aliases_and_pass1_inference() {
        let pkg_src = r#"
            export const SCALE = (x: float) => x * 2.5
            export const FMT_INT = (n: int) => str(n)
        "#;
        let mut package_env = ResolvedPackageEnvironment::new();
        package_env.insert_module(
            "closure_pkg",
            ResolvedPackageModule::new(pkg_src, "<pkg>/closure_pkg.tq", "pkg:closure_pkg"),
        );

        let main_src = r#"
            from closure_pkg import SCALE, FMT_INT

            // Functions declared ABOVE local closure constants & forward-referenced aliases
            fn apply_imported(v: int) {
                return SCALE(v)
            }
            fn apply_forward_alias(v: int) {
                return ALIAS(v)
            }
            fn apply_chained(v: int) {
                return WRAP(v)
            }

            const BASE = (x: float) => x * 2.5
            const ALIAS = BASE
            const WRAP = (x: float) => SCALE(x)

            let scaled_lit = SCALE(4)
            let aliased_lit = ALIAS(4)
            let wrapped_lit = WRAP(4)
            let formatted = FMT_INT(42)
        "#;

        let (program, parse_diag) = crate::parser::parse(main_src);
        assert!(
            !parse_diag.has_errors(),
            "parse errors: {}",
            parse_diag.format(main_src, "<test>")
        );
        let hir = HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None).with_package_env(package_env.clone()),
        )
        .lower(&program)
        .unwrap_or_else(|d| panic!("HIR errors: {}", d.format(main_src, "<test>")));

        for const_name in ["BASE", "ALIAS", "WRAP"] {
            let info = hir
                .consts
                .get(const_name)
                .unwrap_or_else(|| panic!("missing const '{}'", const_name));
            assert_eq!(info.ty, TyKind::Closure);
            assert_eq!(info.closure_param_tys, Some(vec![TyKind::Float64]));
            assert_eq!(info.closure_ret_ty, Some(TyKind::Float64));
            assert!(!info.is_imported);
        }

        for fn_name in ["apply_imported", "apply_forward_alias", "apply_chained"] {
            let func = hir
                .functions
                .iter()
                .find(|f| f.name == fn_name)
                .unwrap_or_else(|| panic!("missing function '{}'", fn_name));
            assert_eq!(
                func.return_ty,
                TyKind::Float64,
                "expected '{}' to infer Float64 return type",
                fn_name
            );
            assert!(
                matches!(
                    func.body.as_slice(),
                    [HirStmt::Return(Some(HirExpr::ClosureCall {
                        args,
                        ret_ty: TyKind::Float64,
                        ..
                    }))] if matches!(args.as_slice(), [HirExpr::FloatCastCall { .. }])
                ),
                "expected '{}' to coerce int arg to float and return Float64, got {:?}",
                fn_name,
                func.body
            );
        }

        for var_name in ["scaled_lit", "aliased_lit", "wrapped_lit"] {
            assert!(
                hir.main_body.iter().any(|s| matches!(
                    s,
                    HirStmt::Let {
                        name,
                        ty: TyKind::Float64,
                        init: HirExpr::ClosureCall {
                            args,
                            ret_ty: TyKind::Float64,
                            ..
                        }
                    } if name == var_name
                        && matches!(args.as_slice(), [HirExpr::FloatLit(v)] if (*v - 4.0).abs() < 1e-12)
                )),
                "expected '{}' to coerce IntLit(4) -> FloatLit(4.0) with Float64 ClosureCall, got {:?}",
                var_name,
                hir.main_body
            );
        }

        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                ty: TyKind::String,
                init: HirExpr::ClosureCall {
                    ret_ty: TyKind::String,
                    ..
                }
            } if name == "formatted"
        )));

        // Imported closure const also validates argument types
        let bad_src = "from closure_pkg import SCALE\nlet x = SCALE(\"bad\")\n";
        let (bad_prog, bad_pdiag) = crate::parser::parse(bad_src);
        assert!(!bad_pdiag.has_errors());
        let bad_err = HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None).with_package_env(package_env),
        )
        .lower(&bad_prog)
        .expect_err("expected type mismatch on cross-module closure const call");
        assert!(bad_err
            .diagnostics
            .iter()
            .any(|d| d.message.contains("expected 'float', found 'str'")));
    }

    #[test]
    fn tier1_whole_float_str_formatting_and_strict_eq_type_strict_folding_work() {
        let hir = source_to_hir(
            r#"
            const S_WHOLE = str(3.0)
            const S_CAST_WHOLE = (str)(3.0)
            const S_NEG_ZERO = str(-0.0)
            const S_CAST_NEG_ZERO = (str)(-0.0)
            const S_FRACT = str(3.25)

            const STRICT_MIXED = 1 === 1.0
            const LOOSE_MIXED = 1 == 1.0
            const STRICT_INT_EQ = 7 === 7
            const STRICT_INT_NE = 7 === 8
            const STRICT_FLOAT_EQ = 2.5 === 2.5
            const STRICT_BOOL_EQ = true === true
            const STRICT_STR_EQ = "tq" === "tq"

            const OPT_NONE: int? = none
            const OPT_ONE: int? = 1
            const STRICT_NONE_EQ = OPT_NONE === none
            const STRICT_NONE_MISMATCH = OPT_ONE === none
            const STRICT_OPT_MIXED = OPT_ONE === 1.0
            "#,
        );

        let get_val = |name: &str| -> Option<&HirConstValue> {
            hir.consts.get(name).and_then(|c| c.value.as_ref())
        };

        assert_eq!(get_val("S_WHOLE"), Some(&HirConstValue::Str("3.0".to_string())));
        assert_eq!(
            get_val("S_CAST_WHOLE"),
            Some(&HirConstValue::Str("3.0".to_string()))
        );
        assert_eq!(
            get_val("S_NEG_ZERO"),
            Some(&HirConstValue::Str("-0.0".to_string()))
        );
        assert_eq!(
            get_val("S_CAST_NEG_ZERO"),
            Some(&HirConstValue::Str("-0.0".to_string()))
        );
        assert_eq!(
            get_val("S_FRACT"),
            Some(&HirConstValue::Str("3.25".to_string()))
        );

        assert_eq!(get_val("STRICT_MIXED"), Some(&HirConstValue::Bool(false)));
        assert_eq!(get_val("LOOSE_MIXED"), Some(&HirConstValue::Bool(true)));
        assert_eq!(get_val("STRICT_INT_EQ"), Some(&HirConstValue::Bool(true)));
        assert_eq!(get_val("STRICT_INT_NE"), Some(&HirConstValue::Bool(false)));
        assert_eq!(get_val("STRICT_FLOAT_EQ"), Some(&HirConstValue::Bool(true)));
        assert_eq!(get_val("STRICT_BOOL_EQ"), Some(&HirConstValue::Bool(true)));
        assert_eq!(get_val("STRICT_STR_EQ"), Some(&HirConstValue::Bool(true)));
        assert_eq!(get_val("STRICT_NONE_EQ"), Some(&HirConstValue::Bool(true)));
        assert_eq!(
            get_val("STRICT_NONE_MISMATCH"),
            Some(&HirConstValue::Bool(false))
        );
        assert_eq!(get_val("STRICT_OPT_MIXED"), Some(&HirConstValue::Bool(false)));
    }

    #[test]
    fn qualified_module_consts_aliased_const_imports_and_non_leaking_hir_consts_work() {
        let mod_a_src = r#"
            export const TAU = 6.283185307179586
            export const LUT: list[int] = [10, 20]
            export const SCALE = (x: float) => x * 2.5
        "#;
        // Module B imports privately from A and has `has_exports == false`
        let mod_b_src = r#"
            from mod_a import TAU, LUT
            fn b_first() -> int {
                return LUT[0]
            }
        "#;

        let mut package_env = ResolvedPackageEnvironment::new();
        package_env.insert_module(
            "mod_a",
            ResolvedPackageModule::new(mod_a_src, "<pkg>/mod_a.tq", "pkg:mod_a"),
        );
        package_env.insert_module(
            "mod_b",
            ResolvedPackageModule::new(mod_b_src, "<pkg>/mod_b.tq", "pkg:mod_b"),
        );

        // 1. Verify B's `HirModule.consts` does not contain privately imported `TAU` or `LUT`,
        // and importing `mod_b` into C does NOT transitively leak `TAU` or `LUT`.
        let (b_prog, b_pdiag) = crate::parser::parse(mod_b_src);
        assert!(!b_pdiag.has_errors());
        let b_hir = HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None).with_package_env(package_env.clone()),
        )
        .lower(&b_prog)
        .expect("mod_b should lower cleanly");
        assert!(
            b_hir.consts.is_empty(),
            "privately imported consts must not leak into HirModule.consts: {:?}",
            b_hir.consts
        );

        let leak_check_src = "import mod_b\nlet leaked = mod_b.TAU\n";
        let (leak_prog, leak_pdiag) = crate::parser::parse(leak_check_src);
        assert!(!leak_pdiag.has_errors());
        let leak_err = HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None).with_package_env(package_env.clone()),
        )
        .lower(&leak_prog)
        .expect_err("mod_b must not leak mod_a's TAU");
        assert_eq!(leak_err.diagnostics.len(), 1);
        assert!(leak_err.diagnostics[0]
            .message
            .contains("module 'mod_b' has no exported constant 'TAU'"));

        // 2. Qualified `mod.CONST`, `alias.CONST`, `from mod import CONST as ALIAS`,
        // qualified closure const call, and local variable shadowing of module qualifier.
        let main_src = r#"
            import mod_a
            import mod_a as ma
            from mod_a import SCALE as MUL25
            from mod_a import TAU as MY_TAU

            class Holder {
                TAU: int = 99
            }

            fn infer_qual_closure(v: int) {
                return ma.SCALE(v)
            }
            fn infer_aliased_closure(v: int) {
                return MUL25(v)
            }
            fn shadowed_qualifier() -> int {
                let ma = Holder()
                return ma.TAU
            }

            const DOUBLE_TAU = 2.0 * ma.TAU
            let q_tau = mod_a.TAU + ma.TAU + MY_TAU
            let q_lut = mod_a.LUT[0] + ma.LUT[1]
            let q_call1 = mod_a.SCALE(4)
            let q_call2 = ma.SCALE(4)
            let q_call3 = MUL25(4)
        "#;

        let (program, pdiag) = crate::parser::parse(main_src);
        assert!(!pdiag.has_errors(), "{}", pdiag.format(main_src, "<test>"));
        let hir = HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None).with_package_env(package_env.clone()),
        )
        .lower(&program)
        .unwrap_or_else(|d| panic!("HIR errors: {}", d.format(main_src, "<test>")));

        assert!(matches!(
            hir.consts.get("DOUBLE_TAU"),
            Some(ModuleConstInfo {
                ty: TyKind::Float64,
                value: Some(HirConstValue::Float(v)),
                slot_key: None,
                ..
            }) if (*v - 2.0 * 6.283185307179586).abs() < 1e-12
        ));

        for fn_name in ["infer_qual_closure", "infer_aliased_closure"] {
            let func = hir.functions.iter().find(|f| f.name == fn_name).unwrap();
            assert_eq!(func.return_ty, TyKind::Float64);
        }
        let shadowed_fn = hir
            .functions
            .iter()
            .find(|f| f.name == "shadowed_qualifier")
            .unwrap();
        assert_eq!(shadowed_fn.return_ty, TyKind::Int64);

        for var_name in ["q_call1", "q_call2", "q_call3"] {
            assert!(hir.main_body.iter().any(|s| matches!(
                s,
                HirStmt::Let {
                    name,
                    ty: TyKind::Float64,
                    init: HirExpr::ClosureCall {
                        args,
                        ret_ty: TyKind::Float64,
                        ..
                    }
                } if name == var_name
                    && matches!(args.as_slice(), [HirExpr::FloatLit(v)] if (*v - 4.0).abs() < 1e-12)
            )));
        }

        // 3. Missing qualified constant & qualified constant assignment diagnostics (zero cascading errors)
        for (bad_src, expected_msg, expected_span_text) in [
            (
                "import mod_a as ma\nlet x = ma.NOPE\n",
                "module 'ma' has no exported constant 'NOPE'",
                "NOPE",
            ),
            (
                "import mod_a as ma\nma.TAU = 1.0\n",
                "cannot assign to const variable 'ma.TAU'",
                "ma.TAU = 1.0",
            ),
            (
                "import mod_a as ma\nma.TAU += 1.0\n",
                "cannot assign to const variable 'ma.TAU'",
                "ma.TAU += 1.0",
            ),
        ] {
            let (bp, bpd) = crate::parser::parse(bad_src);
            assert!(!bpd.has_errors());
            let bag = HirLowering::new_with_module_resolution_context(
                ModuleResolutionContext::new(None).with_package_env(package_env.clone()),
            )
            .lower(&bp)
            .expect_err("expected HIR diagnostic");
            assert_eq!(
                bag.diagnostics.len(),
                1,
                "expected single non-cascading diagnostic for {:?}, got {:?}",
                bad_src,
                bag.diagnostics
            );
            let d = &bag.diagnostics[0];
            assert_eq!(d.message, expected_msg);
            assert_eq!(
                &bad_src[d.span.start as usize..d.span.end as usize],
                expected_span_text
            );
        }
    }

    #[test]
    fn str_byte_methods_checked_slice_routing_and_diagnostics_work() {
        let hir = source_to_hir(
            r#"
            fn m_blen(s: str) {
                return s.byte_len()
            }
            fn m_bat(s: str, i: int) {
                return s.byte_at(i)
            }
            fn m_bslice(s: str, start: int, end: int) {
                return s.byte_slice(start, end)
            }

            let text = "talqor"
            let n = text.byte_len()
            let b = text.byte_at(1)
            let sub = text.byte_slice(1, 4)
            "#,
        );

        for (fn_name, expected_ret, expected_sym, expected_arity) in [
            ("m_blen", TyKind::Int64, "talqor_str_byte_len", 1usize),
            ("m_bat", TyKind::Int64, "talqor_str_byte_at", 2usize),
            (
                "m_bslice",
                TyKind::String,
                "talqor_str_byte_slice_checked",
                3usize,
            ),
        ] {
            let func = hir.functions.iter().find(|f| f.name == fn_name).unwrap();
            assert_eq!(func.return_ty, expected_ret);
            assert!(matches!(
                func.body.as_slice(),
                [HirStmt::Return(Some(HirExpr::RuntimeIntrinsic {
                    func: sym,
                    args,
                    arg_types,
                    ret_ty,
                }))] if sym == expected_sym
                    && args.len() == expected_arity
                    && arg_types.len() == expected_arity
                    && arg_types[0] == TyKind::String
                    && *ret_ty == expected_ret
            ));
        }

        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let { name, ty: TyKind::Int64, .. } if name == "n"
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let { name, ty: TyKind::Int64, .. } if name == "b"
        )));
        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                ty: TyKind::String,
                init: HirExpr::RuntimeIntrinsic { func, .. }
            } if name == "sub" && func == "talqor_str_byte_slice_checked"
        )));

        for (bad_src, expected_substr, expected_span) in [
            (
                "let s = \"abc\"\nlet n = s.byte_len(1)\n",
                "'str.byte_len' expects 0 argument(s), found 1",
                "s.byte_len(1)",
            ),
            (
                "let s = \"abc\"\nlet b = s.byte_at()\n",
                "'str.byte_at' expects 1 argument(s), found 0",
                "s.byte_at()",
            ),
            (
                "let s = \"abc\"\nlet b = s.byte_at(\"bad\")\n",
                "expected 'int', found 'str'",
                "\"bad\"",
            ),
            (
                "let s = \"abc\"\nlet t = s.byte_slice(0)\n",
                "'str.byte_slice' expects 2 argument(s), found 1",
                "s.byte_slice(0)",
            ),
            (
                "let s = \"abc\"\nlet t = s.byte_slice(0, \"bad\")\n",
                "expected 'int', found 'str'",
                "\"bad\"",
            ),
        ] {
            let err = expect_hir_err(bad_src);
            assert_eq!(
                err.diagnostics.len(),
                1,
                "expected single diagnostic for {:?}, got {:?}",
                bad_src,
                err.diagnostics
            );
            let d = &err.diagnostics[0];
            assert!(
                d.message.contains(expected_substr),
                "expected '{}' in '{}'",
                expected_substr,
                d.message
            );
            assert_eq!(
                &bad_src[d.span.start as usize..d.span.end as usize],
                expected_span
            );
        }
    }

    #[test]
    fn block_local_and_top_level_const_containers_reject_direct_mutations_with_exact_spans() {
        for (bad_src, expected_msg, expected_span) in [
            (
                "fn bad() {\n    const lut = [1, 2, 3]\n    lut[0] = 99\n}\n",
                "cannot mutate const variable 'lut' via index assignment",
                "lut[0] = 99",
            ),
            (
                "fn bad() {\n    const lut = [1, 2, 3]\n    lut[0] += 1\n}\n",
                "cannot mutate const variable 'lut' via index assignment",
                "lut[0] += 1",
            ),
            (
                "fn bad() {\n    const lut = [1, 2, 3]\n    append(lut, 4)\n}\n",
                "cannot mutate const variable 'lut' via 'append'",
                "append(lut, 4)",
            ),
            (
                "fn bad() {\n    const lut = [1, 2, 3]\n    let f = fn () {\n        append(lut, 4)\n    }\n}\n",
                "cannot mutate const variable 'lut' via 'append'",
                "append(lut, 4)",
            ),
            (
                "const LUT: list[int] = [1, 2, 3]\nfn bad() {\n    LUT[0] += 1\n}\n",
                "cannot mutate const variable 'LUT' via index assignment",
                "LUT[0] += 1",
            ),
        ] {
            let err = expect_hir_err(bad_src);
            assert_eq!(
                err.diagnostics.len(),
                1,
                "expected single diagnostic for {:?}, got {:?}",
                bad_src,
                err.diagnostics
            );
            let d = &err.diagnostics[0];
            assert_eq!(d.message, expected_msg);
            assert_eq!(
                &bad_src[d.span.start as usize..d.span.end as usize],
                expected_span
            );
        }
    }

    // -----------------------------------------------------------------------
    // Milestone 2D tests: `weak` fields & locals, weak-capture closures,
    // cross-module `HirField.is_weak`, `gc_collect()`, and exact diagnostics
    // -----------------------------------------------------------------------

    #[test]
    fn weak_class_fields_implicit_defaults_and_constructor_sugar_work() {
        let hir = source_to_hir(
            r#"
            class Node {
                val: int = 0
            }

            class Child {
                id: int = 1
                weak parent: Node?
                let weak sibling: Node? = none
                const weak root: Node? = none
                private weak secret: Node? = none
                weak inferred_parent = Node(9)

                fn secret_val() -> int {
                    let cur = self.secret
                    if cur != none {
                        return cur.val
                    }
                    return -1
                }
            }

            class FixedParent {
                const weak parent: Node?
                fn _init(p: Node?) {
                    self.parent = p
                }
            }

            fn read_parent(c: Child) {
                return c.parent
            }

            let n = Node(42)
            let opt_n: Node? = n
            let c_default = Child()
            let c_omit_weak = Child(7)
            let c_from_non_null = Child(8, n, opt_n, n, none, n)
            let fp1 = FixedParent(n)
            let fp2 = FixedParent(none)
            c_default.parent = n
            c_default.parent = none
            let p_out = read_parent(c_from_non_null)
            "#,
        );

        let opt_node = TyKind::nullable(TyKind::Class("Node".to_string()));
        let child = hir
            .classes
            .iter()
            .find(|c| c.name == "Child")
            .expect("missing Child class");
        assert_eq!(child.fields.len(), 6);

        // Field 0 (`id`) is non-weak
        assert_eq!(child.fields[0].name, "id");
        assert!(!child.fields[0].is_weak);
        assert!(!child.fields[0].is_const);
        assert!(!child.fields[0].is_private);

        // Field 1 (`weak parent: Node?`) has `is_weak == true` and implicit `Some(NoneLit)` default
        assert_eq!(child.fields[1].name, "parent");
        assert_eq!(child.fields[1].ty, opt_node);
        assert!(child.fields[1].is_weak);
        assert!(!child.fields[1].is_const);
        assert!(!child.fields[1].is_private);
        assert!(matches!(child.fields[1].default, Some(HirExpr::NoneLit)));

        // Field 2 (`let weak sibling: Node? = none`)
        assert_eq!(child.fields[2].name, "sibling");
        assert_eq!(child.fields[2].ty, opt_node);
        assert!(child.fields[2].is_weak);
        assert!(!child.fields[2].is_const);

        // Field 3 (`const weak root: Node? = none`)
        assert_eq!(child.fields[3].name, "root");
        assert_eq!(child.fields[3].ty, opt_node);
        assert!(child.fields[3].is_weak);
        assert!(child.fields[3].is_const);

        // Field 4 (`private weak secret: Node? = none`)
        assert_eq!(child.fields[4].name, "secret");
        assert_eq!(child.fields[4].ty, opt_node);
        assert!(child.fields[4].is_weak);
        assert!(child.fields[4].is_private);

        // Field 5 (`weak inferred_parent = Node(9)`) infers `Node?`
        assert_eq!(child.fields[5].name, "inferred_parent");
        assert_eq!(child.fields[5].ty, opt_node);
        assert!(child.fields[5].is_weak);

        let read_parent_fn = hir
            .functions
            .iter()
            .find(|f| f.name == "read_parent")
            .expect("missing read_parent");
        assert_eq!(read_parent_fn.return_ty, opt_node);

        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let { name, ty, .. } if name == "p_out" && *ty == opt_node
        )));
    }

    #[test]
    fn weak_locals_type_inference_narrowing_and_reassignment_work() {
        let hir = source_to_hir(
            r#"
            class Node {
                val: int = 0
                weak parent: Node?
            }

            // Declared ABOVE helper to verify Pass 1 unannotated weak return inference
            fn caller(n: Node) {
                return snapshot_weak(n)
            }

            fn snapshot_weak(n: Node) {
                let weak p = n
                return p
            }

            fn inspect_and_clear(n: Node) -> int {
                let weak p = n
                const weak cp: Node? = n
                weak bp: Node? = none
                bp = n
                let after_assign = bp
                let res = 0
                let strong_p = p
                if strong_p != none {
                    res += strong_p.val
                    p = none
                }
                let strong_cp = cp
                if strong_cp != none {
                    res += strong_cp.val
                }
                if after_assign != none {
                    res += after_assign.val
                }
                return res
            }

            let root = Node(11)
            let weak top_let_weak = root
            weak top_bare_weak: Node? = root
            top_let_weak = none
            print(inspect_and_clear(root))
            "#,
        );

        let opt_node = TyKind::nullable(TyKind::Class("Node".to_string()));

        for fn_name in ["snapshot_weak", "caller"] {
            let func = hir
                .functions
                .iter()
                .find(|f| f.name == fn_name)
                .unwrap_or_else(|| panic!("missing function '{}'", fn_name));
            assert_eq!(func.return_ty, opt_node);
        }

        let inspect_fn = hir
            .functions
            .iter()
            .find(|f| f.name == "inspect_and_clear")
            .expect("missing inspect_and_clear");
        for weak_var in ["p", "cp", "bp"] {
            assert!(
                inspect_fn.body.iter().any(|s| matches!(
                    s,
                    HirStmt::LetWeak { name, ty, .. } if name == weak_var && *ty == opt_node
                )),
                "expected LetWeak('{weak_var}', Node?) in {:?}",
                inspect_fn.body
            );
        }
        // `bp = n` must NOT narrow `bp` to non-null `Node` without an explicit `!= none` guard:
        // `let after_assign = bp` must still infer `Node?`.
        assert!(
            inspect_fn.body.iter().any(|s| matches!(
                s,
                HirStmt::Let { name, ty, .. } if name == "after_assign" && *ty == opt_node
            )),
            "expected reading weak local `bp` after `bp = n` to retain nullable type Node?"
        );

        for top_weak in ["top_let_weak", "top_bare_weak"] {
            assert!(
                hir.main_body.iter().any(|s| matches!(
                    s,
                    HirStmt::LetWeak { name, ty, .. } if name == top_weak && *ty == opt_node
                )),
                "expected top-level LetWeak('{top_weak}', Node?) in main_body"
            );
        }

        // Direct `if p != none` on a `weak` binding must NOT narrow `p` to non-null `Node`
        // (and after `p = none` inside `if strong_p != none`, `p` remains `Node?`).
        let unnarrowed_err = expect_hir_err(
            r#"
            class Node { val: int = 1 }
            fn bad(n: Node) -> int {
                let weak p = n
                if p != none {
                    p = none
                    return p.val
                }
                return 0
            }
            "#,
        );
        assert!(unnarrowed_err
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot access member 'val' on nullable type 'Node?'")));
    }

    #[test]
    fn weak_bindings_and_weak_captures_forbid_direct_null_narrowing_until_upgraded() {
        // 1. Direct `if w != none { return w.val }` on `let weak w: Node?` is rejected (`w` is NOT narrowed)
        //    and includes an explicit upgrade hint.
        let field_err = expect_hir_err(
            r#"
            class Node {
                val: int = 7
                fn get_val() -> int { return self.val }
            }
            fn bad_field(owner: Node) -> int {
                let weak w: Node? = owner
                if w != none {
                    return w.val
                }
                return 0
            }
            "#,
        );
        assert_eq!(
            field_err.diagnostics.len(),
            1,
            "expected single nullable weak diagnostic, got {:?}",
            field_err.diagnostics
        );
        assert!(
            field_err.diagnostics[0]
                .message
                .contains("cannot access member 'val' on nullable type 'Node?'")
                && field_err.diagnostics[0]
                    .message
                    .contains("upgrade it into a strong local binding first (e.g. 'let p = w') before checking '!= none'"),
            "unexpected diagnostic: {:?}",
            field_err.diagnostics[0].message
        );

        // Method call `w.get_val()` inside `if w != none` is likewise rejected with the upgrade hint.
        let method_err = expect_hir_err(
            r#"
            class Node {
                val: int = 7
                fn get_val() -> int { return self.val }
            }
            fn bad_method(owner: Node) -> int {
                let weak w: Node? = owner
                if w != none {
                    return w.get_val()
                }
                return 0
            }
            "#,
        );
        assert_eq!(method_err.diagnostics.len(), 1);
        assert!(
            method_err.diagnostics[0]
                .message
                .contains("cannot access member 'get_val' on nullable type 'Node?'")
                && method_err.diagnostics[0]
                    .message
                    .contains("upgrade it into a strong local binding first (e.g. 'let p = w') before checking '!= none'"),
            "unexpected diagnostic: {:?}",
            method_err.diagnostics[0].message
        );

        // 2. Diverging early-return guard `if w == none { return 0 }; return read_non_null(w)`
        //    is rejected (`w` remains `Node?` after the guard).
        let guard_err = expect_hir_err(
            r#"
            class Node { val: int = 7 }
            fn read_non_null(n: Node) -> int {
                return n.val
            }
            fn bad_guard(owner: Node) -> int {
                let weak w: Node? = owner
                if w == none {
                    return 0
                }
                return read_non_null(w)
            }
            "#,
        );
        assert_eq!(
            guard_err.diagnostics.len(),
            1,
            "expected single type mismatch diagnostic, got {:?}",
            guard_err.diagnostics
        );
        assert_eq!(
            guard_err.diagnostics[0].message,
            "argument 1 to 'read_non_null' has incompatible type: expected 'Node', found 'Node?'"
        );

        // 3. Inside a closure (direct and nested) capturing `weak w`, `if w != none { return w.val }`
        //    and `if w == none { return 0 }; return read_non_null(w)` are rejected (`w` remains `Node?`).
        let closure_field_err = expect_hir_err(
            r#"
            class Node { val: int = 7 }
            fn bad_closure(owner: Node) -> int {
                let weak w: Node? = owner
                let cb = fn () -> int {
                    if w != none {
                        return w.val
                    }
                    return 0
                }
                return cb()
            }
            "#,
        );
        assert_eq!(closure_field_err.diagnostics.len(), 1);
        assert!(
            closure_field_err.diagnostics[0]
                .message
                .contains("cannot access member 'val' on nullable type 'Node?'")
                && closure_field_err.diagnostics[0]
                    .message
                    .contains("upgrade it into a strong local binding first (e.g. 'let p = w') before checking '!= none'"),
            "unexpected closure diagnostic: {:?}",
            closure_field_err.diagnostics[0].message
        );

        let nested_closure_guard_err = expect_hir_err(
            r#"
            class Node { val: int = 7 }
            fn read_non_null(n: Node) -> int { return n.val }
            fn bad_nested_closure(owner: Node) -> int {
                let weak w: Node? = owner
                let outer = fn () -> int {
                    let inner = fn () -> int {
                        if w == none {
                            return 0
                        }
                        return read_non_null(w)
                    }
                    return inner()
                }
                return outer()
            }
            "#,
        );
        assert_eq!(nested_closure_guard_err.diagnostics.len(), 1);
        assert_eq!(
            nested_closure_guard_err.diagnostics[0].message,
            "argument 1 to 'read_non_null' has incompatible type: expected 'Node', found 'Node?'"
        );

        // 4. Upgrading into a strong local binding first (`let p = w; if p != none { return p.val }`)
        //    succeeds and narrows strong local `p` to `Node` (both in functions and inside weak-capturing closures),
        //    while Pass 1 unannotated return inference on `if w != none { return w }` keeps `Node?`.
        let hir = source_to_hir(
            r#"
            class Node { val: int = 42 }
            fn read_non_null(n: Node) -> int { return n.val }

            fn forward_caller(owner: Node) {
                return pass1_weak_branch(owner)
            }

            fn pass1_weak_branch(owner: Node) {
                let weak w: Node? = owner
                if w != none {
                    return w
                }
                return owner
            }

            fn sound_upgrade(owner: Node) -> int {
                let weak w: Node? = owner
                let p = w
                if p != none {
                    let cb = fn () -> int {
                        let q = w
                        if q != none {
                            return q.val + read_non_null(q)
                        }
                        return 0
                    }
                    return p.val + read_non_null(p) + cb()
                }
                return 0
            }
            "#,
        );
        let node_ty = TyKind::Class("Node".to_string());
        let opt_node = TyKind::nullable(node_ty.clone());

        for fn_name in ["pass1_weak_branch", "forward_caller"] {
            let f = hir
                .functions
                .iter()
                .find(|f| f.name == fn_name)
                .unwrap_or_else(|| panic!("missing function '{}'", fn_name));
            assert_eq!(
                f.return_ty, opt_node,
                "expected '{}' to infer nullable Node?, got {:?}",
                fn_name, f.return_ty
            );
        }

        let sound_fn = hir
            .functions
            .iter()
            .find(|f| f.name == "sound_upgrade")
            .expect("missing sound_upgrade");
        assert!(sound_fn.body.iter().any(|s| matches!(
            s,
            HirStmt::Let { name, ty, .. } if name == "p" && *ty == opt_node
        )));
    }

    #[test]
    fn closures_track_weak_captures_transitively_and_preserve_nullable_capture_reads() {
        let hir = source_to_hir(
            r#"
            class Node {
                val: int = 5
            }

            fn build_closures(n: Node) -> int {
                let strong_offset = 10
                let weak p = n

                // Even when created inside `if p != none`, captured `weak` variable `p`
                // must be typed `Node?` inside the closure (since `n` may expire later).
                if p != none {
                    let arrow_snap = () => p
                    let snap: Node? = arrow_snap()
                    if snap == none {
                        return 0
                    }
                }

                let outer_cb = fn () -> int {
                    let nested_cb = fn () -> Node? {
                        let deep_arrow = () => p
                        return deep_arrow()
                    }
                    let got = nested_cb()
                    if got != none {
                        return got.val + strong_offset
                    }
                    return strong_offset
                }

                // Shadowing a weak outer binding with a strong local in an intermediate closure
                // must NOT mark the shadowed local as a weak capture in the inner closure.
                let shadow_outer = fn () -> int {
                    let p = 99
                    let shadow_inner = () => p + 1
                    return shadow_inner()
                }

                return outer_cb() + shadow_outer()
            }
            "#,
        );

        let opt_node = TyKind::nullable(TyKind::Class("Node".to_string()));
        let closures: Vec<&HirFunction> = hir
            .functions
            .iter()
            .filter(|f| f.is_closure_body)
            .collect();
        assert_eq!(closures.len(), 6, "expected 6 synthesized closures");

        // 1. `arrow_snap = () => p` inside `if p != none`
        let arrow_snap = closures[0];
        assert_eq!(arrow_snap.return_ty, opt_node);
        assert_eq!(arrow_snap.captures, vec![("p".to_string(), opt_node.clone())]);
        assert!(arrow_snap.weak_captures.contains("p"));
        assert_eq!(arrow_snap.weak_captures.len(), 1);
        assert!(matches!(
            arrow_snap.body.as_slice(),
            [HirStmt::Return(Some(HirExpr::CaptureGet { idx: 0, ty }))] if *ty == opt_node
        ));

        // 2. `deep_arrow = () => p`, `nested_cb`, and `outer_cb` all track `"p"` in `weak_captures`
        // (while `"strong_offset"` in `outer_cb` is NOT in `weak_captures`).
        let deep_arrow = closures
            .iter()
            .copied()
            .find(|c| {
                c.return_ty == opt_node
                    && c.name != arrow_snap.name
                    && matches!(c.body.as_slice(), [HirStmt::Return(Some(HirExpr::CaptureGet { .. }))])
            })
            .expect("missing deep_arrow closure");
        assert!(deep_arrow.weak_captures.contains("p"));
        assert_eq!(deep_arrow.captures, vec![("p".to_string(), opt_node.clone())]);

        let nested_cb = closures
            .iter()
            .copied()
            .find(|c| {
                c.return_ty == opt_node
                    && c.name != arrow_snap.name
                    && c.name != deep_arrow.name
            })
            .expect("missing nested_cb closure");
        assert!(nested_cb.weak_captures.contains("p"));
        assert_eq!(nested_cb.captures, vec![("p".to_string(), opt_node.clone())]);

        let outer_cb = closures
            .iter()
            .copied()
            .find(|c| c.captures.iter().any(|(n, _)| n == "strong_offset"))
            .expect("missing outer_cb closure");
        assert!(outer_cb.weak_captures.contains("p"));
        assert!(!outer_cb.weak_captures.contains("strong_offset"));
        assert_eq!(outer_cb.weak_captures.len(), 1);

        // 3. `shadow_inner = () => p + 1` captures strong local `p: int`, so `weak_captures` is empty.
        let shadow_inner = closures
            .iter()
            .copied()
            .find(|c| c.captures == vec![("p".to_string(), TyKind::Int64)])
            .expect("missing shadow_inner closure");
        assert!(shadow_inner.weak_captures.is_empty());
    }

    #[test]
    fn cross_module_imported_class_preserves_hir_field_is_weak_and_defaults() {
        let pkg_src = r#"
            export GraphNode
            class GraphNode {
                id: int = 0
                weak prev: GraphNode?
            }
        "#;
        let mut package_env = ResolvedPackageEnvironment::new();
        package_env.insert_module(
            "graph_pkg",
            ResolvedPackageModule::new(pkg_src, "<pkg>/graph_pkg.tq", "pkg:graph_pkg"),
        );

        let main_src = r#"
            from graph_pkg import GraphNode

            let n1 = GraphNode(1)
            let n2 = GraphNode(2, n1)
            let back = n2.prev
        "#;
        let (program, parse_diag) = crate::parser::parse(main_src);
        assert!(
            !parse_diag.has_errors(),
            "parse errors: {}",
            parse_diag.format(main_src, "<test>")
        );
        let hir = HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(None).with_package_env(package_env),
        )
        .lower(&program)
        .unwrap_or_else(|d| panic!("HIR errors: {}", d.format(main_src, "<test>")));

        let opt_gnode = TyKind::nullable(TyKind::Class("GraphNode".to_string()));
        let gnode = hir
            .classes
            .iter()
            .find(|c| c.name == "GraphNode")
            .expect("expected imported GraphNode in HirModule.classes");
        assert_eq!(gnode.fields.len(), 2);
        assert!(!gnode.fields[0].is_weak);
        assert_eq!(gnode.fields[1].name, "prev");
        assert_eq!(gnode.fields[1].ty, opt_gnode);
        assert!(gnode.fields[1].is_weak);
        assert!(matches!(gnode.fields[1].default, Some(HirExpr::NoneLit)));

        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let { name, ty, .. } if name == "back" && *ty == opt_gnode
        )));
    }

    #[test]
    fn gc_collect_intrinsic_lowers_without_import_and_rejects_bad_arity() {
        let hir = source_to_hir(
            r#"
            fn sweep_cycles() {
                return gc_collect()
            }

            let cb = () => gc_collect()
            let reclaimed = gc_collect()
            let via_fn = sweep_cycles()
            let via_cb = cb()
            "#,
        );

        let sweep_fn = hir
            .functions
            .iter()
            .find(|f| f.name == "sweep_cycles")
            .expect("missing sweep_cycles");
        assert_eq!(sweep_fn.return_ty, TyKind::Int64);
        assert!(matches!(
            sweep_fn.body.as_slice(),
            [HirStmt::Return(Some(HirExpr::RuntimeIntrinsic {
                func,
                args,
                arg_types,
                ret_ty: TyKind::Int64,
            }))] if func == "talqor_gc_collect" && args.is_empty() && arg_types.is_empty()
        ));

        let cb_fn = hir
            .functions
            .iter()
            .find(|f| f.is_closure_body)
            .expect("missing closure calling gc_collect");
        assert!(cb_fn.captures.is_empty());
        assert_eq!(cb_fn.return_ty, TyKind::Int64);

        assert!(hir.main_body.iter().any(|s| matches!(
            s,
            HirStmt::Let {
                name,
                ty: TyKind::Int64,
                init: HirExpr::RuntimeIntrinsic {
                    func,
                    args,
                    arg_types,
                    ret_ty: TyKind::Int64,
                }
            } if name == "reclaimed"
                && func == "talqor_gc_collect"
                && args.is_empty()
                && arg_types.is_empty()
        )));

        let bad_arity_src = "let n = gc_collect(1)\n";
        let err = expect_hir_err(bad_arity_src);
        assert_eq!(
            err.diagnostics.len(),
            1,
            "expected single arity diagnostic, got {:?}",
            err.diagnostics
        );
        let d = &err.diagnostics[0];
        assert_eq!(
            d.message,
            "intrinsic 'gc_collect' expects 0 argument(s), got 1"
        );
        assert_eq!(
            &bad_arity_src[d.span.start as usize..d.span.end as usize],
            "gc_collect(1)"
        );
    }

    #[test]
    fn weak_invalid_targets_module_const_weak_and_const_weak_reassignment_fail_with_exact_spans() {
        for (bad_src, expected_msg, expected_span) in [
            (
                "class Node { val: int = 1 }\nlet curr = Node()\nlet weak p: Node = curr\n",
                "weak reference 'p' must have a nullable class type 'Node?'",
                "Node",
            ),
            (
                "class Node { val: int = 1 }\nclass C {\n    weak parent: Node = Node()\n}\n",
                "weak field 'parent' must have a nullable class type 'Node?'",
                "Node",
            ),
            (
                "struct Vec2 { x: float = 0.0, y: float = 0.0 }\nlet weak v: Vec2? = none\n",
                "cannot declare weak reference to value struct 'Vec2'; only reference 'class' types support 'weak'",
                "Vec2?",
            ),
            (
                "struct Vec2 { x: float = 0.0, y: float = 0.0 }\nlet weak v = Vec2(1.0, 2.0)\n",
                "cannot declare weak reference to value struct 'Vec2'; only reference 'class' types support 'weak'",
                "let weak v = Vec2(1.0, 2.0)",
            ),
            (
                "struct Vec2 { x: float = 0.0, y: float = 0.0 }\nclass Holder {\n    weak f: Vec2? = none\n}\n",
                "cannot declare weak reference to value struct 'Vec2'; only reference 'class' types support 'weak'",
                "Vec2?",
            ),
            (
                "class Node { val: int = 1 }\nstruct S {\n    weak p: Node? = none\n}\n",
                "value struct 'S' cannot declare weak field 'p'; use 'class' for reference graphs with weak edges",
                "weak p: Node? = none",
            ),
            (
                "let weak x: int? = none\n",
                "weak reference requires a nullable class type, found 'int?'",
                "int?",
            ),
            (
                "let weak xs: list[int]? = none\n",
                "weak reference requires a nullable class type, found 'list[int]?'",
                "list[int]?",
            ),
            (
                "let weak s: str? = none\n",
                "weak reference requires a nullable class type, found 'str?'",
                "str?",
            ),
            (
                "let weak a: Extended.Any = none\n",
                "weak reference requires a nullable class type, found 'any'",
                "Extended.Any",
            ),
            (
                "class Node { val: int = 1 }\nconst weak P: Node? = none\n",
                "module-level 'const' cannot be declared 'weak'; use 'let weak' or a class field",
                "const weak P: Node? = none",
            ),
            (
                "class Node { val: int = 1 }\nfn bad(n: Node) {\n    const weak p: Node? = n\n    p = none\n}\n",
                "cannot assign to const variable 'p'",
                "p = none",
            ),
            (
                "class Node { val: int = 1 }\nclass Child {\n    const weak parent: Node? = none\n}\nlet c = Child()\nc.parent = none\n",
                "cannot assign to const field 'parent' of 'Child'",
                "c.parent = none",
            ),
            (
                "class Node { val: int = 1 }\nclass Child {\n    private weak secret: Node? = none\n}\nlet c = Child()\nlet s = c.secret\n",
                "cannot access private field 'secret' of class 'Child'",
                "secret",
            ),
        ] {
            let err = expect_hir_err(bad_src);
            assert_eq!(
                err.diagnostics.len(),
                1,
                "expected single root-cause diagnostic for {:?}, got {:?}",
                bad_src,
                err.diagnostics
            );
            let d = &err.diagnostics[0];
            assert_eq!(d.message, expected_msg);
            let actual_span = &bad_src[d.span.start as usize..d.span.end as usize];
            assert!(
                actual_span == expected_span
                    || actual_span.trim_end_matches('?') == expected_span.trim_end_matches('?'),
                "expected span {:?}, got {:?} in {:?}",
                expected_span,
                actual_span,
                bad_src
            );
        }

        let erased_cls_src = "let weak o: Extended.Class? = none\n";
        let erased_err = expect_hir_err(erased_cls_src);
        assert_eq!(erased_err.diagnostics.len(), 1);
        assert!(
            erased_err.diagnostics[0]
                .message
                .starts_with("weak reference requires a nullable class type, found '"),
            "unexpected diagnostic for Extended.Class?: {:?}",
            erased_err.diagnostics
        );
    }

    #[test]
    fn mutable_capture_invalidates_narrowing_across_calls() {
        // 1. Outer nullable local mutably captured by closure: invalidated after call inside `if x != none`
        let bad_after_call = r#"
            class BoxItem { val: int = 1 }
            fn f() -> int {
                let x: BoxItem? = BoxItem(1)
                let mutate = fn () {
                    x = none
                }
                if x != none {
                    mutate()
                    return x.val
                }
                return 0
            }
        "#;
        let err = expect_hir_err(bad_after_call);
        assert!(
            err.diagnostics
                .iter()
                .any(|d| d.message.contains("cannot access member 'val' on nullable type")),
            "expected nullable access error after mutating closure call, got {:?}",
            err.diagnostics
        );

        // 2. Arbitrary user function call inside narrowed scope also invalidates mutably-captured `x`
        let bad_after_helper = r#"
            class BoxItem { val: int = 1 }
            fn helper() {}
            fn f() -> int {
                let x: BoxItem? = BoxItem(1)
                let mutate = fn () {
                    x = none
                }
                if x != none {
                    helper()
                    return x.val
                }
                return 0
            }
        "#;
        let err = expect_hir_err(bad_after_helper);
        assert!(
            err.diagnostics
                .iter()
                .any(|d| d.message.contains("cannot access member 'val' on nullable type")),
            "expected nullable access error after helper call, got {:?}",
            err.diagnostics
        );

        // 3. Fresh re-check `if x != none` after the call cleanly re-narrows `x`
        let renarrow_ok = r#"
            class BoxItem { val: int = 1 }
            fn f() -> int {
                let x: BoxItem? = BoxItem(1)
                let mutate = fn () {
                    x = none
                }
                if x != none {
                    mutate()
                    if x != none {
                        return x.val
                    }
                }
                return 0
            }
        "#;
        let _ = source_to_hir(renarrow_ok);

        // 4. Re-entrant closure mutating its own capture across a call inside `if x != none`
        let bad_reentrant = r#"
            class BoxItem { val: int = 1 }
            fn helper() {}
            fn f() -> int {
                let x: BoxItem? = BoxItem(1)
                let c = fn () -> int {
                    if x != none {
                        helper()
                        let v = x.val
                        x = none
                        return v
                    }
                    return 0
                }
                return c()
            }
        "#;
        let err = expect_hir_err(bad_reentrant);
        assert!(
            err.diagnostics
                .iter()
                .any(|d| d.message.contains("cannot access member 'val' on nullable type")),
            "expected nullable access error on re-entrant mutable capture across call, got {:?}",
            err.diagnostics
        );

        // 5. Closure defined INSIDE `if x != none` assigning `x = none`:
        //    - must capture `x` with un-narrowed type `BoxItem?` (so `x = none` type-checks)
        //    - must reject unguarded `x.val` after calling `mutate()`
        let inside_if_bad = r#"
            class BoxItem { val: int = 1 }
            fn f() -> int {
                let x: BoxItem? = BoxItem(1)
                if x != none {
                    let mutate = fn () {
                        x = none
                    }
                    mutate()
                    return x.val
                }
                return 0
            }
        "#;
        let err = expect_hir_err(inside_if_bad);
        assert_eq!(
            err.diagnostics.len(),
            1,
            "expected only the post-call nullable error (not capture type mismatch), got {:?}",
            err.diagnostics
        );
        assert!(
            err.diagnostics[0]
                .message
                .contains("cannot access member 'val' on nullable type"),
            "unexpected diagnostic: {:?}",
            err.diagnostics[0]
        );

        // 6. Short-circuit `if x != none and mutate()` must reject unguarded `x.val`
        let bad_short_circuit = r#"
            class BoxItem { val: int = 1 }
            fn f() -> int {
                let x: BoxItem? = BoxItem(1)
                let mutate = fn () -> bool {
                    x = none
                    return true
                }
                if x != none and mutate() {
                    return x.val
                }
                return 0
            }
        "#;
        let err = expect_hir_err(bad_short_circuit);
        assert!(
            err.diagnostics
                .iter()
                .any(|d| d.message.contains("cannot access member 'val' on nullable type")),
            "expected nullable access error in short-circuit if condition, got {:?}",
            err.diagnostics
        );

        // 7. Condition call after prior narrowing invalidates `then_body` too
        let bad_cond_call = r#"
            class BoxItem { val: int = 1 }
            fn f() -> int {
                let x: BoxItem? = BoxItem(1)
                let mutate = fn () -> bool {
                    x = none
                    return true
                }
                if x != none {
                    if mutate() {
                        return x.val
                    }
                }
                return 0
            }
        "#;
        let err = expect_hir_err(bad_cond_call);
        assert!(
            err.diagnostics
                .iter()
                .any(|d| d.message.contains("cannot access member 'val' on nullable type")),
            "expected nullable access error when condition invokes mutating closure, got {:?}",
            err.diagnostics
        );

        // 8. `if mutate() and x != none { return x.val }` stays valid (null check is after call)
        let ok_call_before_guard = r#"
            class BoxItem { val: int = 1 }
            fn f() -> int {
                let x: BoxItem? = BoxItem(1)
                let mutate = fn () -> bool {
                    x = none
                    return true
                }
                if mutate() and x != none {
                    return x.val
                }
                return 0
            }
        "#;
        let _ = source_to_hir(ok_call_before_guard);

        // 9. Loop body with call invalidates mutably-captured outer nullable local before the call
        let bad_while = r#"
            class BoxItem { val: int = 1 }
            fn f(flag: bool) -> int {
                let x: BoxItem? = BoxItem(1)
                let mutate = fn () {
                    x = none
                }
                if x != none {
                    while flag {
                        let v = x.val
                        mutate()
                        return v
                    }
                }
                return 0
            }
        "#;
        let err = expect_hir_err(bad_while);
        assert!(
            err.diagnostics
                .iter()
                .any(|d| d.message.contains("cannot access member 'val' on nullable type")),
            "expected nullable access error in while loop with call, got {:?}",
            err.diagnostics
        );

        // 10. Non-captured nullable locals AND read-only captured locals stay narrowed across calls
        //     (including same-named uncaptured local in another function!)
        let legitimate_narrowing = r#"
            class BoxItem { val: int = 1 }
            fn pure_pred(b: BoxItem) -> bool {
                return b.val > 0
            }
            fn helper() {}
            fn has_mut_capture() -> int {
                let x: BoxItem? = BoxItem(1)
                let mutate = fn () {
                    x = none
                }
                if x != none {
                    mutate()
                }
                return 0
            }
            fn uncaptured_and_readonly() -> int {
                let x: BoxItem? = BoxItem(2)
                let y: BoxItem? = BoxItem(3)
                let read_only = () => y
                if x != none and pure_pred(x) {
                    helper()
                    let r = read_only()
                    if y != none and r != none {
                        helper()
                        return x.val + y.val
                    }
                }
                return 0
            }
        "#;
        let _ = source_to_hir(legitimate_narrowing);
    }

    #[test]
    fn mutable_capture_narrowing_adversarial_regressions() {
        // Defect 1a: `BinaryOp::And` / `Or` must NOT restore vars invalidated while lowering `right`
        let bad_and_restore = r#"
            class BoxItem { val: int = 1 }
            fn f(flag: bool) -> int {
                let x: BoxItem? = BoxItem(1)
                let mutate = fn () -> bool {
                    x = none
                    return true
                }
                if x != none {
                    let ok = flag and mutate()
                    if ok {
                        return x.val
                    }
                    return x.val
                }
                return 0
            }
        "#;
        let err = expect_hir_err(bad_and_restore);
        assert!(
            err.diagnostics
                .iter()
                .any(|d| d.message.contains("cannot access member 'val' on nullable type")),
            "expected nullable error after `flag and mutate()`, got {:?}",
            err.diagnostics
        );

        let bad_or_restore = r#"
            class BoxItem { val: int = 1 }
            fn f(flag: bool) -> int {
                let x: BoxItem? = BoxItem(1)
                let mutate = fn () -> bool {
                    x = none
                    return false
                }
                if x != none {
                    let ok = flag or mutate()
                    if ok {
                        return x.val
                    }
                    return x.val
                }
                return 0
            }
        "#;
        let err = expect_hir_err(bad_or_restore);
        assert!(
            err.diagnostics
                .iter()
                .any(|d| d.message.contains("cannot access member 'val' on nullable type")),
            "expected nullable error after `flag or mutate()`, got {:?}",
            err.diagnostics
        );

        // Defect 1b: nested `(flag and mutate()) and (x.val > 0)` must reject `x.val`
        let bad_nested_and = r#"
            class BoxItem { val: int = 1 }
            fn f(flag: bool) -> int {
                let x: BoxItem? = BoxItem(1)
                let mutate = fn () -> bool {
                    x = none
                    return true
                }
                if x != none {
                    if (flag and mutate()) and (x.val > 0) {
                        return 1
                    }
                }
                return 0
            }
        "#;
        let err = expect_hir_err(bad_nested_and);
        assert!(
            err.diagnostics
                .iter()
                .any(|d| d.message.contains("cannot access member 'val' on nullable type")),
            "expected nullable error in nested `(flag and mutate()) and (x.val > 0)`, got {:?}",
            err.diagnostics
        );

        // Defect 2: `run_task(t)` must invalidate mutably-captured outer nullable local
        let bad_run_task = r#"
            class BoxItem { val: int = 1 }
            async fn work() -> int { return 1 }
            fn f() -> int {
                let x: BoxItem? = BoxItem(1)
                let mutate = fn () {
                    x = none
                }
                if x != none {
                    let t = work()
                    let r = run_task(t)
                    return x.val + r
                }
                return 0
            }
        "#;
        let err = expect_hir_err(bad_run_task);
        assert!(
            err.diagnostics
                .iter()
                .any(|d| d.message.contains("cannot access member 'val' on nullable type")),
            "expected nullable error after run_task, got {:?}",
            err.diagnostics
        );

        // Defect 3a: arrow closure wrapping a nested mutator inside `if x != none`
        //   must capture `x` un-narrowed (`BoxItem?`) and reject post-call `x.val`
        let arrow_nested_mutator = r#"
            class BoxItem { val: int = 1 }
            fn f() -> int {
                let x: BoxItem? = BoxItem(1)
                if x != none {
                    let mk = () => fn () {
                        x = none
                    }
                    let m = mk()
                    return x.val
                }
                return 0
            }
        "#;
        let err = expect_hir_err(arrow_nested_mutator);
        assert_eq!(
            err.diagnostics.len(),
            1,
            "expected only the post-call nullable error (not capture type mismatch), got {:?}",
            err.diagnostics
        );
        assert!(
            err.diagnostics[0]
                .message
                .contains("cannot access member 'val' on nullable type"),
            "unexpected diagnostic: {:?}",
            err.diagnostics[0]
        );

        // Defect 3b: sibling reader closure reading outer mutably-captured `x` across call
        let sibling_reader_bad = r#"
            class BoxItem { val: int = 1 }
            fn f() -> int {
                let x: BoxItem? = BoxItem(1)
                let mutate = fn () {
                    x = none
                }
                let reader = fn () -> int {
                    if x != none {
                        mutate()
                        return x.val
                    }
                    return 0
                }
                return reader()
            }
        "#;
        let err = expect_hir_err(sibling_reader_bad);
        assert!(
            err.diagnostics
                .iter()
                .any(|d| d.message.contains("cannot access member 'val' on nullable type")),
            "expected nullable error inside sibling reader closure, got {:?}",
            err.diagnostics
        );

        // Defect 4: `try ... except { return ... } finally { return x.val }` and `try ... finally`
        let bad_try_finally_diverge = r#"
            class BoxItem { val: int = 1 }
            fn f() -> int {
                let x: BoxItem? = BoxItem(1)
                let mutate = fn () {
                    x = none
                }
                if x != none {
                    try {
                        mutate()
                        x = BoxItem(2)
                    } except (str e) {
                        return 0
                    } finally {
                        return x.val
                    }
                }
                return 0
            }
        "#;
        let err = expect_hir_err(bad_try_finally_diverge);
        assert!(
            err.diagnostics
                .iter()
                .any(|d| d.message.contains("cannot access member 'val' on nullable type")),
            "expected nullable error in finally after diverging except, got {:?}",
            err.diagnostics
        );

        let bad_try_finally_no_except = r#"
            class BoxItem { val: int = 1 }
            fn f() -> int {
                let x: BoxItem? = BoxItem(1)
                let mutate = fn () {
                    x = none
                }
                if x != none {
                    try {
                        mutate()
                        x = BoxItem(2)
                    } finally {
                        return x.val
                    }
                }
                return 0
            }
        "#;
        let err = expect_hir_err(bad_try_finally_no_except);
        assert!(
            err.diagnostics
                .iter()
                .any(|d| d.message.contains("cannot access member 'val' on nullable type")),
            "expected nullable error in finally with no except, got {:?}",
            err.diagnostics
        );

        // Positive try/finally: untouched narrowed local stays narrowed inside `finally`
        let ok_try_finally = r#"
            class BoxItem { val: int = 1 }
            fn f() -> int {
                let x: BoxItem? = BoxItem(1)
                if x != none {
                    try {
                        let a = x.val
                    } finally {
                        return x.val
                    }
                }
                return 0
            }
        "#;
        let _ = source_to_hir(ok_try_finally);

        // Defect 5a: arrow param shadowing must NOT mark outer `x` as mutably captured
        let ok_arrow_param_shadow = r#"
            class BoxItem { val: int = 1 }
            fn helper() {}
            fn f() -> int {
                let x: BoxItem? = BoxItem(1)
                let mk = (x: BoxItem?) => fn () {
                    x = none
                }
                if x != none {
                    let m = mk(x)
                    helper()
                    return x.val
                }
                return 0
            }
        "#;
        let _ = source_to_hir(ok_arrow_param_shadow);

        // Defect 5b: inner-block `let x` mutated by closure must NOT invalidate outer uncaptured `x`
        let ok_inner_block_shadow = r#"
            class BoxItem { val: int = 1 }
            fn helper() {}
            fn f(flag: bool) -> int {
                let x: BoxItem? = BoxItem(1)
                if flag {
                    let x: BoxItem? = BoxItem(2)
                    let m = fn () {
                        x = none
                    }
                    m()
                }
                if x != none {
                    helper()
                    return x.val
                }
                return 0
            }
        "#;
        let _ = source_to_hir(ok_inner_block_shadow);

        // Defect 5c: outer `x` mutably captured must NOT over-invalidate shadowed inner uncaptured `x`
        let ok_outer_cap_inner_shadow = r#"
            class BoxItem { val: int = 1 }
            fn helper() {}
            fn f(flag: bool) -> int {
                let x: BoxItem? = BoxItem(1)
                let m = fn () {
                    x = none
                }
                m()
                if flag {
                    let x: BoxItem? = BoxItem(2)
                    if x != none {
                        helper()
                        return x.val
                    }
                }
                return 0
            }
        "#;
        let _ = source_to_hir(ok_outer_cap_inner_shadow);
    }

    #[test]
    fn milestone_4a_payload_enum_and_match_positive_and_negative() {
        // Positive: payload enum, forward ref class, value-struct payload, recursive list[Self],
        // exhaustive match stmt & expr, wildcard binding, Enum? narrowing, unit enum compat, \b/\f escapes.
        let ok_src = r#"
            struct Vec2 { x: float, y: float }
            enum Color { Red, Green, Blue }
            enum Val {
                Null,
                Num(int),
                Pair(int, str),
                Pt(Vec2),
                Arr(list[Val]),
                Obj(Holder),
            }
            class Holder {
                items: list[Val] = []
            }
            fn describe(v: Val?, c: Color) -> int {
                let esc = "\b\f\n\t"
                let c_score = match c {
                    Color.Red => 1,
                    Color.Green => 2,
                    Color.Blue => 3,
                }
                if v == none {
                    return c_score + str_byte_len(esc)
                }
                match v {
                    Val.Null => return 0,
                    Val.Num(n) => return n,
                    Val.Pair(a, _) => return a,
                    Val.Pt(p) => return int(p.x + p.y),
                    Val.Arr(xs) => return len(xs),
                    Val.Obj(h) => return len(h.items),
                }
            }
            let unit_list: list[Color] = [Color.Red, Color.Blue]
            let r = describe(Val.Pair(7, "ok"), unit_list[0])
        "#;
        let hir = source_to_hir(ok_src);
        assert!(
            hir.enum_defs.iter().any(|e| e.name == "Val" && e.has_payload),
            "expected payload enum Val in hir.enum_defs"
        );
        // Unit enum Color remains zero-overhead scalar Int64 in list[Color]
        let unit_let = hir.main_body.iter().find_map(|s| match s {
            HirStmt::Let { name, ty, .. } if name == "unit_list" => Some(ty.clone()),
            _ => None,
        });
        assert_eq!(unit_let, Some(TyKind::list_of(TyKind::Int64)));

        // Cross-module export/import of payload enum + payload class
        let temp_dir = std::env::temp_dir().join(format!(
            "talqor_4a_mod_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&temp_dir);
        std::fs::create_dir_all(&temp_dir).unwrap();
        let mod_path = temp_dir.join("shapes.tq");
        std::fs::write(
            &mod_path,
            "class Boxed { val: int }\nenum Shape { Empty, One(Boxed) }\nexport Boxed, Shape\n",
        )
        .unwrap();
        let importer_src = r#"
            from shapes import Shape, Boxed
            fn get_v(s: Shape) -> int {
                match s {
                    Shape.Empty => return 0,
                    Shape.One(b) => return b.val,
                }
            }
            let x = get_v(Shape.One(Boxed(42)))
        "#;
        let (imp_prog, imp_pdiag) = crate::parser::parse(importer_src);
        assert!(!imp_pdiag.has_errors(), "{}", imp_pdiag.format(importer_src, "<imp>"));
        let imp_hir = HirLowering::new_with_module_resolution_context(
            ModuleResolutionContext::new(Some(temp_dir.as_path())),
        )
        .lower(&imp_prog)
        .unwrap_or_else(|d| panic!("import HIR failed: {}", d.format(importer_src, "<imp>")));
        assert!(imp_hir.enum_defs.iter().any(|e| e.name == "Shape" && e.has_payload));
        let _ = std::fs::remove_dir_all(&temp_dir);

        // Negative 1: `weak` rejected on Enum and Enum?
        for bad_weak in [
            "enum E { A, B(int) }\nclass C { weak e: E? = none }\n",
            "enum E { A, B(int) }\nfn f(e: E) { weak w: E? = e }\n",
        ] {
            let err = expect_hir_err(bad_weak);
            assert!(
                err.diagnostics.iter().any(|d| d.message.contains("weak")),
                "expected weak rejection for `{bad_weak}`, got {:?}",
                err.diagnostics
            );
        }

        // Negative 2: non-exhaustive match rejected with exact span on `match`
        let missing_src = "enum E { A, B(int), C }\nfn f(e: E) -> int {\n    match e {\n        E.A => return 1,\n    }\n}\n";
        let missing_err = expect_hir_err(missing_src);
        let d = missing_err
            .diagnostics
            .iter()
            .find(|d| d.message.contains("non-exhaustive match"))
            .expect("expected non-exhaustive match error");
        assert!(d.message.contains("E.B") && d.message.contains("E.C"));
        let match_pos = missing_src.find("match e").unwrap();
        assert_eq!(d.span.start, match_pos as u32, "diagnostic span must point to match");

        // Negative 3: duplicate variant arm rejected
        let dup_src = "enum E { A, B(int) }\nfn f(e: E) -> int { match e { E.A => return 1, E.A => return 2, _ => return 0, } }\n";
        let dup_err = expect_hir_err(dup_src);
        assert!(dup_err.diagnostics.iter().any(|d| d.message.contains("duplicate")));

        // Negative 4: unreachable arm after wildcard `_` rejected
        let unreach_src = "enum E { A, B(int) }\nfn f(e: E) -> int { match e { _ => return 0, E.A => return 1, } }\n";
        let unreach_err = expect_hir_err(unreach_src);
        assert!(unreach_err.diagnostics.iter().any(|d| d.message.contains("unreachable")));

        // Negative 5: wrong arity in construction and pattern, missing args on payload variant, type mismatch
        for bad_case in [
            "enum E { A, B(int, str) }\nlet x = E.B(1)\n",
            "enum E { A, B(int) }\nlet x = E.B\n",
            "enum E { A, B(int) }\nlet x = E.B(\"bad\")\n",
            "enum E { A, B(int, str) }\nfn f(e: E) -> int { match e { E.A => return 0, E.B(x) => return x, } }\n",
        ] {
            let err = expect_hir_err(bad_case);
            assert!(
                !err.diagnostics.is_empty(),
                "expected error for `{bad_case}`"
            );
        }

        // Negative 6 (#141 Blocker 4): mutably captured `match` arm binding must invalidate
        // `narrowed_non_null` across calls in BOTH match statements and match expressions.
        let bad_match_stmt_cap = r#"
            class BoxItem { val: int = 1 }
            enum OptBox { NoneBox, Some(BoxItem?) }
            fn f(e: OptBox) -> int {
                match e {
                    OptBox.Some(x) => {
                        let clear = fn () { x = none }
                        if x != none {
                            clear()
                            return x.val
                        }
                        return 0
                    },
                    OptBox.NoneBox => return 0,
                }
            }
        "#;
        let cap_err = expect_hir_err(bad_match_stmt_cap);
        assert!(
            cap_err
                .diagnostics
                .iter()
                .any(|d| d.message.contains("cannot access member 'val' on nullable type")),
            "expected nullable access error after mutable closure capture of match binding, got {:?}",
            cap_err.diagnostics
        );

        let bad_match_expr_cap = r#"
            class BoxItem { val: int = 1 }
            enum OptBox { NoneBox, Some(BoxItem?) }
            fn invoke(cb: any) -> int { return 0 }
            fn f(e: OptBox) -> int {
                return match e {
                    OptBox.Some(x) => match x {
                        _ => (fn () -> int {
                            let clear = fn () { x = none }
                            if x != none {
                                clear()
                                return x.val
                            }
                            return 0
                        })(),
                    },
                    OptBox.NoneBox => 0,
                }
            }
        "#;
        let expr_cap_err = expect_hir_err(bad_match_expr_cap);
        assert!(
            expr_cap_err
                .diagnostics
                .iter()
                .any(|d| d.message.contains("cannot access member 'val' on nullable type")),
            "expected nullable access error in match expression arm binding capture, got {:?}",
            expr_cap_err.diagnostics
        );
    }

    #[test]
    fn typed_closure_fields_direct_and_grouped_calls_and_diagnostics() {
        let ok_src = r#"
class BoxVal {
    v: int = 0
}

struct Handler {
    op: fn(int) -> int
    fn invoke(x: int) -> int {
        return self.op(x)
    }
}

class Runner {
    cb: fn(BoxVal?) -> BoxVal?
    sink: fn(int)
    opt_cb: (fn(int) -> int)? = none

    fn _init(cb: fn(BoxVal?) -> BoxVal?, sink: fn(int)) {
        self.cb = cb
        self.sink = sink
    }

    fn execute(arg: BoxVal?) -> BoxVal? {
        self.sink(1)
        let r1 = self.cb(arg)
        let r2 = (self.cb)(r1)
        let f = self.opt_cb
        if f != none {
            let _ = f(2)
        }
        return r2
    }
}

fn dbl(x: int) -> int {
    return x * 2
}

fn test_all() -> int {
    let h = Handler(fn (x: int) -> int { return x + 10 })
    let r = Runner(
        fn (b: BoxVal?) -> BoxVal? { return b },
        fn (n: int) { let _ = n },
    )
    let out = r.execute(BoxVal(5))
    let _ = r.cb(none)
    let _ = (r.cb)(out)
    let _ = r.opt_cb == none
    let zero_fn: fn() -> int = fn () -> int { return 7 }
    let add_fn: fn(int, int) -> int = fn (a: int, b: int) -> int { return a + b }
    let ok_erase: Extended.Function = zero_fn
    let _ = ok_erase
    let ok_opt: (fn(int) -> int)? = ((fn(int) -> int)?)(fn (x: int) -> int { return x + 1 })
    let _ = ok_opt
    let ext_roundtrip = (fn(int) -> int)(fn (x: int) -> int { return x + 2 })
    let _ = ext_roundtrip
    return h.invoke(1) + h.op(2) + (zero_fn)() + (add_fn)(10, 32) + (dbl)(21)
}
"#;
        let _ = source_to_hir(ok_src);

        // Negative cases: signature mismatch, unknown Extended.Function, unguarded nullable call,
        // non-nullable none assignment, and invalid `weak` on function types.
        for (src, expected_substr) in [
            (
                r#"
class Bad { cb: fn(int) -> int }
fn f() { let b = Bad(fn (x: float) -> int { return 0 }) }
"#,
                "incompatible type",
            ),
            (
                r#"
class Bad { cb: fn(int) -> int }
fn f() { let b = Bad(fn (x: int) -> float { return 0.0 }) }
"#,
                "incompatible type",
            ),
            (
                r#"
class Bad { cb: fn(int) -> int }
fn f() { let b = Bad(fn (x: int, y: int) -> int { return x + y }) }
"#,
                "incompatible type",
            ),
            (
                r#"
fn f(ext: Extended.Function) {
    let g: fn(int) -> int = ext
}
"#,
                "type mismatch",
            ),
            (
                r#"
class Bad { opt_cb: (fn(int) -> int)? = none }
fn f(b: Bad) -> int { return b.opt_cb(1) }
"#,
                "nullable field",
            ),
            (
                r#"
class Bad { cb: fn(int) -> int = none }
"#,
                "incompatible",
            ),
            (
                r#"
class Bad { weak cb: (fn(int) -> int)? = none }
"#,
                "weak",
            ),
            (
                r#"
class Node { val: int = 99 }
fn f() {
    let g: fn(int) -> int = fn (x: int) -> int { return x + 1 }
    let _bad: fn(float, str) -> Node = (fn(float, str) -> Node)(g)
}
"#,
                "cannot cast",
            ),
            (
                r#"
fn f() {
    let _bad: fn(float) -> int = (fn(float) -> int)(fn (x: str) -> str { return x })
}
"#,
                "cannot cast",
            ),
            (
                r#"
fn f() {
    let _bad: (fn(float) -> int)? = ((fn(float) -> int)?)(fn (x: str) -> str { return x })
}
"#,
                "cannot cast",
            ),
            (
                r#"
fn f() {
    let g: fn(int) -> int = fn (x: int) -> int { return x + 1 }
    let _bad: (fn(float) -> int)? = ((fn(float) -> int)?)(g)
}
"#,
                "cannot cast",
            ),
        ] {
            let (program, parse_diag) = crate::parser::parse(src);
            assert!(
                !parse_diag.has_errors(),
                "unexpected parse error for:\n{}\n{}",
                src,
                parse_diag.format(src, "<test>")
            );
            let err = HirLowering::new()
                .lower(&program)
                .expect_err(&format!("expected HIR error containing '{}' for:\n{}", expected_substr, src));
            let rendered = err.format(src, "<test>");
            assert!(
                rendered.to_lowercase().contains(&expected_substr.to_lowercase()),
                "expected error containing '{}', got:\n{}",
                expected_substr,
                rendered
            );
        }
    }
}
