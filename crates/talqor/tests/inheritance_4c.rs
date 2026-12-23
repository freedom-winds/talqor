//! Milestone 4C end-to-end tests: Single Inheritance, Static `TalqorTypeMeta`
//! `vtable` Virtual Dispatch, Closed-World CHA/RTA Devirtualization,
//! Cross-Module Transitive Inheritance, Dual-Backend (Cranelift + LLVM 18),
//! and Subtype-Aware SSCC Soundness (ADR 0015).

use std::sync::Mutex;

use talqor::hir::{HirLowering, ModuleResolutionContext};
use talqor::mir::low::low_prepare::{prepare_low_module, LowPrepareOptions};
use talqor::mir::opt::{optimize_module, OptLevel, OptimizeOptions};
use talqor::mir::MirBuilder;
use talqor::runtime::{
    runtime_counters_reset, runtime_counters_set_enabled, runtime_counters_snapshot,
    talqor_gc_collect,
};
use talqor::{CompilationOptions, CycleCollectorMode};

static RUNTIME_LOCK: Mutex<()> = Mutex::new(());

fn run_jit(source: &str, opt_level: OptLevel) {
    let _guard = RUNTIME_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let mut opts = CompilationOptions::run_defaults();
    opts.optimize = OptimizeOptions::new(opt_level);
    talqor::run_source_with_options(source, opts)
        .unwrap_or_else(|err| panic!("Cranelift JIT ({opt_level:?}) failed:\n{err}\nSource:\n{source}"));
}

#[cfg(feature = "llvm")]
fn compile_llvm_obj(source: &str, tag: &str) {
    let dir = std::env::temp_dir().join("talqor_m4c_tests");
    let _ = std::fs::create_dir_all(&dir);
    let obj_path = dir.join(format!("{tag}.o"));
    let opts = CompilationOptions::build_defaults();
    talqor::compile_to_object_llvm_with_options(source, None, opts, &obj_path)
        .unwrap_or_else(|err| panic!("LLVM 18 compilation ({tag}) failed:\n{err}\nSource:\n{source}"));
    let meta = std::fs::metadata(&obj_path).expect("LLVM object file must exist");
    assert!(meta.len() > 0, "LLVM object file {obj_path:?} must be non-empty");
    let _ = std::fs::remove_file(&obj_path);
}

fn assert_lowmir_100_percent(source: &str, opt_level: OptLevel) -> talqor::mir::MirModule {
    let (tokens, mut diag) = talqor::lexer::Lexer::new(source).tokenize();
    assert!(!diag.has_errors(), "lexer errors: {:?}", diag.diagnostics);
    let mut parser = talqor::parser::Parser::new(source, tokens, &mut diag);
    let ast = parser.parse_program();
    assert!(!diag.has_errors(), "parser errors: {:?}", diag.diagnostics);
    let hir = HirLowering::new_with_module_context(None)
        .lower(&ast)
        .expect("HIR lowering must succeed");
    let mut mir = MirBuilder::lower_module(&hir);
    let report = optimize_module(&mut mir, OptimizeOptions::new(opt_level))
        .expect("MIR optimization must succeed");
    let low_mod = prepare_low_module(
        &mir,
        Some(&report.call_abis),
        None,
        LowPrepareOptions::default(),
    )
    .expect("Milestone 4C requires LowMIR coverage = 100% with Semantic MIR fallback == 0");
    assert_eq!(
        low_mod.functions.len(),
        mir.functions.len(),
        "every MIR function must lower to verified LowMIR"
    );
    mir
}

fn compile_expect_err(source: &str, expected_substr: &str) {
    let (tokens, mut diag) = talqor::lexer::Lexer::new(source).tokenize();
    if diag.has_errors() {
        let combined = diag
            .diagnostics
            .iter()
            .map(|d| d.message.as_str())
            .collect::<Vec<_>>()
            .join(" | ");
        assert!(
            combined
                .to_lowercase()
                .contains(&expected_substr.to_lowercase()),
            "expected error containing '{expected_substr}', got lex error: {combined}"
        );
        return;
    }
    let mut parser = talqor::parser::Parser::new(source, tokens, &mut diag);
    let ast = parser.parse_program();
    if diag.has_errors() {
        let combined = diag
            .diagnostics
            .iter()
            .map(|d| d.message.as_str())
            .collect::<Vec<_>>()
            .join(" | ");
        assert!(
            combined
                .to_lowercase()
                .contains(&expected_substr.to_lowercase()),
            "expected error containing '{expected_substr}', got parse error: {combined}"
        );
        return;
    }
    let err = HirLowering::new_with_module_context(None)
        .lower(&ast)
        .expect_err(&format!(
            "expected compile-time error containing '{expected_substr}', but compilation succeeded:\n{source}"
        ));
    let combined = err
        .diagnostics
        .iter()
        .map(|d| d.message.as_str())
        .collect::<Vec<_>>()
        .join(" | ");
    assert!(
        combined
            .to_lowercase()
            .contains(&expected_substr.to_lowercase()),
        "expected diagnostic containing '{expected_substr}', got: {combined}"
    );
    assert!(
        err.diagnostics.iter().all(|d| d.span.end >= d.span.start),
        "diagnostics must carry valid spans: {:?}",
        err.diagnostics
    );
}

#[test]
fn multi_level_inheritance_super_init_dynamic_dispatch_in_init_and_sret_virtual() {
    let source = r#"
struct Pair {
    a: int
    b: int
}

class GrandParent {
    x: int = 10
    init_seen: int = 0

    fn _init(v: int) {
        self.x = v
        // Dynamic dispatch inside constructor must invoke the concrete subclass override.
        self.init_seen = self.tag()
    }

    fn tag() -> int {
        return 1
    }

    fn score(k: int) -> int {
        return self.x + k
    }

    fn make_pair(delta: int) -> Pair {
        return Pair(self.x, delta)
    }

    fn inherited_only() -> int {
        return self.x * 2
    }
}

class Parent : GrandParent {
    y: int = 20

    fn _init(v: int, w: int) {
        super._init(v)
        self.y = w
    }

    override fn tag() -> int {
        return 2
    }

    override fn score(k: int) -> int {
        return super.score(k) + self.y
    }

    override fn make_pair(delta: int) -> Pair {
        return Pair(self.x + self.y, delta + 1)
    }
}

class Child : Parent {
    z: int = 30

    fn _init(v: int, w: int, z: int) {
        super._init(v, w)
        self.z = z
    }

    override fn tag() -> int {
        return 3
    }

    override fn score(k: int) -> int {
        return super.score(k) + self.z
    }

    override fn make_pair(delta: int) -> Pair {
        return Pair(self.x + self.y + self.z, delta + 2)
    }
}

fn dispatch_score(g: GrandParent, k: int) -> int {
    return g.score(k)
}

fn dispatch_pair(g: GrandParent, d: int) -> Pair {
    return g.make_pair(d)
}

fn main() {
    let g = GrandParent(5)
    let p = Parent(5, 7)
    let c = Child(5, 7, 9)

    if g.init_seen != 1 { giveup "GrandParent dynamic dispatch in _init failed" }
    if p.init_seen != 2 { giveup "Parent dynamic dispatch in _init failed" }
    if c.init_seen != 3 { giveup "Child dynamic dispatch in _init failed" }

    if c.inherited_only() != 10 { giveup "inherited non-overridden method failed" }

    // Polymorphic list[GrandParent] + zero-cost upcasts + subtype ==/!=
    let items: list[GrandParent] = [g, p, c]
    if dispatch_score(items[0], 1) != 6 { giveup "GrandParent score mismatch" }
    if dispatch_score(items[1], 1) != 13 { giveup "Parent score mismatch" }
    if dispatch_score(items[2], 1) != 22 { giveup "Child score mismatch" }

    // sret virtual method dispatch
    let pg = dispatch_pair(items[0], 10)
    let pp = dispatch_pair(items[1], 10)
    let pc = dispatch_pair(items[2], 10)
    if pg.a != 5 or pg.b != 10 { giveup "GrandParent sret mismatch" }
    if pp.a != 12 or pp.b != 11 { giveup "Parent sret mismatch" }
    if pc.a != 21 or pc.b != 12 { giveup "Child sret mismatch" }

    // Subtype-compatible pointer identity == and !=
    let as_base: GrandParent = c
    let opt_base: GrandParent? = c
    if as_base != c { giveup "Base == Child identity failed" }
    if opt_base != c { giveup "Base? == Child identity failed" }
    if as_base == p { giveup "distinct instances compared equal" }
}

main()
"#;
    assert_lowmir_100_percent(source, OptLevel::O1);
    assert_lowmir_100_percent(source, OptLevel::O2);
    run_jit(source, OptLevel::O1);
    run_jit(source, OptLevel::O2);
    #[cfg(feature = "llvm")]
    compile_llvm_obj(source, "multi_level_sret");
}

#[test]
fn sscc_witness_and_weak_bits_preserve_vtable_dispatch_and_reclaim_polymorphic_cycles_zero_leaks() {
    // Exercises:
    // 1. Weak ref to polymorphic receiver (`HDR_VTABLE_FLAG_HAS_WEAK` bit set in `[rx + 16]`)
    // 2. Cyclic polymorphic graph (`HDR_VTABLE_FLAG_IN_WITNESS` bit set under SSCC in `[rx + 16]`)
    // 3. Virtual method calls WHILE both low header bits are set (verifies `& HDR_VTABLE_PTR_MASK`
    //    and non-invariant load of `[rx + 16]` on BOTH Cranelift and LLVM 18)
    // 4. Full cycle reclamation with 0 leaks & `purple_enqueued == 0` under `--cycle-collector=sscc`.
    let source = r#"
class NodeBase {
    next: NodeBase? = none
    weight: int = 0

    fn compute() -> int {
        return self.weight
    }
}

class NodeDouble : NodeBase {
    fn _init(w: int) {
        self.weight = w
    }

    override fn compute() -> int {
        return self.weight * 2
    }
}

class NodeTriple : NodeBase {
    fn _init(w: int) {
        self.weight = w
    }

    override fn compute() -> int {
        return self.weight * 3
    }
}

fn eval_node(n: NodeBase) -> int {
    return n.compute()
}

fn build_and_verify_cycle() -> int {
    let a = NodeDouble(7)
    let b = NodeTriple(11)
    // Set HAS_WEAK bit on both polymorphic receivers before cyclic link and virtual calls.
    let weak wa: NodeBase? = a
    let weak wb: NodeBase? = b
    // Form cyclic polymorphic graph (sets SSCC witness bit on receiver header word!).
    a.next = b
    b.next = a

    let s1 = eval_node(a) + eval_node(b)
    if s1 != 14 + 33 {
        giveup "polymorphic dispatch with weak+witness header bits failed"
    }
    let ua = wa
    let ub = wb
    if ua == none or ub == none {
        giveup "weak polymorphic upgrade unexpectedly none"
    }
    let s2 = eval_node(ua) + eval_node(ub)
    if s2 != 47 {
        giveup "upgraded weak polymorphic dispatch failed"
    }
    return s2
}

fn main() {
    let total = 0
    for i in 0..20 {
        total += build_and_verify_cycle()
    }
    if total != 940 {
        giveup "unexpected total"
    }
    gc_collect()
}

main()
"#;
    assert_lowmir_100_percent(source, OptLevel::O2);
    #[cfg(feature = "llvm")]
    compile_llvm_obj(source, "sscc_witness_weak_vtable");

    let _guard = RUNTIME_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let mut opts = CompilationOptions::run_defaults();
    opts.optimize = OptimizeOptions::new(OptLevel::O2);
    opts.runtime.cycle_collector = CycleCollectorMode::Sscc;

    runtime_counters_reset();
    runtime_counters_set_enabled(true);
    talqor::run_source_with_options(source, opts).expect("SSCC polymorphic cycle test must succeed");
    let _ = talqor_gc_collect();
    runtime_counters_set_enabled(false);
    let snap = runtime_counters_snapshot();

    #[cfg(feature = "runtime-counters")]
    {
        assert_eq!(
            snap.purple_enqueued, 0,
            "SSCC must never enqueue into legacy purple queue: {snap:?}"
        );
        assert!(
            snap.gc_cycles_reclaimed >= 20,
            "expected >= 20 reclaimed polymorphic cycles under SSCC: {snap:?}"
        );
        assert_eq!(
            snap.arc_deallocations, snap.allocation_count,
            "polymorphic cyclic graph leaked memory under SSCC: alloc={} dealloc={}",
            snap.allocation_count, snap.arc_deallocations
        );
    }
    #[cfg(not(feature = "runtime-counters"))]
    {
        assert!(!talqor::runtime::runtime_counters_enabled());
        assert_eq!(snap.gc_cycles_reclaimed, 0);
    }
}

#[test]
fn sscc_reclaims_base_sub_diffscc_counterexample_with_zero_leaks() {
    // Live runtime verification of ADR 0015 §5.1 / #95 #1:
    //   class Base { next: Sub? }
    //   class Sub : Base {}
    //   fn make_cycle(a: Base, b: Sub) { a.next = b }  // called with make_cycle(s, s)!
    let source = r#"
class Base {
    next: Sub? = none
}

class Sub : Base {
    id: int = 0

    fn _init(id: int) {
        self.id = id
    }
}

fn make_cycle(a: Base, b: Sub) {
    a.next = b
}

fn run_once(k: int) {
    let s = Sub(k)
    make_cycle(s, s)
}

fn main() {
    for i in 0..25 {
        run_once(i)
    }
    gc_collect()
}

main()
"#;
    assert_lowmir_100_percent(source, OptLevel::O2);
    #[cfg(feature = "llvm")]
    compile_llvm_obj(source, "sscc_diffscc_counterexample");

    let _guard = RUNTIME_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let mut opts = CompilationOptions::run_defaults();
    opts.optimize = OptimizeOptions::new(OptLevel::O2);
    opts.runtime.cycle_collector = CycleCollectorMode::Sscc;

    runtime_counters_reset();
    runtime_counters_set_enabled(true);
    talqor::run_source_with_options(source, opts)
        .expect("#95 #1 make_cycle(s, s) under SSCC must succeed");
    let _ = talqor_gc_collect();
    runtime_counters_set_enabled(false);
    let snap = runtime_counters_snapshot();

    #[cfg(feature = "runtime-counters")]
    {
        assert_eq!(snap.purple_enqueued, 0, "SSCC purple_enqueued must stay 0");
        assert!(
            snap.gc_cycles_reclaimed >= 25,
            "SSCC must reclaim all 25 self-cycles formed through `a: Base; a.next = b: Sub`: {snap:?}"
        );
        assert_eq!(
            snap.arc_deallocations, snap.allocation_count,
            "make_cycle(s, s) leaked under SSCC: alloc={} dealloc={}",
            snap.allocation_count, snap.arc_deallocations
        );
    }
    #[cfg(not(feature = "runtime-counters"))]
    {
        assert!(!talqor::runtime::runtime_counters_enabled());
        assert_eq!(snap.gc_cycles_reclaimed, 0);
    }
}

#[test]
fn cross_module_transitive_single_inheritance_and_override_dispatch() {
    let dir = std::env::temp_dir().join("talqor_m4c_cross_mod_test");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp dir");

    let root_path = dir.join("root_mod.tq");
    let mid_path = dir.join("mid_mod.tq");
    let main_path = dir.join("main_mod.tq");

    std::fs::write(
        &root_path,
        "\
export Root

class Root {
    base_val: int = 100

    fn _init(v: int) {
        self.base_val = v
    }

    fn compute() -> int {
        return self.base_val
    }
}
",
    )
    .unwrap();

    std::fs::write(
        &mid_path,
        "\
from root_mod import Root
export Mid

class Mid : Root {
    mid_val: int = 20

    fn _init(v: int, m: int) {
        super._init(v)
        self.mid_val = m
    }

    override fn compute() -> int {
        return super.compute() + self.mid_val
    }
}
",
    )
    .unwrap();

    std::fs::write(
        &main_path,
        "\
from mid_mod import Mid

class Leaf : Mid {
    leaf_val: int = 3

    fn _init(v: int, m: int, l: int) {
        super._init(v, m)
        self.leaf_val = l
    }

    override fn compute() -> int {
        return super.compute() + self.leaf_val
    }
}

fn call_mid(x: Mid) -> int {
    return x.compute()
}

fn main() {
    let m = Mid(10, 20)
    let l = Leaf(10, 20, 5)
    if call_mid(m) != 30 { giveup \"Mid compute failed\" }
    if call_mid(l) != 35 { giveup \"Leaf transitive compute failed\" }
    if l.base_val != 10 { giveup \"transitively inherited prefix field failed\" }
}

main()
",
    )
    .unwrap();

    let _guard = RUNTIME_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let mut opts = CompilationOptions::run_defaults();
    opts.optimize = OptimizeOptions::new(OptLevel::O2);
    talqor::run_file_with_module_context_and_options(
        &main_path,
        ModuleResolutionContext::new(Some(&dir)),
        opts,
    )
    .expect("cross-module transitive inheritance must compile and pass");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn devirtualized_monomorphic_noop_method_preserves_null_receiver_trap() {
    // ADR 0015 §4 Rule D2 / #95 #5: even when `OnlySub.noop()` is the unique live
    // implementation and does not touch `self`, calling it on a null receiver (e.g., via
    // cast from `Any`) must still trap deterministically with `talqor_null_obj_error`.
    let source = r#"
class Base {
    fn noop() {}
}

class OnlySub : Base {
    override fn noop() {}
}

fn call_noop(b: Base) {
    b.noop()
}

fn main() {
    let live = OnlySub()
    call_noop(live)
    let opt_base: Base? = none
    let null_base = (Base)(opt_base)
    let trapped = false
    try {
        call_noop(null_base)
    } except (str err) {
        if err.byte_len() == 23 {
            trapped = true
        }
    }
    if not trapped {
        giveup "devirtualized Rule D2 noop on null receiver must trap!"
    }
}

main()
"#;
    assert_lowmir_100_percent(source, OptLevel::O2);
    run_jit(source, OptLevel::O2);
    #[cfg(feature = "llvm")]
    compile_llvm_obj(source, "devirt_null_guard");
}

#[test]
fn negative_diagnostics_cover_all_inheritance_and_override_errors() {
    // 1. Struct cannot inherit from class
    compile_expect_err(
        "class Base {}\nstruct Bad : Base { x: int }",
        "struct",
    );

    // 2. Class cannot inherit from struct
    compile_expect_err(
        "struct Val { x: int }\nclass Bad : Val {}",
        "struct",
    );

    // 3. Unknown base class
    compile_expect_err(
        "class Bad : DoesNotExist {}",
        "unknown",
    );

    // 4. Direct and mutual cyclic inheritance
    compile_expect_err("class SelfCycle : SelfCycle {}", "cyclic");
    compile_expect_err(
        "class A : B {}\nclass B : A {}",
        "cyclic",
    );

    // 5. Field shadowing in subclass
    compile_expect_err(
        "class Base { x: int = 1 }\nclass Sub : Base { x: int = 2 }",
        "shadow",
    );

    // 6. Missing `override` when redefining inherited method
    compile_expect_err(
        "class Base { fn m() -> int { return 1 } }\nclass Sub : Base { fn m() -> int { return 2 } }",
        "override",
    );

    // 7. Spurious `override` when base has no matching method
    compile_expect_err(
        "class Base {}\nclass Sub : Base { override fn ghost() {} }",
        "override",
    );

    // 8. `override` on `_init` or `@static`
    compile_expect_err(
        "class Base { fn _init() {} }\nclass Sub : Base { override fn _init() {} }",
        "_init",
    );
    compile_expect_err(
        "class Base { @static fn s() {} }\nclass Sub : Base { @static override fn s() {} }",
        "static",
    );

    // 9. Visibility tightening (`private override` overriding public method)
    compile_expect_err(
        "class Base { fn m() {} }\nclass Sub : Base { @private override fn m() {} }",
        "private",
    );

    // 10. Signature mismatch (param type / return type / arity)
    compile_expect_err(
        "class Base { fn m(x: int) -> int { return x } }\nclass Sub : Base { override fn m(x: float) -> int { return 0 } }",
        "override",
    );
    compile_expect_err(
        "class Base { fn m() -> int { return 1 } }\nclass Sub : Base { override fn m() -> bool { return true } }",
        "override",
    );

    // 11. Subclass accessing inherited `@private` field
    compile_expect_err(
        "class Base { @private secret: int = 1 }\nclass Sub : Base { fn leak() -> int { return self.secret } }",
        "private",
    );

    // 12. `list[T]` invariance: `list[Sub]` is NOT assignable to `list[Base]`
    compile_expect_err(
        "class Base {}\nclass Sub : Base {}\nfn take(xs: list[Base]) {}\nfn main() { let subs: list[Sub] = []\ntake(subs) }",
        "incompatible",
    );

    // 13. Unrelated sibling comparison `SubA == SubB` rejected
    compile_expect_err(
        "class Base {}\nclass SubA : Base {}\nclass SubB : Base {}\nfn main() { let a = SubA()\nlet b = SubB()\nlet eq = a == b }",
        "cannot compare",
    );

    // 14. Standalone `super`, `super.field`, `super.m()` in root class, and `super` shadowing
    compile_expect_err(
        "class Base {}\nclass Sub : Base { fn f() { let x = super } }",
        "super",
    );
    compile_expect_err(
        "class Base { x: int = 1 }\nclass Sub : Base { fn f() -> int { return super.x } }",
        "super",
    );
    compile_expect_err(
        "class Root { fn f() { super.f() } }",
        "super",
    );
    compile_expect_err(
        "class Base {}\nclass Sub : Base { fn f() { let super = 1 } }",
        "super",
    );
}

#[test]
fn o2_field_aliasing_root_ancestor_prevents_t5_uaf_t4b_leak_gvn_and_licm_miscompilations() {
    // Audit #133 Blocker #1 regressions: MIR field-aliasing and `FieldWriteSummary` must
    // canonicalize `Base` and `Sub` inherited prefix fields to the root ancestor class.
    let source = r#"
class Boxed {
    val: int = 0
    fn _init(v: int) { self.val = v }
}

class Base {
    x: int = 1
    child: Boxed? = none
}

class Sub : Base {
    extra: int = 5
}

fn test_t5_no_uaf(b: Base, s: Sub) -> int {
    let c = b.child
    s.child = none
    let n1 = Boxed(111)
    let n2 = Boxed(222)
    if c == none { return -1 }
    if n1.val + n2.val != 333 { return -2 }
    return c.val
}

fn test_t4b_no_leak(b: Base, s: Sub) {
    b.child = none
    s.child = Boxed(10)
    b.child = Boxed(20)
}

fn test_gvn_direct(b: Base, s: Sub) -> int {
    let a = b.x
    s.x = 99
    return a + b.x
}

fn mutate_sub_x(s: Sub, v: int) {
    s.x = v
}

fn test_gvn_interproc(b: Base, s: Sub) -> int {
    let a = b.x
    mutate_sub_x(s, 99)
    return a + b.x
}

fn test_licm_direct(b: Base, s: Sub) -> int {
    let init = b.x
    let sum = init
    for i in 1..17 {
        sum += b.x
        s.x = i
    }
    return sum
}

fn test_licm_interproc(b: Base, s: Sub) -> int {
    let init = b.x
    let sum = init
    for i in 1..17 {
        sum += b.x
        mutate_sub_x(s, i)
    }
    return sum
}

fn main() {
    let s1 = Sub()
    s1.child = Boxed(777)
    if test_t5_no_uaf(s1, s1) != 777 {
        giveup "T5 borrowed-load UAF via Base/Sub aliasing"
    }

    let s2 = Sub()
    for i in 0..20 {
        test_t4b_no_leak(s2, s2)
    }
    s2.child = none

    let s3 = Sub()
    s3.x = 1
    if test_gvn_direct(s3, s3) != 100 {
        giveup "MidGVN direct Base/Sub aliasing miscompilation"
    }

    let s4 = Sub()
    s4.x = 1
    if test_gvn_interproc(s4, s4) != 100 {
        giveup "MidGVN CallSummary Base/Sub aliasing miscompilation"
    }

    let s5 = Sub()
    s5.x = 1
    // init(1) + iter1(1) + iter2(1) + iter3(2) + ... + iter16(15) = 1 + 1 + 120 = 122
    let expected_licm = 1 + 1 + (15 * 16) / 2
    if test_licm_direct(s5, s5) != expected_licm {
        giveup "MidLICM direct Base/Sub aliasing miscompilation"
    }

    let s6 = Sub()
    s6.x = 1
    if test_licm_interproc(s6, s6) != expected_licm {
        giveup "MidLICM CallSummary Base/Sub aliasing miscompilation"
    }
}

main()
"#;
    assert_lowmir_100_percent(source, OptLevel::O2);
    run_jit(source, OptLevel::O0);
    run_jit(source, OptLevel::O2);
    #[cfg(feature = "llvm")]
    compile_llvm_obj(source, "o2_root_ancestor_aliasing");

    // Verify zero leaks on T4b loop at `-O2`!
    let _guard = RUNTIME_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let mut opts = CompilationOptions::run_defaults();
    opts.optimize = OptimizeOptions::new(OptLevel::O2);
    runtime_counters_reset();
    runtime_counters_set_enabled(true);
    talqor::run_source_with_options(source, opts).expect("T4b leak check run must pass");
    let _ = talqor_gc_collect();
    runtime_counters_set_enabled(false);
    let snap = runtime_counters_snapshot();
    assert_eq!(
        snap.arc_deallocations, snap.allocation_count,
        "T4b Base/Sub aliasing leaked objects: alloc={} dealloc={}",
        snap.allocation_count, snap.arc_deallocations
    );
}

#[test]
fn private_methods_are_strictly_non_virtual_and_cannot_be_hijacked_by_subclass() {
    // Audit #133 Blocker #2 regressions: `@private` methods never enter `vtable_slots`
    // and cannot be overwritten/hijacked by subclass non-override methods with same or
    // different signatures.
    let source = r#"
class Base {
    @private
    fn helper() -> int {
        return 42
    }

    fn call_helper() -> int {
        return self.helper()
    }
}

class SameSigSub : Base {
    fn helper() -> int {
        return 999
    }
}

class SameSigSubSub : SameSigSub {
    override fn helper() -> int {
        return 1000
    }
}

class DiffSigSub : Base {
    fn helper(s: str, n: int) -> str {
        if n > 0 { return s }
        return "empty"
    }
}

fn call_base(b: Base) -> int {
    return b.call_helper()
}

fn call_sub_helper(s: SameSigSub) -> int {
    return s.helper()
}

fn main() {
    let b = Base()
    let s = SameSigSub()
    let ss = SameSigSubSub()
    let d = DiffSigSub()

    if call_base(b) != 42 { giveup "Base.call_helper failed" }
    if call_base(s) != 42 { giveup "SameSigSub hijacked Base.@private helper!" }
    if call_base(ss) != 42 { giveup "SameSigSubSub hijacked Base.@private helper!" }
    if call_base(d) != 42 { giveup "DiffSigSub hijacked Base.@private helper!" }

    // Subclass's own non-private `helper` has its own independent vtable slot for `SameSigSub` hierarchy.
    if call_sub_helper(s) != 999 { giveup "SameSigSub.helper dispatch failed" }
    if call_sub_helper(ss) != 1000 { giveup "SameSigSubSub.helper override dispatch failed" }
    if d.helper("ok", 1).byte_len() != 2 { giveup "DiffSigSub.helper direct call failed" }
}

main()
"#;
    assert_lowmir_100_percent(source, OptLevel::O2);
    run_jit(source, OptLevel::O1);
    run_jit(source, OptLevel::O2);
    #[cfg(feature = "llvm")]
    compile_llvm_obj(source, "private_non_virtual");
}

#[test]
fn cross_module_exported_root_template_methods_and_helpers_dispatch_virtually() {
    // Audit #133 Blocker #3 regression: an exported root class with NO subclasses inside
    // its defining module must still dispatch virtually inside its template methods and
    // exported polymorphic helpers when subclassed by an importing module, while keeping
    // `@private` methods non-virtual.
    let dir = std::env::temp_dir().join("talqor_m4c_xmod_template_test");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp dir");

    let root_path = dir.join("xmod_root.tq");
    let sub_path = dir.join("xmod_sub.tq");

    std::fs::write(
        &root_path,
        "\
export Root, call_root

class Root {
    fn value() -> int { return 1 }
    fn doubled() -> int { return self.value() * 2 }

    @private
    fn priv_id() -> int { return 7 }
    fn get_priv() -> int { return self.priv_id() }
}

fn call_root(r: Root) -> int {
    return r.value()
}
",
    )
    .unwrap();

    std::fs::write(
        &sub_path,
        "\
from xmod_root import Root, call_root

class Sub : Root {
    override fn value() -> int { return 50 }
    fn priv_id() -> int { return 999 }
}

fn main() {
    let r = Root()
    let s = Sub()
    if r.doubled() != 2 { giveup \"Root.doubled mismatch\" }
    if s.doubled() != 100 { giveup \"Sub.doubled cross-module template dispatch failed\" }
    if call_root(r) != 1 { giveup \"call_root(Root) mismatch\" }
    if call_root(s) != 50 { giveup \"call_root(Sub) cross-module virtual dispatch failed\" }
    if s.get_priv() != 7 { giveup \"cross-module @private method hijacked by Sub\" }
    if s.priv_id() != 999 { giveup \"Sub own non-private priv_id failed\" }
}

main()
",
    )
    .unwrap();

    let _guard = RUNTIME_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let mut opts = CompilationOptions::run_defaults();
    opts.optimize = OptimizeOptions::new(OptLevel::O2);
    talqor::run_file_with_module_context_and_options(
        &sub_path,
        ModuleResolutionContext::new(Some(&dir)),
        opts,
    )
    .expect("cross-module exported Root template & helper virtual dispatch must pass");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn virtual_call_prevents_unsound_list_fusion_and_weak_drop_reordering() {
    // Audit #133 Blocker #4 regression: polymorphic virtual calls inside list iteration
    // loops must prevent unsound fusion/shape assumptions, and weak-observing virtual
    // calls must be treated conservatively by `mid_arc_opt`.
    let source = r#"
class Mutator {
    fn step(xs: list[int], i: int) -> int {
        return xs[i]
    }
}

class AppendingMutator : Mutator {
    override fn step(xs: list[int], i: int) -> int {
        if len(xs) < 3 {
            append(xs, 100)
        }
        return xs[i]
    }
}

fn run_loop(m: Mutator, xs: list[int]) -> int {
    let acc = 0
    for x in xs {
        acc += m.step(xs, 0) + x
    }
    return acc
}

fn main() {
    let a = Mutator()
    let b = AppendingMutator()
    let xs1: list[int] = [1, 2]
    let xs2: list[int] = [1, 2]
    let r1 = run_loop(a, xs1)
    let r2 = run_loop(b, xs2)
    if r1 != 5 { giveup "Mutator loop mismatch" }
    if len(xs2) != 3 { giveup "AppendingMutator side effect missing" }
    // Iter 0: step appends 100, returns 1 -> +1 = 2; Iter 1: +1+2 = 5; Iter 2: +1+100 = 106.
    if r2 != 106 { giveup "AppendingMutator loop skipped newly appended element (unsound fusion!)" }
}

main()
"#;
    assert_lowmir_100_percent(source, OptLevel::O2);
    run_jit(source, OptLevel::O0);
    run_jit(source, OptLevel::O2);
    #[cfg(feature = "llvm")]
    compile_llvm_obj(source, "vcall_fusion_escape_safety");
}
