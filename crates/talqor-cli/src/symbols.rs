use talqor::ast;
use talqor::common::Span;

use crate::pretty;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SymbolKind {
    Import,
    Variable,
    Function,
    Iterator,
    Extern,
    Class,
    Structure,
    Enum,
    EnumMember,
    Method,
    Field,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymbolNode {
    pub name: String,
    pub detail: String,
    pub kind: SymbolKind,
    pub span: Span,
    pub selection_span: Span,
    pub children: Vec<SymbolNode>,
}

pub fn collect_document_symbols(program: &ast::Program) -> Vec<SymbolNode> {
    let mut symbols = Vec::new();
    for decl in &program.decls {
        match decl {
            ast::TopLevelDecl::Import(import_decl) => {
                append_import_symbols(&mut symbols, import_decl);
            }
            ast::TopLevelDecl::VarDecl(var_decl) => {
                if !var_decl.name.node.is_empty() {
                    symbols.push(SymbolNode {
                        name: var_decl.name.node.clone(),
                        detail: pretty::var_decl_signature(var_decl),
                        kind: SymbolKind::Variable,
                        span: var_decl.span.merge(var_decl.name.span),
                        selection_span: var_decl.name.span,
                        children: Vec::new(),
                    });
                }
            }
            ast::TopLevelDecl::Function(function) => {
                if !function.name.node.is_empty() {
                    symbols.push(SymbolNode {
                        name: function.name.node.clone(),
                        detail: pretty::function_signature(function),
                        kind: SymbolKind::Function,
                        span: symbol_span(
                            function.span,
                            &function.annotations,
                            function.name.span,
                        ),
                        selection_span: function.name.span,
                        children: Vec::new(),
                    });
                }
            }
            ast::TopLevelDecl::Iterator(iterator) => {
                if !iterator.name.node.is_empty() {
                    symbols.push(SymbolNode {
                        name: iterator.name.node.clone(),
                        detail: pretty::iterator_signature(iterator),
                        kind: SymbolKind::Iterator,
                        span: symbol_span(
                            iterator.span,
                            &iterator.annotations,
                            iterator.name.span,
                        ),
                        selection_span: iterator.name.span,
                        children: Vec::new(),
                    });
                }
            }
            ast::TopLevelDecl::Extern(extern_decl) => {
                if !extern_decl.name.node.is_empty() {
                    symbols.push(SymbolNode {
                        name: extern_decl.name.node.clone(),
                        detail: pretty::extern_signature(extern_decl),
                        kind: SymbolKind::Extern,
                        span: extern_decl.span.merge(extern_decl.name.span),
                        selection_span: extern_decl.name.span,
                        children: Vec::new(),
                    });
                }
            }
            ast::TopLevelDecl::Class(class_decl) => {
                if !class_decl.name.node.is_empty() {
                    let detail = match &class_decl.super_class {
                        Some(sup) => format!("class {} : {}", class_decl.name.node, sup.node),
                        None => format!("class {}", class_decl.name.node),
                    };
                    symbols.push(SymbolNode {
                        name: class_decl.name.node.clone(),
                        detail,
                        kind: SymbolKind::Class,
                        span: symbol_span(
                            class_decl.span,
                            &class_decl.annotations,
                            class_decl.name.span,
                        ),
                        selection_span: class_decl.name.span,
                        children: collect_class_members(&class_decl.members),
                    });
                }
            }
            ast::TopLevelDecl::Structure(structure_decl) => {
                if !structure_decl.name.node.is_empty() {
                    symbols.push(SymbolNode {
                        name: structure_decl.name.node.clone(),
                        detail: format!("struct {}", structure_decl.name.node),
                        kind: SymbolKind::Structure,
                        span: symbol_span(
                            structure_decl.span,
                            &structure_decl.annotations,
                            structure_decl.name.span,
                        ),
                        selection_span: structure_decl.name.span,
                        children: collect_structure_members(&structure_decl.members),
                    });
                }
            }
            ast::TopLevelDecl::Enum(enum_decl) => {
                if !enum_decl.name.node.is_empty() {
                    symbols.push(SymbolNode {
                        name: enum_decl.name.node.clone(),
                        detail: format!("enum {}", enum_decl.name.node),
                        kind: SymbolKind::Enum,
                        span: symbol_span(
                            enum_decl.span,
                            &enum_decl.annotations,
                            enum_decl.name.span,
                        ),
                        selection_span: enum_decl.name.span,
                        children: collect_enum_variants(&enum_decl.variants),
                    });
                }
            }
            ast::TopLevelDecl::Export(_) | ast::TopLevelDecl::Stmt(_) => {}
        }
    }
    symbols
}

pub fn flatten_symbols(symbols: &[SymbolNode]) -> Vec<SymbolNode> {
    let mut flat = Vec::new();
    for symbol in symbols {
        flat.push(symbol.clone());
        flat.extend(flatten_symbols(&symbol.children));
    }
    flat
}

pub fn collect_block_var_symbols(block: &ast::Block) -> Vec<SymbolNode> {
    let mut symbols = Vec::new();
    append_block_var_symbols(&mut symbols, block);
    symbols
}

fn append_block_var_symbols(symbols: &mut Vec<SymbolNode>, block: &ast::Block) {
    for stmt in &block.stmts {
        match stmt {
            ast::Stmt::VarDecl(var_decl) => {
                if !var_decl.name.node.is_empty() {
                    symbols.push(SymbolNode {
                        name: var_decl.name.node.clone(),
                        detail: pretty::var_decl_signature(var_decl),
                        kind: SymbolKind::Variable,
                        span: var_decl.span.merge(var_decl.name.span),
                        selection_span: var_decl.name.span,
                        children: Vec::new(),
                    });
                }
            }
            ast::Stmt::If(if_stmt) => {
                append_block_var_symbols(symbols, &if_stmt.body);
                for elif in &if_stmt.elif_clauses {
                    append_block_var_symbols(symbols, &elif.body);
                }
                if let Some(else_body) = &if_stmt.else_body {
                    append_block_var_symbols(symbols, else_body);
                }
            }
            ast::Stmt::Match(match_stmt) => {
                for arm in &match_stmt.arms {
                    let tmp_block = ast::Block {
                        stmts: vec![(*arm.body).clone()],
                        span: arm.span,
                    };
                    append_block_var_symbols(symbols, &tmp_block);
                }
            }
            ast::Stmt::While(while_stmt) => {
                append_block_var_symbols(symbols, &while_stmt.body);
            }
            ast::Stmt::For(for_stmt) => {
                append_block_var_symbols(symbols, &for_stmt.body);
            }
            ast::Stmt::Try(try_stmt) => {
                append_block_var_symbols(symbols, &try_stmt.body);
                for clause in &try_stmt.except_clauses {
                    append_block_var_symbols(symbols, &clause.body);
                }
                if let Some(finally_body) = &try_stmt.finally {
                    append_block_var_symbols(symbols, finally_body);
                }
            }
            ast::Stmt::Block(inner) => {
                append_block_var_symbols(symbols, inner);
            }
            _ => {}
        }
    }
}

fn symbol_span(decl_span: Span, annotations: &[ast::Annotation], selection_span: Span) -> Span {
    let mut span = decl_span.merge(selection_span);
    for annotation in annotations {
        span = span.merge(annotation.span);
    }
    span
}

fn append_import_symbols(symbols: &mut Vec<SymbolNode>, import_decl: &ast::ImportDecl) {
    match &import_decl.items {
        ast::ImportItems::Module => {
            let (name, span) = if let Some(alias) = &import_decl.alias {
                (alias.node.clone(), alias.span)
            } else if let Some(last) = import_decl.module_path.last() {
                (last.node.clone(), last.span)
            } else {
                return;
            };
            if !name.is_empty() {
                symbols.push(SymbolNode {
                    name,
                    detail: "import".to_string(),
                    kind: SymbolKind::Import,
                    span: import_decl.span.merge(span),
                    selection_span: span,
                    children: Vec::new(),
                });
            }
        }
        ast::ImportItems::Names(names) => {
            for name in names {
                if !name.node.is_empty() {
                    symbols.push(SymbolNode {
                        name: name.node.clone(),
                        detail: "from import".to_string(),
                        kind: SymbolKind::Import,
                        span: import_decl.span.merge(name.span),
                        selection_span: name.span,
                        children: Vec::new(),
                    });
                }
            }
            if let Some(alias) = &import_decl.alias {
                if !alias.node.is_empty() {
                    symbols.push(SymbolNode {
                        name: alias.node.clone(),
                        detail: "import alias".to_string(),
                        kind: SymbolKind::Import,
                        span: import_decl.span.merge(alias.span),
                        selection_span: alias.span,
                        children: Vec::new(),
                    });
                }
            }
        }
        ast::ImportItems::Wildcard => {
            if let Some(alias) = &import_decl.alias {
                if !alias.node.is_empty() {
                    symbols.push(SymbolNode {
                        name: alias.node.clone(),
                        detail: "import alias".to_string(),
                        kind: SymbolKind::Import,
                        span: import_decl.span.merge(alias.span),
                        selection_span: alias.span,
                        children: Vec::new(),
                    });
                }
            }
        }
    }
}

fn collect_class_members(members: &[ast::ClassMember]) -> Vec<SymbolNode> {
    let mut nodes = Vec::new();
    for member in members {
        match member {
            ast::ClassMember::Field(field) => {
                if !field.name.node.is_empty() {
                    nodes.push(SymbolNode {
                        name: field.name.node.clone(),
                        detail: pretty::field_signature(field),
                        kind: SymbolKind::Field,
                        span: symbol_span(field.span, &field.annotations, field.name.span),
                        selection_span: field.name.span,
                        children: Vec::new(),
                    });
                }
            }
            ast::ClassMember::Method(function) => {
                if !function.name.node.is_empty() {
                    nodes.push(SymbolNode {
                        name: function.name.node.clone(),
                        detail: pretty::function_signature(function),
                        kind: SymbolKind::Method,
                        span: symbol_span(
                            function.span,
                            &function.annotations,
                            function.name.span,
                        ),
                        selection_span: function.name.span,
                        children: Vec::new(),
                    });
                }
            }
        }
    }
    nodes
}

fn collect_structure_members(members: &[ast::StructureMember]) -> Vec<SymbolNode> {
    let mut nodes = Vec::new();
    for member in members {
        match member {
            ast::StructureMember::Field(field) => {
                if !field.name.node.is_empty() {
                    nodes.push(SymbolNode {
                        name: field.name.node.clone(),
                        detail: pretty::field_signature(field),
                        kind: SymbolKind::Field,
                        span: symbol_span(field.span, &field.annotations, field.name.span),
                        selection_span: field.name.span,
                        children: Vec::new(),
                    });
                }
            }
            ast::StructureMember::Method(function) => {
                if !function.name.node.is_empty() {
                    nodes.push(SymbolNode {
                        name: function.name.node.clone(),
                        detail: pretty::function_signature(function),
                        kind: SymbolKind::Method,
                        span: symbol_span(
                            function.span,
                            &function.annotations,
                            function.name.span,
                        ),
                        selection_span: function.name.span,
                        children: Vec::new(),
                    });
                }
            }
        }
    }
    nodes
}

fn collect_enum_variants(variants: &[ast::EnumVariant]) -> Vec<SymbolNode> {
    variants
        .iter()
        .filter(|variant| !variant.name.node.is_empty())
        .map(|variant| SymbolNode {
            name: variant.name.node.clone(),
            detail: pretty::enum_variant_signature(variant),
            kind: SymbolKind::EnumMember,
            span: variant.span.merge(variant.name.span),
            selection_span: variant.name.span,
            children: Vec::new(),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use talqor::parser;

    fn assert_valid_symbol_spans(source: &str, symbols: &[SymbolNode]) {
        for symbol in symbols {
            assert!(!symbol.name.is_empty(), "symbol name must not be empty");
            assert!(
                symbol.span.start <= symbol.selection_span.start
                    && symbol.selection_span.end <= symbol.span.end,
                "selection_span {:?} must be inside span {:?} for '{}'",
                symbol.selection_span,
                symbol.span,
                symbol.name
            );
            assert!(
                (symbol.span.end as usize) <= source.len(),
                "span {:?} exceeds source length {} for '{}'",
                symbol.span,
                source.len(),
                symbol.name
            );
            let selected =
                &source[symbol.selection_span.start as usize..symbol.selection_span.end as usize];
            assert_eq!(selected, symbol.name);

            for child in &symbol.children {
                assert!(
                    symbol.span.start <= child.span.start && child.span.end <= symbol.span.end,
                    "child '{}' span {:?} must be enclosed by parent '{}' span {:?}",
                    child.name,
                    child.span,
                    symbol.name,
                    symbol.span
                );
            }
            assert_valid_symbol_spans(source, &symbol.children);
        }
    }

    #[test]
    fn collects_v1_8_declarations_types_and_hierarchies() {
        let source = "\
import math as m
from stats import mean

const DEFAULT_EPS = 0.001
let history: list[float] = []

extern \"C\" fn c_sqrt(x: float) -> float

iter range_step(limit: int) {
    yield limit
}

enum Mode {
    Fast,
    Accurate = 2,
}

struct Vec2 {
    x: float,
    y = 0.0,

    fn norm2() -> float {
        return self.x * self.x + self.y * self.y
    }
}

class Node {
    value: float
    visits = 0
    const label = \"root\"
    next: Node? = none

    fn _init(value: float, next: Node? = none) {
        self.value = value
        self.next = next
    }

    fn collect(out: list[float]) {
        self.visits += 1
    }
}

async fn load_root(seed: float) -> Node? {
    return Node(seed, none)
}

fn score_all(nodes: list[Node], fallback: Node?) -> float {
    return 0.0
}
";
        let (program, diag) = parser::parse(source);
        assert!(
            !diag.has_errors(),
            "unexpected parse errors: {}",
            diag.format(source, "<test>")
        );

        let symbols = collect_document_symbols(&program);
        assert_valid_symbol_spans(source, &symbols);

        let names: Vec<(&str, SymbolKind)> = symbols
            .iter()
            .map(|s| (s.name.as_str(), s.kind))
            .collect();
        assert_eq!(
            names,
            vec![
                ("m", SymbolKind::Import),
                ("mean", SymbolKind::Import),
                ("DEFAULT_EPS", SymbolKind::Variable),
                ("history", SymbolKind::Variable),
                ("c_sqrt", SymbolKind::Extern),
                ("range_step", SymbolKind::Iterator),
                ("Mode", SymbolKind::Enum),
                ("Vec2", SymbolKind::Structure),
                ("Node", SymbolKind::Class),
                ("load_root", SymbolKind::Function),
                ("score_all", SymbolKind::Function),
            ]
        );

        let history_sym = symbols.iter().find(|s| s.name == "history").unwrap();
        assert!(history_sym.detail.contains("history: list[float] = []"));

        let extern_sym = symbols.iter().find(|s| s.name == "c_sqrt").unwrap();
        assert!(extern_sym.detail.contains("c_sqrt(x: float) -> float"));

        let iter_sym = symbols.iter().find(|s| s.name == "range_step").unwrap();
        assert!(iter_sym.detail.contains("range_step(limit: int)"));

        let mode_sym = symbols.iter().find(|s| s.name == "Mode").unwrap();
        assert_eq!(mode_sym.detail, "enum Mode");
        assert_eq!(mode_sym.children.len(), 2);
        assert_eq!(mode_sym.children[0].name, "Fast");
        assert_eq!(mode_sym.children[0].kind, SymbolKind::EnumMember);
        assert_eq!(mode_sym.children[0].detail, "Fast");
        assert_eq!(mode_sym.children[1].name, "Accurate");
        assert_eq!(mode_sym.children[1].kind, SymbolKind::EnumMember);
        assert_eq!(mode_sym.children[1].detail, "Accurate = 2");

        let vec_sym = symbols.iter().find(|s| s.name == "Vec2").unwrap();
        assert_eq!(vec_sym.detail, "struct Vec2");
        assert_eq!(vec_sym.children.len(), 3);
        assert_eq!(vec_sym.children[0].name, "x");
        assert_eq!(vec_sym.children[0].kind, SymbolKind::Field);
        assert!(vec_sym.children[0].detail.contains("x: float"));
        assert_eq!(vec_sym.children[1].name, "y");
        assert_eq!(vec_sym.children[1].kind, SymbolKind::Field);
        assert!(vec_sym.children[1].detail.contains("y = 0.0"));
        assert_eq!(vec_sym.children[2].name, "norm2");
        assert_eq!(vec_sym.children[2].kind, SymbolKind::Method);
        assert!(vec_sym.children[2].detail.contains("norm2() -> float"));

        let node_sym = symbols.iter().find(|s| s.name == "Node").unwrap();
        assert_eq!(node_sym.detail, "class Node");
        let node_children: Vec<(&str, SymbolKind)> = node_sym
            .children
            .iter()
            .map(|c| (c.name.as_str(), c.kind))
            .collect();
        assert_eq!(
            node_children,
            vec![
                ("value", SymbolKind::Field),
                ("visits", SymbolKind::Field),
                ("label", SymbolKind::Field),
                ("next", SymbolKind::Field),
                ("_init", SymbolKind::Method),
                ("collect", SymbolKind::Method),
            ]
        );
        assert!(node_sym.children[1].detail.contains("visits = 0"));
        assert!(node_sym.children[2].detail.contains("const label = \"root\""));
        assert!(node_sym.children[3].detail.contains("next: Node? = none"));
        assert!(node_sym.children[4]
            .detail
            .contains("_init(value: float, next: Node? = none)"));
        assert!(node_sym.children[5]
            .detail
            .contains("collect(out: list[float])"));

        let async_sym = symbols.iter().find(|s| s.name == "load_root").unwrap();
        assert!(async_sym.detail.starts_with("async "));
        assert!(async_sym.detail.contains("load_root(seed: float) -> Node?"));

        let score_sym = symbols.iter().find(|s| s.name == "score_all").unwrap();
        assert!(score_sym
            .detail
            .contains("score_all(nodes: list[Node], fallback: Node?) -> float"));
    }

    #[test]
    fn canonicalizes_legacy_class_and_structure_details_and_handles_incomplete_code() {
        let legacy_source = "\
def class LegacyNode {
    let count: Number.int64 = 0;
}

def structure LegacyPair {
    let left: Number.int64 = 1;
}
";
        let (program, diag) = parser::parse(legacy_source);
        assert!(!diag.has_errors());
        let symbols = collect_document_symbols(&program);
        assert_valid_symbol_spans(legacy_source, &symbols);
        assert_eq!(symbols[0].detail, "class LegacyNode");
        assert_eq!(symbols[1].detail, "struct LegacyPair");

        let flat = flatten_symbols(&symbols);
        let flat_names: Vec<&str> = flat.iter().map(|s| s.name.as_str()).collect();
        assert_eq!(
            flat_names,
            vec!["LegacyNode", "count", "LegacyPair", "left"]
        );

        let incomplete = "fn \nclass \nstruct \nenum \n";
        let (incomplete_prog, _) = parser::parse(incomplete);
        let incomplete_symbols = collect_document_symbols(&incomplete_prog);
        for sym in flatten_symbols(&incomplete_symbols) {
            assert!(!sym.name.is_empty());
            assert!(sym.span.start <= sym.selection_span.start);
            assert!(sym.selection_span.end <= sym.span.end);
        }
    }

    #[test]
    fn collects_export_const_declarations_with_full_spans_and_selection_spans() {
        let source = "\
struct Vec2 {
    x: float
    y: float
}

export const PI: float = 3.14
export const ORIGIN = Vec2 { x: 1.0, y: 2.0 }
";
        let (program, diag) = parser::parse(source);
        assert!(
            !diag.has_errors(),
            "unexpected parse errors: {}",
            diag.format(source, "<test>")
        );

        let symbols = collect_document_symbols(&program);
        assert_valid_symbol_spans(source, &symbols);

        let pi_sym = symbols
            .iter()
            .find(|s| s.name == "PI")
            .expect("expected PI symbol");
        assert_eq!(pi_sym.kind, SymbolKind::Variable);
        assert!(
            pi_sym.detail.starts_with("export const "),
            "expected detail starting with 'export const ', got '{}'",
            pi_sym.detail
        );
        assert!(
            pi_sym.detail.contains("PI: float = 3.14"),
            "expected PI signature in detail, got '{}'",
            pi_sym.detail
        );
        assert_eq!(
            &source[pi_sym.span.start as usize..pi_sym.span.end as usize],
            "export const PI: float = 3.14"
        );
        assert_eq!(
            &source[pi_sym.selection_span.start as usize..pi_sym.selection_span.end as usize],
            "PI"
        );
        assert!(pi_sym.span.start < pi_sym.selection_span.start);
        assert!(pi_sym.selection_span.end < pi_sym.span.end);

        let origin_sym = symbols
            .iter()
            .find(|s| s.name == "ORIGIN")
            .expect("expected ORIGIN symbol");
        assert_eq!(origin_sym.kind, SymbolKind::Variable);
        assert!(
            origin_sym.detail.starts_with("export const "),
            "expected detail starting with 'export const ', got '{}'",
            origin_sym.detail
        );
        assert!(
            origin_sym.detail.contains("ORIGIN"),
            "expected ORIGIN in detail, got '{}'",
            origin_sym.detail
        );
        assert_eq!(
            &source[origin_sym.span.start as usize..origin_sym.span.end as usize],
            "export const ORIGIN = Vec2 { x: 1.0, y: 2.0 }"
        );
        assert_eq!(
            &source[origin_sym.selection_span.start as usize
                ..origin_sym.selection_span.end as usize],
            "ORIGIN"
        );
        assert!(origin_sym.span.start < origin_sym.selection_span.start);
        assert!(origin_sym.selection_span.end < origin_sym.span.end);
    }

    #[test]
    fn collects_weak_field_and_local_declarations_with_weak_details() {
        let source = "\
class TreeNode {
    weak parent: TreeNode? = none
    let weak prev: TreeNode?
    private const weak root: TreeNode? = none

    fn link(curr: TreeNode) {
        let weak p: TreeNode? = curr
        const weak q: TreeNode? = curr
        weak r: TreeNode? = curr
    }
}

let weak top_parent: TreeNode? = none
weak top_cursor: TreeNode? = none
";
        let (program, diag) = parser::parse(source);
        assert!(
            !diag.has_errors(),
            "unexpected parse errors: {}",
            diag.format(source, "<weak-symbols>")
        );

        let symbols = collect_document_symbols(&program);
        assert_valid_symbol_spans(source, &symbols);

        let tree_sym = symbols
            .iter()
            .find(|s| s.name == "TreeNode")
            .expect("expected TreeNode class symbol");
        assert_eq!(tree_sym.children.len(), 4);
        assert_eq!(tree_sym.children[0].name, "parent");
        assert_eq!(tree_sym.children[0].kind, SymbolKind::Field);
        assert_eq!(tree_sym.children[0].detail, "weak parent: TreeNode? = none");
        assert_eq!(tree_sym.children[1].name, "prev");
        assert_eq!(tree_sym.children[1].detail, "weak prev: TreeNode?");
        assert_eq!(tree_sym.children[2].name, "root");
        assert_eq!(
            tree_sym.children[2].detail,
            "const weak root: TreeNode? = none"
        );

        let top_parent = symbols
            .iter()
            .find(|s| s.name == "top_parent")
            .expect("expected top_parent variable symbol");
        assert_eq!(top_parent.kind, SymbolKind::Variable);
        assert_eq!(top_parent.detail, "let weak top_parent: TreeNode? = none");

        let top_cursor = symbols
            .iter()
            .find(|s| s.name == "top_cursor")
            .expect("expected top_cursor variable symbol");
        assert_eq!(top_cursor.kind, SymbolKind::Variable);
        assert_eq!(top_cursor.detail, "let weak top_cursor: TreeNode? = none");

        let method_body = match &program.decls[0] {
            ast::TopLevelDecl::Class(cls) => match &cls.members[3] {
                ast::ClassMember::Method(m) => &m.body,
                other => panic!("expected Method, got {:?}", other),
            },
            other => panic!("expected Class, got {:?}", other),
        };
        let local_symbols = collect_block_var_symbols(method_body);
        assert_valid_symbol_spans(source, &local_symbols);
        let local_details: Vec<(&str, &str)> = local_symbols
            .iter()
            .map(|s| (s.name.as_str(), s.detail.as_str()))
            .collect();
        assert_eq!(
            local_details,
            vec![
                ("p", "let weak p: TreeNode? = curr"),
                ("q", "const weak q: TreeNode? = curr"),
                ("r", "let weak r: TreeNode? = curr"),
            ]
        );
    }
}
