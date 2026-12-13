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

#[derive(Debug, Clone)]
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
                symbols.push(SymbolNode {
                    name: var_decl.name.node.clone(),
                    detail: pretty::var_decl_signature(var_decl),
                    kind: SymbolKind::Variable,
                    span: var_decl.span,
                    selection_span: var_decl.name.span,
                    children: Vec::new(),
                });
            }
            ast::TopLevelDecl::Function(function) => {
                symbols.push(SymbolNode {
                    name: function.name.node.clone(),
                    detail: pretty::function_signature(function),
                    kind: SymbolKind::Function,
                    span: function.span,
                    selection_span: function.name.span,
                    children: Vec::new(),
                });
            }
            ast::TopLevelDecl::Iterator(iterator) => {
                symbols.push(SymbolNode {
                    name: iterator.name.node.clone(),
                    detail: pretty::iterator_signature(iterator),
                    kind: SymbolKind::Iterator,
                    span: iterator.span,
                    selection_span: iterator.name.span,
                    children: Vec::new(),
                });
            }
            ast::TopLevelDecl::Extern(extern_decl) => {
                symbols.push(SymbolNode {
                    name: extern_decl.name.node.clone(),
                    detail: pretty::extern_signature(extern_decl),
                    kind: SymbolKind::Extern,
                    span: extern_decl.span,
                    selection_span: extern_decl.name.span,
                    children: Vec::new(),
                });
            }
            ast::TopLevelDecl::Class(class_decl) => {
                symbols.push(SymbolNode {
                    name: class_decl.name.node.clone(),
                    detail: format!("def class {}", class_decl.name.node),
                    kind: SymbolKind::Class,
                    span: class_decl.span,
                    selection_span: class_decl.name.span,
                    children: collect_class_members(&class_decl.members),
                });
            }
            ast::TopLevelDecl::Structure(structure_decl) => {
                symbols.push(SymbolNode {
                    name: structure_decl.name.node.clone(),
                    detail: format!("def structure {}", structure_decl.name.node),
                    kind: SymbolKind::Structure,
                    span: structure_decl.span,
                    selection_span: structure_decl.name.span,
                    children: collect_structure_members(&structure_decl.members),
                });
            }
            ast::TopLevelDecl::Enum(enum_decl) => {
                symbols.push(SymbolNode {
                    name: enum_decl.name.node.clone(),
                    detail: format!("enum {}", enum_decl.name.node),
                    kind: SymbolKind::Enum,
                    span: enum_decl.span,
                    selection_span: enum_decl.name.span,
                    children: collect_enum_variants(&enum_decl.variants),
                });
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
            symbols.push(SymbolNode {
                name,
                detail: "import".to_string(),
                kind: SymbolKind::Import,
                span: import_decl.span,
                selection_span: span,
                children: Vec::new(),
            });
        }
        ast::ImportItems::Names(names) => {
            for name in names {
                symbols.push(SymbolNode {
                    name: name.node.clone(),
                    detail: "from import".to_string(),
                    kind: SymbolKind::Import,
                    span: import_decl.span,
                    selection_span: name.span,
                    children: Vec::new(),
                });
            }
            if let Some(alias) = &import_decl.alias {
                symbols.push(SymbolNode {
                    name: alias.node.clone(),
                    detail: "import alias".to_string(),
                    kind: SymbolKind::Import,
                    span: import_decl.span,
                    selection_span: alias.span,
                    children: Vec::new(),
                });
            }
        }
        ast::ImportItems::Wildcard => {
            if let Some(alias) = &import_decl.alias {
                symbols.push(SymbolNode {
                    name: alias.node.clone(),
                    detail: "import alias".to_string(),
                    kind: SymbolKind::Import,
                    span: import_decl.span,
                    selection_span: alias.span,
                    children: Vec::new(),
                });
            }
        }
    }
}

fn collect_class_members(members: &[ast::ClassMember]) -> Vec<SymbolNode> {
    let mut nodes = Vec::new();
    for member in members {
        match member {
            ast::ClassMember::Field(field) => nodes.push(SymbolNode {
                name: field.name.node.clone(),
                detail: pretty::field_signature(field),
                kind: SymbolKind::Field,
                span: field.span,
                selection_span: field.name.span,
                children: Vec::new(),
            }),
            ast::ClassMember::Method(function) => nodes.push(SymbolNode {
                name: function.name.node.clone(),
                detail: pretty::function_signature(function),
                kind: SymbolKind::Method,
                span: function.span,
                selection_span: function.name.span,
                children: Vec::new(),
            }),
        }
    }
    nodes
}

fn collect_structure_members(members: &[ast::StructureMember]) -> Vec<SymbolNode> {
    let mut nodes = Vec::new();
    for member in members {
        match member {
            ast::StructureMember::Field(field) => nodes.push(SymbolNode {
                name: field.name.node.clone(),
                detail: pretty::field_signature(field),
                kind: SymbolKind::Field,
                span: field.span,
                selection_span: field.name.span,
                children: Vec::new(),
            }),
            ast::StructureMember::Method(function) => nodes.push(SymbolNode {
                name: function.name.node.clone(),
                detail: pretty::function_signature(function),
                kind: SymbolKind::Method,
                span: function.span,
                selection_span: function.name.span,
                children: Vec::new(),
            }),
        }
    }
    nodes
}

fn collect_enum_variants(variants: &[ast::EnumVariant]) -> Vec<SymbolNode> {
    variants
        .iter()
        .map(|variant| SymbolNode {
            name: variant.name.node.clone(),
            detail: pretty::enum_variant_signature(variant),
            kind: SymbolKind::EnumMember,
            span: variant.span,
            selection_span: variant.name.span,
            children: Vec::new(),
        })
        .collect()
}
