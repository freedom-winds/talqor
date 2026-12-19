use std::fs;
use std::path::{Path, PathBuf};
use std::process;

use talqor::ast;

use crate::pretty;
use crate::tooling;

pub fn cmd_doc(args: &[String]) {
    let mut output_dir = PathBuf::from("target/talqor-docs");
    let mut inputs = Vec::<PathBuf>::new();

    let mut index = 0usize;
    while index < args.len() {
        match args[index].as_str() {
            "-o" | "--output" => {
                index += 1;
                if index >= args.len() {
                    eprintln!("doc error: missing path after {}", args[index - 1]);
                    process::exit(1);
                }
                output_dir = PathBuf::from(&args[index]);
            }
            other => inputs.push(PathBuf::from(other)),
        }
        index += 1;
    }

    let files = match tooling::collect_doc_files(&inputs) {
        Ok(files) => files,
        Err(e) => {
            eprintln!("doc error: {}", e);
            process::exit(1);
        }
    };

    if files.is_empty() {
        eprintln!("doc error: no Talqor source files found");
        process::exit(1);
    }

    if let Err(e) = fs::create_dir_all(&output_dir) {
        eprintln!(
            "doc error: cannot create output directory '{}': {}",
            output_dir.display(),
            e
        );
        process::exit(1);
    }

    let mut generated = 0usize;
    for path in files {
        let parsed = match tooling::parse_file(&path) {
            Ok(parsed) => parsed,
            Err(e) => {
                eprint!("{}", e);
                process::exit(1);
            }
        };

        let relative = output_relative_path(&path);
        let output_path = output_dir.join(relative).with_extension("md");
        if let Some(parent) = output_path.parent() {
            if let Err(e) = fs::create_dir_all(parent) {
                eprintln!("doc error: cannot create '{}': {}", parent.display(), e);
                process::exit(1);
            }
        }

        let markdown = render_module_doc(&parsed.path, &parsed.program);
        if let Err(e) = fs::write(&output_path, markdown) {
            eprintln!("doc error: cannot write '{}': {}", output_path.display(), e);
            process::exit(1);
        }

        println!(
            "generated: {}",
            tooling::relative_display_path(&output_path)
        );
        generated += 1;
    }

    println!("doc: generated {} module document(s)", generated);
}

fn output_relative_path(path: &Path) -> PathBuf {
    let cwd = std::env::current_dir().ok();
    if let Some(cwd) = cwd {
        if let Ok(relative) = path.strip_prefix(&cwd) {
            return relative.to_path_buf();
        }
    }
    if path.is_relative() {
        return path.to_path_buf();
    }
    path.file_name()
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("module.tq"))
}

fn render_module_doc(path: &Path, program: &ast::Program) -> String {
    let module_name = path
        .file_stem()
        .and_then(|stem| stem.to_str())
        .unwrap_or("module");

    let mut imports = Vec::new();
    let mut exports = Vec::new();
    let mut globals = Vec::new();
    let mut functions = Vec::new();
    let mut iterators = Vec::new();
    let mut externs = Vec::new();
    let mut classes = Vec::new();
    let mut structures = Vec::new();
    let mut enums = Vec::new();

    for decl in &program.decls {
        match decl {
            ast::TopLevelDecl::Import(import_decl) => imports.push(format_import(import_decl)),
            ast::TopLevelDecl::Export(export_decl) => {
                for name in &export_decl.names {
                    if !exports.contains(&name.node) {
                        exports.push(name.node.clone());
                    }
                }
            }
            ast::TopLevelDecl::VarDecl(var_decl) => {
                if var_decl.is_exported && !exports.contains(&var_decl.name.node) {
                    exports.push(var_decl.name.node.clone());
                }
                globals.push(pretty::var_decl_signature(var_decl));
            }
            ast::TopLevelDecl::Function(function) => {
                functions.push(pretty::function_signature(function))
            }
            ast::TopLevelDecl::Iterator(iterator) => {
                iterators.push(pretty::iterator_signature(iterator))
            }
            ast::TopLevelDecl::Extern(extern_decl) => {
                externs.push(pretty::extern_signature(extern_decl))
            }
            ast::TopLevelDecl::Class(class_decl) => classes.push(render_class_doc(class_decl)),
            ast::TopLevelDecl::Structure(structure_decl) => {
                structures.push(render_structure_doc(structure_decl))
            }
            ast::TopLevelDecl::Enum(enum_decl) => enums.push(render_enum_doc(enum_decl)),
            ast::TopLevelDecl::Stmt(_) => {}
        }
    }

    let mut out = String::new();
    out.push_str(&format!("# Module `{}`\n\n", module_name));
    out.push_str(&format!(
        "Source: `{}`\n",
        tooling::relative_display_path(path)
    ));

    if !exports.is_empty() {
        out.push_str("\n## Exports\n\n");
        for export in exports {
            out.push_str(&format!("- `{}`\n", export));
        }
    }

    if !imports.is_empty() {
        out.push_str("\n## Imports\n\n");
        for import in imports {
            out.push_str(&format!("- `{}`\n", import));
        }
    }

    if !globals.is_empty() {
        out.push_str("\n## Globals\n\n");
        for global in globals {
            out.push_str(&format!("- `{}`\n", global));
        }
    }

    if !functions.is_empty() {
        out.push_str("\n## Functions\n\n");
        for function in functions {
            out.push_str(&format!("### `{}`\n\n", function));
        }
    }

    if !iterators.is_empty() {
        out.push_str("\n## Iterators\n\n");
        for iterator in iterators {
            out.push_str(&format!("### `{}`\n\n", iterator));
        }
    }

    if !externs.is_empty() {
        out.push_str("\n## Externs\n\n");
        for extern_decl in externs {
            out.push_str(&format!("- `{}`\n", extern_decl));
        }
    }

    if !classes.is_empty() {
        out.push_str("\n## Classes\n\n");
        for class_doc in classes {
            out.push_str(&class_doc);
        }
    }

    if !structures.is_empty() {
        out.push_str("\n## Structures\n\n");
        for structure_doc in structures {
            out.push_str(&structure_doc);
        }
    }

    if !enums.is_empty() {
        out.push_str("\n## Enums\n\n");
        for enum_doc in enums {
            out.push_str(&enum_doc);
        }
    }

    out
}

fn format_import(import_decl: &ast::ImportDecl) -> String {
    let module_path = import_decl
        .module_path
        .iter()
        .map(|segment| segment.node.as_str())
        .collect::<Vec<_>>()
        .join(".");

    match &import_decl.items {
        ast::ImportItems::Module => {
            if let Some(alias) = &import_decl.alias {
                format!("import {} as {}", module_path, alias.node)
            } else {
                format!("import {}", module_path)
            }
        }
        ast::ImportItems::Names(names) => {
            let items = names
                .iter()
                .map(|name| name.node.as_str())
                .collect::<Vec<_>>()
                .join(", ");
            format_from_import(&module_path, import_decl.mode, &items, import_decl.alias.as_ref())
        }
        ast::ImportItems::Wildcard => {
            format_from_import(&module_path, import_decl.mode, "*", import_decl.alias.as_ref())
        }
    }
}

fn format_from_import(
    module_path: &str,
    mode: Option<ast::ImportMode>,
    items: &str,
    alias: Option<&ast::Spanned<String>>,
) -> String {
    let mut out = format!("from {}", module_path);
    if let Some(mode) = mode {
        out.push(' ');
        out.push_str(match mode {
            ast::ImportMode::Strict => "strict",
            ast::ImportMode::Loose => "loose",
        });
    }
    out.push_str(" import ");
    out.push_str(items);
    if let Some(alias) = alias {
        out.push_str(" as ");
        out.push_str(&alias.node);
    }
    out
}

fn render_class_doc(class_decl: &ast::ClassDecl) -> String {
    let mut out = String::new();
    out.push_str(&format!("### `{}`\n\n", class_decl.name.node));
    out.push_str("```talqor\n");
    if let Some(ref sup) = class_decl.super_class {
        out.push_str(&format!("class {} : {}\n", class_decl.name.node, sup.node));
    } else {
        out.push_str(&format!("class {}\n", class_decl.name.node));
    }
    out.push_str("```\n\n");

    let mut fields = Vec::new();
    let mut methods = Vec::new();
    for member in &class_decl.members {
        match member {
            ast::ClassMember::Field(field) => fields.push(pretty::field_signature(field)),
            ast::ClassMember::Method(method) => methods.push(pretty::function_signature(method)),
        }
    }

    if !fields.is_empty() {
        out.push_str("Fields:\n");
        for field in fields {
            out.push_str(&format!("- `{}`\n", field));
        }
        out.push('\n');
    }

    if !methods.is_empty() {
        out.push_str("Methods:\n");
        for method in methods {
            out.push_str(&format!("- `{}`\n", method));
        }
        out.push('\n');
    }

    out
}

fn render_structure_doc(structure_decl: &ast::StructureDecl) -> String {
    let mut out = String::new();
    out.push_str(&format!("### `{}`\n\n", structure_decl.name.node));
    out.push_str("```talqor\n");
    out.push_str(&format!("struct {}\n", structure_decl.name.node));
    out.push_str("```\n\n");

    let mut fields = Vec::new();
    let mut methods = Vec::new();
    for member in &structure_decl.members {
        match member {
            ast::StructureMember::Field(field) => fields.push(pretty::field_signature(field)),
            ast::StructureMember::Method(method) => {
                methods.push(pretty::function_signature(method))
            }
        }
    }

    if !fields.is_empty() {
        out.push_str("Fields:\n");
        for field in fields {
            out.push_str(&format!("- `{}`\n", field));
        }
        out.push('\n');
    }

    if !methods.is_empty() {
        out.push_str("Methods:\n");
        for method in methods {
            out.push_str(&format!("- `{}`\n", method));
        }
        out.push('\n');
    }

    out
}

fn render_enum_doc(enum_decl: &ast::EnumDecl) -> String {
    let mut out = String::new();
    out.push_str(&format!("### `{}`\n\n", enum_decl.name.node));
    out.push_str("```talqor\n");
    out.push_str(&format!("enum {}\n", enum_decl.name.node));
    out.push_str("```\n\n");

    if !enum_decl.variants.is_empty() {
        out.push_str("Variants:\n");
        for variant in &enum_decl.variants {
            out.push_str(&format!("- `{}`\n", pretty::enum_variant_signature(variant)));
        }
        out.push('\n');
    }

    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use talqor::parser;

    #[test]
    fn renders_v1_8_module_markdown_with_canonical_blocks() {
        let source = "\
export Activation, Vec2, Layer, forward
export Layer

import math as m
from tensor.ops strict import dot, matmul
from prelude loose import * as pre

const EPS = 0.0001
let global_cache: list[float]? = none

extern \"C\" fn c_exp(x: float) -> float

iter batches(total: int, size: int) {
    yield size
}

enum Activation {
    Relu,
    Gelu = 2,
    Linear,
}

struct Vec2 {
    x: float,
    y = 0.0,

    fn length_sq() -> float {
        return self.x * self.x + self.y * self.y
    }
}

class Layer {
    weights: list[float]
    steps = 0
    next: Layer? = none

    fn _init(weights: list[float], next: Layer? = none) {
        self.weights = weights
        self.next = next
    }

    fn step_once() {
        self.steps += 1
    }
}

fn forward(xs: list[float], layer: Layer?) -> list[float] {
    return xs
}

fn scale_factor(k: int) {
    return k * 2
}
";
        let (program, diag) = parser::parse(source);
        assert!(
            !diag.has_errors(),
            "unexpected parse errors: {}",
            diag.format(source, "<test>")
        );

        let markdown = render_module_doc(Path::new("neural.tq"), &program);

        assert!(markdown.starts_with("# Module `neural`\n\nSource: `neural.tq`\n"));
        assert!(!markdown.contains("def class"));
        assert!(!markdown.contains("def structure"));

        assert!(markdown.contains(
            "## Exports\n\n- `Activation`\n- `Vec2`\n- `Layer`\n- `forward`\n"
        ));
        assert_eq!(
            markdown.matches("- `Layer`\n").count(),
            1,
            "duplicate export names should be deduplicated"
        );

        assert!(markdown.contains(
            "## Imports\n\n- `import math as m`\n- `from tensor.ops strict import dot, matmul`\n- `from prelude loose import * as pre`\n"
        ));

        assert!(markdown.contains("## Globals\n\n"));
        assert!(markdown.contains("EPS = 0.0001`"));
        assert!(markdown.contains("global_cache: list[float]? = none`"));

        assert!(markdown.contains("## Functions\n\n"));
        assert!(markdown.contains("forward(xs: list[float], layer: Layer?) -> list[float]`"));
        assert!(markdown.contains("scale_factor(k: int)`"));

        assert!(markdown.contains("## Iterators\n\n"));
        assert!(markdown.contains("batches(total: int, size: int)`"));

        assert!(markdown.contains("## Externs\n\n"));
        assert!(markdown.contains("c_exp(x: float) -> float`"));

        assert!(markdown.contains("## Classes\n\n### `Layer`\n\n```talqor\nclass Layer\n```\n\n"));
        assert!(markdown.contains("weights: list[float]`"));
        assert!(markdown.contains("steps = 0`"));
        assert!(markdown.contains("next: Layer? = none`"));
        assert!(markdown.contains("_init(weights: list[float], next: Layer? = none)`"));
        assert!(markdown.contains("step_once()`"));

        assert!(markdown.contains("## Structures\n\n### `Vec2`\n\n```talqor\nstruct Vec2\n```\n\n"));
        assert!(markdown.contains("x: float`"));
        assert!(markdown.contains("y = 0.0`"));
        assert!(markdown.contains("length_sq() -> float`"));

        assert!(markdown.contains(
            "## Enums\n\n### `Activation`\n\n```talqor\nenum Activation\n```\n\nVariants:\n- `Relu`\n- `Gelu = 2`\n- `Linear`\n"
        ));
    }

    #[test]
    fn omits_empty_sections_and_canonicalizes_legacy_declarations() {
        let source = "\
import util
def class LegacyBox {
    let count: Number.int64 = 0;
}
def structure LegacyPoint {
    let x: Number.float64 = 1.0;
}
";
        let (program, diag) = parser::parse(source);
        assert!(!diag.has_errors());

        let markdown = render_module_doc(Path::new("legacy.tq"), &program);
        assert!(markdown.contains("# Module `legacy`"));
        assert!(markdown.contains("## Imports\n\n- `import util`\n"));
        assert!(markdown.contains("```talqor\nclass LegacyBox\n```"));
        assert!(markdown.contains("```talqor\nstruct LegacyPoint\n```"));
        assert!(!markdown.contains("def class"));
        assert!(!markdown.contains("def structure"));
        assert!(!markdown.contains("## Exports"));
        assert!(!markdown.contains("## Functions"));
        assert!(!markdown.contains("## Externs"));
        assert!(!markdown.contains("## Enums"));
    }

    #[test]
    fn documents_inline_export_const_alongside_explicit_exports() {
        let source = "\
export const PI = 3.14
export const TAU: float = 2.0 * PI
const SOLAR_MASS = 4.0 * PI * PI
export SOLAR_MASS, PI
";
        let (program, diag) = parser::parse(source);
        assert!(
            !diag.has_errors(),
            "unexpected parse errors: {}",
            diag.format(source, "<export-const-doc>")
        );

        let markdown = render_module_doc(Path::new("constants.tq"), &program);
        assert!(markdown.contains(
            "## Exports\n\n- `PI`\n- `TAU`\n- `SOLAR_MASS`\n"
        ));
        assert_eq!(
            markdown.matches("- `PI`\n").count(),
            1,
            "inline exported const and explicit export should be deduplicated"
        );
        assert!(markdown.contains(
            "## Globals\n\n- `export const PI = 3.14`\n- `export const TAU: float = 2.0 * PI`\n- `const SOLAR_MASS = 4.0 * PI * PI`\n"
        ));
    }

    #[test]
    fn documents_weak_class_fields_with_canonical_signatures() {
        let source = "\
class TreeNode {
    id: int = 0
    weak parent: TreeNode?
    let weak prev: TreeNode? = none
    const weak root: TreeNode? = none
}
";
        let (program, diag) = parser::parse(source);
        assert!(
            !diag.has_errors(),
            "unexpected parse errors: {}",
            diag.format(source, "<weak-doc>")
        );

        let markdown = render_module_doc(Path::new("tree.tq"), &program);
        assert!(markdown.contains("### `TreeNode`"));
        assert!(markdown.contains("- `let id: int = 0`\n"));
        assert!(markdown.contains("- `weak parent: TreeNode?`\n"));
        assert!(markdown.contains("- `weak prev: TreeNode? = none`\n"));
        assert!(markdown.contains("- `const weak root: TreeNode? = none`\n"));
    }
}
