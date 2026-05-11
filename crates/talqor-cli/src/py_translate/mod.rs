use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{Cursor, Read};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use serde::Serialize;
use sha2::{Digest, Sha256};
use zip::ZipArchive;

use talqor_cli::package::{
    self, DependencyDetail, DependencySpec, PackageManifest, PackageSection,
};

const SCHEMA_VERSION: &str = "v16.translate.0";

#[derive(Debug, Clone)]
pub struct TranslateOptions {
    pub source: TranslateSource,
    pub package_name: Option<String>,
    pub version: Option<String>,
    pub add_to_project: bool,
    pub dry_run: bool,
    pub deps: DependencyMode,
}

#[derive(Debug, Clone)]
pub enum TranslateSource {
    LocalPath(PathBuf),
    Pypi(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DependencyMode {
    None,
    Stub,
    Translate,
}

#[derive(Debug, Clone)]
pub struct TranslationOutcome {
    pub report: TranslationReport,
    pub markdown: String,
    pub output_root: PathBuf,
    pub dry_run: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct TranslationReport {
    pub schema_version: String,
    pub source: String,
    pub python_package: String,
    pub python_version: String,
    pub files_seen: usize,
    pub files_translated: usize,
    pub functions_translated: usize,
    pub classes_translated: usize,
    pub stubs: usize,
    pub unsupported: Vec<UnsupportedFeature>,
    pub output_package: String,
    pub generated_modules: Vec<String>,
    pub dependencies: Vec<String>,
    pub source_url: Option<String>,
    pub sha256: Option<String>,
    pub dry_run: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct UnsupportedFeature {
    pub file: String,
    pub line: usize,
    pub feature: String,
    pub action: String,
}

#[derive(Debug, Clone)]
struct SourceFile {
    relative: PathBuf,
    contents: String,
}

#[derive(Debug, Clone)]
struct SourceBundle {
    source_label: String,
    package_name: String,
    version: String,
    files: Vec<SourceFile>,
    source_url: Option<String>,
    sha256: Option<String>,
}

#[derive(Debug, Clone)]
struct ModuleOutput {
    relative_output: PathBuf,
    source: String,
    functions: usize,
    classes: usize,
    stubs: usize,
    dependencies: Vec<String>,
    unsupported: Vec<UnsupportedFeature>,
}

#[derive(Debug, Clone)]
struct PackageModuleIndex {
    package_aliases: BTreeSet<String>,
    module_paths: BTreeSet<String>,
}

#[derive(Debug, Clone)]
struct FunctionDef {
    name: String,
    params: Vec<String>,
    body: Vec<(usize, String)>,
    line: usize,
}

#[derive(Debug, Clone)]
struct ClassDef {
    name: String,
    methods: Vec<FunctionDef>,
    line: usize,
}

#[derive(Debug, Clone)]
enum TopLevelItem {
    Import {
        module: String,
        line: usize,
    },
    Constant {
        name: String,
        expr: String,
        line: usize,
    },
    Unsupported {
        line: usize,
        kind: &'static str,
    },
    Function(FunctionDef),
    Class(ClassDef),
}

pub fn translate(options: TranslateOptions, cwd: &Path) -> Result<TranslationOutcome, String> {
    let bundle = match &options.source {
        TranslateSource::LocalPath(path) => {
            load_local_bundle(path, options.package_name.as_deref())?
        }
        TranslateSource::Pypi(name) => load_pypi_bundle(name, options.version.as_deref())?,
    };

    let output_package = options
        .package_name
        .clone()
        .unwrap_or_else(|| normalize_package_name(&bundle.package_name));
    let output_root = cwd.join("packages").join(&output_package);
    let module_index = PackageModuleIndex::new(&bundle, &output_package);
    let mut generated = Vec::<ModuleOutput>::new();
    let mut unsupported = Vec::<UnsupportedFeature>::new();
    let mut dependencies = BTreeSet::<String>::new();
    let mut files_translated = 0usize;
    let mut functions = 0usize;
    let mut classes = 0usize;
    let mut stubs = 0usize;

    for file in &bundle.files {
        let module = translate_source_file(file, options.deps, &module_index);
        files_translated += 1;
        functions += module.functions;
        classes += module.classes;
        stubs += module.stubs;
        unsupported.extend(module.unsupported.iter().cloned());
        dependencies.extend(module.dependencies.iter().cloned());
        generated.push(module);
    }

    if generated
        .iter()
        .all(|module| module.relative_output != Path::new("src/lib.tq"))
    {
        let exports = generated
            .iter()
            .filter_map(|module| {
                module
                    .relative_output
                    .file_stem()
                    .and_then(|stem| stem.to_str())
                    .filter(|stem| *stem != "lib")
                    .map(str::to_string)
            })
            .collect::<BTreeSet<_>>();
        let mut source = String::new();
        source.push_str("// Generated package entry for translated Python modules.\n");
        if !exports.is_empty() {
            source.push_str("// Import concrete submodules such as ");
            source.push_str(&output_package);
            source.push_str(".<module>.\n");
        }
        generated.push(ModuleOutput {
            relative_output: PathBuf::from("src/lib.tq"),
            source,
            functions: 0,
            classes: 0,
            stubs: 0,
            dependencies: Vec::new(),
            unsupported: Vec::new(),
        });
    }

    let report = TranslationReport {
        schema_version: SCHEMA_VERSION.to_string(),
        source: bundle.source_label.clone(),
        python_package: bundle.package_name.clone(),
        python_version: bundle.version.clone(),
        files_seen: bundle.files.len(),
        files_translated,
        functions_translated: functions,
        classes_translated: classes,
        stubs,
        unsupported,
        output_package: relative_display(cwd, &output_root),
        generated_modules: generated
            .iter()
            .map(|module| module.relative_output.to_string_lossy().replace('\\', "/"))
            .collect(),
        dependencies: dependencies.into_iter().collect(),
        source_url: bundle.source_url.clone(),
        sha256: bundle.sha256.clone(),
        dry_run: options.dry_run,
    };
    let markdown = render_markdown_report(&report);

    validate_generated_package(&output_root, &generated)?;

    if !options.dry_run {
        write_package(
            &output_root,
            &output_package,
            &bundle.version,
            &bundle,
            &generated,
            &report,
            &markdown,
        )?;
    }

    if options.add_to_project && !options.dry_run {
        add_path_dependency(cwd, &output_package, &bundle.version, &output_root)?;
    }

    Ok(TranslationOutcome {
        report,
        markdown,
        output_root,
        dry_run: options.dry_run,
    })
}

fn load_local_bundle(path: &Path, explicit_name: Option<&str>) -> Result<SourceBundle, String> {
    let root = fs::canonicalize(path).map_err(|error| {
        format!(
            "translate error: cannot read '{}': {}",
            path.display(),
            error
        )
    })?;
    if !root.is_dir() {
        return Err(format!(
            "translate error: local source '{}' is not a directory",
            root.display()
        ));
    }
    let package_root = discover_python_root(&root);
    let package_name = explicit_name
        .map(str::to_string)
        .or_else(|| {
            package_root
                .file_name()
                .and_then(|name| name.to_str())
                .map(str::to_string)
        })
        .unwrap_or_else(|| "translated_python".to_string());
    let mut files = Vec::new();
    collect_python_files(&package_root, &package_root, &mut files)?;
    files.sort_by(|left, right| left.relative.cmp(&right.relative));
    Ok(SourceBundle {
        source_label: "local".to_string(),
        package_name,
        version: "0.1.0+py".to_string(),
        files,
        source_url: None,
        sha256: None,
    })
}

fn discover_python_root(root: &Path) -> PathBuf {
    if root.join("__init__.py").exists() {
        return root.to_path_buf();
    }
    let mut package_dirs = Vec::new();
    if let Ok(entries) = fs::read_dir(root) {
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() && path.join("__init__.py").exists() {
                package_dirs.push(path);
            }
        }
    }
    if package_dirs.len() == 1 {
        package_dirs.remove(0)
    } else {
        root.to_path_buf()
    }
}

fn collect_python_files(
    root: &Path,
    current: &Path,
    out: &mut Vec<SourceFile>,
) -> Result<(), String> {
    for entry in fs::read_dir(current).map_err(|error| {
        format!(
            "translate error: cannot read '{}': {}",
            current.display(),
            error
        )
    })? {
        let entry = entry.map_err(|error| format!("translate error: {}", error))?;
        let path = entry.path();
        let name = entry.file_name().to_string_lossy().to_string();
        if entry
            .file_type()
            .map_err(|error| format!("translate error: {}", error))?
            .is_dir()
        {
            if ignored_dir(&name) {
                continue;
            }
            collect_python_files(root, &path, out)?;
            continue;
        }
        if path.extension().and_then(|ext| ext.to_str()) != Some("py") {
            continue;
        }
        if ignored_file(&name) {
            continue;
        }
        let relative = path
            .strip_prefix(root)
            .map_err(|error| format!("translate error: {}", error))?
            .to_path_buf();
        let contents = fs::read_to_string(&path).map_err(|error| {
            format!(
                "translate error: cannot read '{}': {}",
                path.display(),
                error
            )
        })?;
        out.push(SourceFile { relative, contents });
    }
    Ok(())
}

fn ignored_dir(name: &str) -> bool {
    matches!(
        name,
        "__pycache__"
            | ".git"
            | ".hg"
            | ".svn"
            | "build"
            | "dist"
            | ".venv"
            | "venv"
            | "env"
            | ".mypy_cache"
            | ".pytest_cache"
            | "tests"
            | "test"
    )
}

fn ignored_file(name: &str) -> bool {
    name.ends_with("_test.py") || name.starts_with("test_")
}

fn load_pypi_bundle(name: &str, requested_version: Option<&str>) -> Result<SourceBundle, String> {
    let metadata = fetch_pypi_metadata(name)?;
    let version = requested_version
        .map(str::to_string)
        .or_else(|| json_string_at(&metadata, &["info", "version"]))
        .ok_or_else(|| "translate error: PyPI metadata did not include a version".to_string())?;
    let releases = metadata
        .get("releases")
        .and_then(|value| value.get(&version))
        .and_then(|value| value.as_array())
        .ok_or_else(|| format!("translate error: PyPI release '{}' was not found", version))?;

    let wheel = releases
        .iter()
        .find(|item| {
            item.get("packagetype").and_then(|v| v.as_str()) == Some("bdist_wheel")
                && item
                    .get("filename")
                    .and_then(|v| v.as_str())
                    .is_some_and(|filename| filename.ends_with("py3-none-any.whl"))
        })
        .ok_or_else(|| {
            format!(
                "translate error: no pure Python py3-none-any wheel found for {} {}",
                name, version
            )
        })?;

    let url = wheel
        .get("url")
        .and_then(|value| value.as_str())
        .ok_or_else(|| "translate error: selected wheel did not include a URL".to_string())?
        .to_string();
    let expected_sha = wheel
        .get("digests")
        .and_then(|value| value.get("sha256"))
        .and_then(|value| value.as_str())
        .map(str::to_string);
    let bytes = download_url_bytes(&url)?;
    let actual_sha = sha256_hex(&bytes);
    if let Some(expected) = &expected_sha {
        if expected != &actual_sha {
            return Err(format!(
                "translate error: wheel hash mismatch for {} (expected {}, got {})",
                url, expected, actual_sha
            ));
        }
    }
    let files = read_wheel_python_files(&bytes, name)?;
    Ok(SourceBundle {
        source_label: "pypi".to_string(),
        package_name: normalize_package_name(name),
        version: format!("{}+py", version),
        files,
        source_url: Some(url),
        sha256: Some(actual_sha),
    })
}

fn fetch_pypi_metadata(name: &str) -> Result<serde_json::Value, String> {
    let url = format!("https://pypi.org/pypi/{}/json", name);
    let bytes = download_url_bytes(&url)?;
    serde_json::from_slice(&bytes)
        .map_err(|error| format!("translate error: cannot parse PyPI metadata: {}", error))
}

fn download_url_bytes(url: &str) -> Result<Vec<u8>, String> {
    let python = std::env::var("PYTHON").unwrap_or_else(|_| "python".to_string());
    let output = Command::new(&python)
        .arg("-c")
        .arg(
            "import sys, urllib.request; data=urllib.request.urlopen(sys.argv[1], timeout=30).read(); sys.stdout.buffer.write(data)",
        )
        .arg(url)
        .output()
        .map_err(|error| format!("translate error: cannot run {} for download: {}", python, error))?;
    if !output.status.success() {
        return Err(format!(
            "translate error: download failed for {}\n{}",
            url,
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    Ok(output.stdout)
}

fn read_wheel_python_files(bytes: &[u8], package_name: &str) -> Result<Vec<SourceFile>, String> {
    let mut archive = ZipArchive::new(Cursor::new(bytes))
        .map_err(|error| format!("translate error: cannot read wheel ZIP: {}", error))?;
    let normalized = package_name.replace('-', "_");
    let prefixes = [format!("{}/", normalized), format!("{}/", package_name)];
    let module_files = [format!("{}.py", normalized), format!("{}.py", package_name)];
    let mut files = Vec::new();
    for index in 0..archive.len() {
        let mut entry = archive
            .by_index(index)
            .map_err(|error| format!("translate error: cannot read wheel entry: {}", error))?;
        if !entry.is_file() {
            continue;
        }
        let name = entry.name().replace('\\', "/");
        if !name.ends_with(".py") || name.contains(".dist-info/") || name.contains(".data/") {
            continue;
        }
        let relative = if module_files.iter().any(|module_file| name == *module_file) {
            PathBuf::from("__init__.py")
        } else {
            let Some(prefix) = prefixes
                .iter()
                .find(|prefix| name.starts_with(prefix.as_str()))
            else {
                continue;
            };
            PathBuf::from(name.trim_start_matches(prefix))
        };
        if relative.as_os_str().is_empty() {
            continue;
        }
        let mut contents = String::new();
        entry
            .read_to_string(&mut contents)
            .map_err(|error| format!("translate error: cannot decode '{}': {}", name, error))?;
        files.push(SourceFile { relative, contents });
    }
    if files.is_empty() {
        return Err("translate error: pure wheel did not contain package .py files".to_string());
    }
    files.sort_by(|left, right| left.relative.cmp(&right.relative));
    Ok(files)
}

impl PackageModuleIndex {
    fn new(bundle: &SourceBundle, output_package: &str) -> Self {
        let mut package_aliases = BTreeSet::new();
        let aliases = [
            bundle.package_name.clone(),
            output_package.to_string(),
            normalize_package_name(&bundle.package_name),
            bundle.package_name.replace('-', "_"),
        ];
        for alias in aliases {
            let alias = alias.trim().to_string();
            if !alias.is_empty() {
                package_aliases.insert(alias);
            }
        }

        let module_paths = bundle
            .files
            .iter()
            .filter_map(|file| talqor_module_path_for_python(&file.relative))
            .collect::<BTreeSet<_>>();

        Self {
            package_aliases,
            module_paths,
        }
    }

    fn resolve_import(&self, raw_module: &str) -> Option<String> {
        let mut module = raw_module
            .trim()
            .trim_start_matches('.')
            .replace(['\\', '/'], ".");
        while module.contains("..") {
            module = module.replace("..", ".");
        }
        module = module.trim_matches('.').to_string();
        if module.is_empty() {
            return None;
        }

        for alias in &self.package_aliases {
            if module == *alias {
                module = "lib".to_string();
                break;
            }
            if let Some(rest) = module.strip_prefix(&format!("{}.", alias)) {
                module = rest.to_string();
                break;
            }
        }

        let sanitized = module
            .split('.')
            .filter(|segment| !segment.is_empty())
            .map(sanitize_file_stem)
            .collect::<Vec<_>>()
            .join(".");
        if sanitized.is_empty() {
            return None;
        }
        if self.module_paths.contains(&sanitized) {
            return Some(sanitized);
        }
        let init_module = format!("{}.lib", sanitized);
        if self.module_paths.contains(&init_module) {
            return Some(init_module);
        }
        None
    }
}

fn translate_source_file(
    file: &SourceFile,
    deps: DependencyMode,
    module_index: &PackageModuleIndex,
) -> ModuleOutput {
    let items = parse_python_items(&file.contents);
    let mut unsupported = Vec::<UnsupportedFeature>::new();
    let mut dependencies = Vec::<String>::new();
    let mut exports = Vec::<String>::new();
    let mut talqor_imports = BTreeSet::<String>::new();
    let current_module = talqor_module_path_for_python(&file.relative);
    let mut out = String::new();
    out.push_str(
        "// Generated by talqor translate. Review unsupported stubs before relying on behavior.\n",
    );
    out.push_str(&format!(
        "// Source: {}\n\n",
        file.relative.to_string_lossy().replace('\\', "/")
    ));

    let mut pending_constants = Vec::<(String, String)>::new();
    let mut functions = 0usize;
    let mut classes = 0usize;
    let mut stubs = 0usize;

    for item in items {
        match item {
            TopLevelItem::Import { module, line } => {
                dependencies.push(module.clone());
                match deps {
                    DependencyMode::None => {
                        unsupported.push(feature(&file.relative, line, "import", "ignored"))
                    }
                    DependencyMode::Stub => {
                        unsupported.push(feature(&file.relative, line, "import", "reported"));
                    }
                    DependencyMode::Translate => match module_index.resolve_import(&module) {
                        Some(import_path) if Some(&import_path) == current_module.as_ref() => {
                            unsupported.push(feature(
                                &file.relative,
                                line,
                                "self_import",
                                "ignored",
                            ));
                        }
                        Some(import_path) => {
                            talqor_imports.insert(import_path);
                        }
                        None => {
                            unsupported.push(feature(
                                &file.relative,
                                line,
                                "import_external",
                                "reported",
                            ));
                        }
                    },
                }
            }
            TopLevelItem::Constant { name, expr, line } => {
                let name = sanitize_ident(&name);
                if let Some(expr) = translate_expr(&expr) {
                    pending_constants.push((name, expr));
                } else {
                    unsupported.push(feature(&file.relative, line, "module_constant", "stub"));
                }
            }
            TopLevelItem::Unsupported { line, kind } => {
                unsupported.push(feature(&file.relative, line, kind, "reported"));
            }
            TopLevelItem::Function(function) => {
                let rendered = translate_function(&file.relative, &function, 0, &mut unsupported);
                if rendered.stub {
                    stubs += 1;
                }
                functions += 1;
                exports.push(rendered.name.clone());
                out.push_str(&rendered.source);
                out.push('\n');
            }
            TopLevelItem::Class(class) => {
                classes += 1;
                exports.push(sanitize_type_name(&class.name));
                let rendered = translate_class(&file.relative, &class, &mut unsupported);
                stubs += rendered.stubs;
                out.push_str(&rendered.source);
                out.push('\n');
            }
        }
    }

    let mut header = String::new();
    if !exports.is_empty() {
        header.push_str(&format!("export {};\n", exports.join(", ")));
    }
    for import_path in talqor_imports {
        header.push_str(&format!("import {};\n", import_path));
    }
    if !header.is_empty() {
        header.push('\n');
        out.insert_str(0, &header);
    }
    for (name, expr) in pending_constants {
        out.push_str(&format!("let {} = {};\n", name, expr));
    }

    let relative_output = output_path_for_python(&file.relative);
    ModuleOutput {
        relative_output,
        source: out,
        functions,
        classes,
        stubs,
        dependencies,
        unsupported,
    }
}

fn parse_python_items(source: &str) -> Vec<TopLevelItem> {
    let lines = source.lines().enumerate().collect::<Vec<_>>();
    let mut items = Vec::new();
    let mut index = 0usize;
    while index < lines.len() {
        let (line_no0, line) = lines[index];
        if indent_width(line) != 0 || stripped(line).is_empty() || stripped(line).starts_with('#') {
            index += 1;
            continue;
        }
        let text = stripped(line);
        if let Some(rest) = text.strip_prefix("import ") {
            let module = rest
                .split(',')
                .next()
                .unwrap_or(rest)
                .split_whitespace()
                .next()
                .unwrap_or(rest)
                .trim()
                .to_string();
            items.push(TopLevelItem::Import {
                module,
                line: line_no0 + 1,
            });
            index += 1;
            continue;
        }
        if let Some(rest) = text.strip_prefix("from ") {
            let (module_part, import_part) = rest
                .split_once(" import ")
                .map(|(module, imports)| (module.trim(), Some(imports.trim())))
                .unwrap_or_else(|| (rest.split_whitespace().next().unwrap_or(rest).trim(), None));
            let module = if module_part.chars().all(|ch| ch == '.') {
                import_part
                    .and_then(|imports| imports.split(',').next())
                    .and_then(|name| name.split_whitespace().next())
                    .unwrap_or(module_part)
                    .trim()
                    .to_string()
            } else {
                module_part.trim_start_matches('.').to_string()
            };
            items.push(TopLevelItem::Import {
                module,
                line: line_no0 + 1,
            });
            index += 1;
            continue;
        }
        if text.starts_with("def ") {
            let (function, next) = parse_function(&lines, index, 0);
            items.push(TopLevelItem::Function(function));
            index = next;
            continue;
        }
        if text.starts_with("class ") {
            let (class, next) = parse_class(&lines, index);
            items.push(TopLevelItem::Class(class));
            index = next;
            continue;
        }
        if let Some((name, expr)) = parse_assignment(text) {
            if looks_constant_name(name) {
                items.push(TopLevelItem::Constant {
                    name: name.to_string(),
                    expr: expr.to_string(),
                    line: line_no0 + 1,
                });
            } else {
                items.push(TopLevelItem::Unsupported {
                    line: line_no0 + 1,
                    kind: "module_assignment",
                });
            }
        } else {
            items.push(TopLevelItem::Unsupported {
                line: line_no0 + 1,
                kind: classify_unsupported(text),
            });
        }
        index += 1;
    }
    items
}

fn parse_function(
    lines: &[(usize, &str)],
    start: usize,
    base_indent: usize,
) -> (FunctionDef, usize) {
    let (line_no0, line) = lines[start];
    let text = stripped(line);
    let signature = text.strip_prefix("def ").unwrap_or(text);
    let name = signature
        .split('(')
        .next()
        .unwrap_or("translated_function")
        .trim()
        .to_string();
    let params_raw = signature
        .split_once('(')
        .and_then(|(_, rest)| rest.split_once(')'))
        .map(|(params, _)| params)
        .unwrap_or("");
    let params = params_raw
        .split(',')
        .map(str::trim)
        .filter(|param| !param.is_empty())
        .filter_map(|param| param.split(['=', ':']).next())
        .map(str::trim)
        .filter(|param| *param != "self" && !param.starts_with('*'))
        .map(str::to_string)
        .collect::<Vec<_>>();
    let mut body = Vec::new();
    let mut index = start + 1;
    while index < lines.len() {
        let (body_no0, body_line) = lines[index];
        let indent = indent_width(body_line);
        if !stripped(body_line).is_empty() && indent <= base_indent {
            break;
        }
        if indent > base_indent {
            body.push((body_no0 + 1, body_line.to_string()));
        }
        index += 1;
    }
    (
        FunctionDef {
            name,
            params,
            body,
            line: line_no0 + 1,
        },
        index,
    )
}

fn parse_class(lines: &[(usize, &str)], start: usize) -> (ClassDef, usize) {
    let (line_no0, line) = lines[start];
    let text = stripped(line);
    let name = text
        .strip_prefix("class ")
        .unwrap_or(text)
        .split(['(', ':'])
        .next()
        .unwrap_or("TranslatedClass")
        .trim()
        .to_string();
    let mut methods = Vec::new();
    let mut index = start + 1;
    while index < lines.len() {
        let (_, current) = lines[index];
        let indent = indent_width(current);
        if !stripped(current).is_empty() && indent == 0 {
            break;
        }
        if indent > 0 && stripped(current).starts_with("def ") {
            let (method, next) = parse_function(lines, index, indent);
            methods.push(method);
            index = next;
            continue;
        }
        index += 1;
    }
    (
        ClassDef {
            name,
            methods,
            line: line_no0 + 1,
        },
        index,
    )
}

struct RenderedFunction {
    name: String,
    source: String,
    stub: bool,
}

struct RenderedClass {
    source: String,
    stubs: usize,
}

fn translate_class(
    relative: &Path,
    class: &ClassDef,
    unsupported: &mut Vec<UnsupportedFeature>,
) -> RenderedClass {
    let class_name = sanitize_type_name(&class.name);
    let mut source = String::new();
    source.push_str(&format!("def class {} {{\n", class_name));
    let mut stubs = 0usize;
    if class.methods.is_empty() {
        unsupported.push(feature(relative, class.line, "empty_class", "stub"));
        source.push_str("    def func _init() {\n    }\n");
        stubs += 1;
    }
    for method in &class.methods {
        let rendered = translate_function(relative, method, 4, unsupported);
        if rendered.stub {
            stubs += 1;
        }
        source.push_str(&rendered.source);
    }
    source.push_str("}\n");
    RenderedClass { source, stubs }
}

fn translate_function(
    relative: &Path,
    function: &FunctionDef,
    indent: usize,
    unsupported: &mut Vec<UnsupportedFeature>,
) -> RenderedFunction {
    let mut body_lines = Vec::<String>::new();
    let mut body_supported = true;
    let return_ty = infer_return_type(function);
    let name = if function.name == "__init__" {
        "_init".to_string()
    } else {
        sanitize_ident(&function.name)
    };
    let prefix = " ".repeat(indent);
    let param_text = function
        .params
        .iter()
        .map(|param| format!("{}: Number.int64", sanitize_ident(param)))
        .collect::<Vec<_>>()
        .join(", ");
    let return_suffix = if return_ty == "Void" {
        String::new()
    } else {
        format!(" -> {}", return_ty)
    };

    for (line, raw) in &function.body {
        let text = stripped(raw);
        if text.is_empty() || text.starts_with('#') || text == "pass" {
            continue;
        }
        if let Some(expr) = text.strip_prefix("return ") {
            if let Some(expr) = translate_expr(expr.trim_end_matches(';')) {
                body_lines.push(format!("{}    return {};", prefix, expr));
            } else {
                body_supported = false;
                unsupported.push(feature(relative, *line, "return_expression", "stub"));
            }
            continue;
        }
        if let Some((name, expr)) = parse_assignment(text) {
            if let Some(expr) = translate_expr(expr) {
                body_lines.push(format!(
                    "{}    let {} = {};",
                    prefix,
                    sanitize_ident(name),
                    expr
                ));
            } else {
                body_supported = false;
                unsupported.push(feature(relative, *line, "assignment_expression", "stub"));
            }
            continue;
        }
        body_supported = false;
        unsupported.push(feature(relative, *line, classify_unsupported(text), "stub"));
    }

    if body_lines.is_empty() && return_ty != "Void" {
        body_supported = false;
        unsupported.push(feature(relative, function.line, "empty_function", "stub"));
    }

    let mut source = String::new();
    source.push_str(&format!(
        "{}def func {}({}){} {{\n",
        prefix, name, param_text, return_suffix
    ));
    if body_supported {
        for line in body_lines {
            source.push_str(&line);
            source.push('\n');
        }
        if return_ty == "Void" {
            source.push_str(&format!("{}    return;\n", prefix));
        }
    } else {
        source.push_str(&format!("{}    // Unsupported Python body stub.\n", prefix));
        if return_ty != "Void" {
            source.push_str(&format!(
                "{}    return {};\n",
                prefix,
                default_value(return_ty)
            ));
        }
    }
    source.push_str(&format!("{}}}\n", prefix));
    RenderedFunction {
        name,
        source,
        stub: !body_supported,
    }
}

fn infer_return_type(function: &FunctionDef) -> &'static str {
    for (_, raw) in &function.body {
        let text = stripped(raw);
        let Some(expr) = text.strip_prefix("return ") else {
            continue;
        };
        let expr = expr.trim();
        if is_string_literal(expr) {
            return "Character.string";
        }
        if matches!(expr, "True" | "False" | "true" | "false") {
            return "Const.bool";
        }
        if expr.contains('.') && expr.chars().any(|ch| ch.is_ascii_digit()) {
            return "Number.float64";
        }
        return "Number.int64";
    }
    "Void"
}

fn default_value(ty: &str) -> &'static str {
    match ty {
        "Character.string" => "\"\"",
        "Const.bool" => "false",
        "Number.float64" => "0.0",
        _ => "0",
    }
}

fn translate_expr(expr: &str) -> Option<String> {
    let expr = expr.trim().trim_end_matches(';');
    if expr.is_empty() {
        return None;
    }
    if is_string_literal(expr) {
        return decode_python_string(expr).map(|text| quote_talqor_string(&text));
    }
    if matches!(expr, "True" | "False") {
        return Some(expr.to_ascii_lowercase());
    }
    if expr == "None" {
        return Some("none".to_string());
    }
    if expr.chars().all(|ch| {
        ch.is_ascii_alphanumeric()
            || matches!(
                ch,
                '_' | ' '
                    | '\t'
                    | '+'
                    | '-'
                    | '*'
                    | '/'
                    | '%'
                    | '('
                    | ')'
                    | '<'
                    | '>'
                    | '='
                    | '!'
                    | '.'
                    | ','
                    | '&'
                    | '|'
            )
    }) && !expr.contains("//")
        && !expr.contains("**")
        && !expr.contains("lambda")
        && !expr.contains("[")
        && !expr.contains("{")
    {
        let mut out = expr.to_string();
        out = replace_word(&out, "True", "true");
        out = replace_word(&out, "False", "false");
        out = replace_word(&out, "None", "none");
        return Some(out);
    }
    None
}

fn parse_assignment(text: &str) -> Option<(&str, &str)> {
    if text.contains("==") || text.contains(">=") || text.contains("<=") || text.contains("!=") {
        return None;
    }
    let (name, expr) = text.split_once('=')?;
    let name = name.trim();
    if name.is_empty() || name.contains(' ') || name.contains('.') || name.contains('[') {
        return None;
    }
    Some((name, expr.trim()))
}

fn classify_unsupported(text: &str) -> &'static str {
    if text.starts_with('@') {
        "decorator"
    } else if text.contains("yield") {
        "yield"
    } else if text.contains("await") || text.contains("async ") {
        "async"
    } else if text.starts_with("for ") {
        "for_loop"
    } else if text.starts_with("while ") {
        "while_loop"
    } else if text.starts_with("if ") || text.starts_with("elif ") || text == "else:" {
        "branch"
    } else if text.contains("lambda") {
        "lambda"
    } else if text.contains("getattr") || text.contains("setattr") {
        "reflection"
    } else {
        "statement"
    }
}

fn output_path_for_python(relative: &Path) -> PathBuf {
    if relative == Path::new("__init__.py") {
        return PathBuf::from("src/lib.tq");
    }
    let mut out = PathBuf::from("src");
    for component in relative.components() {
        let part = component.as_os_str().to_string_lossy();
        if part == "__init__.py" {
            out.push("lib.tq");
        } else if let Some(stem) = part.strip_suffix(".py") {
            out.push(format!("{}.tq", sanitize_file_stem(stem)));
        } else {
            out.push(sanitize_file_stem(&part));
        }
    }
    out
}

fn talqor_module_path_for_python(relative: &Path) -> Option<String> {
    let output = output_path_for_python(relative);
    let path = output.strip_prefix("src").ok()?;
    let mut segments = Vec::new();
    for component in path.components() {
        let part = component.as_os_str().to_string_lossy();
        if let Some(stem) = part.strip_suffix(".tq") {
            segments.push(stem.to_string());
        } else {
            segments.push(part.to_string());
        }
    }
    if segments.is_empty() {
        None
    } else {
        Some(segments.join("."))
    }
}

fn write_package(
    output_root: &Path,
    package_name: &str,
    version: &str,
    bundle: &SourceBundle,
    modules: &[ModuleOutput],
    report: &TranslationReport,
    markdown: &str,
) -> Result<(), String> {
    fs::create_dir_all(output_root.join("src"))
        .map_err(|error| format!("translate error: cannot create output package: {}", error))?;
    let manifest = PackageManifest {
        package: PackageSection {
            name: package_name.to_string(),
            version: version.to_string(),
            entry: "src/lib.tq".to_string(),
            edition: String::new(),
            description: format!(
                "Translated from {} package {} {}",
                bundle.source_label, bundle.package_name, bundle.version
            ),
            authors: Vec::new(),
            license: String::new(),
            publish: false,
        },
        dependencies: BTreeMap::new(),
        registries: BTreeMap::new(),
    };
    manifest
        .write_to(&output_root.join(package::MANIFEST_FILE_NAME))
        .map_err(|error| format!("translate error: cannot write manifest: {}", error))?;
    for module in modules {
        let path = output_root.join(&module.relative_output);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).map_err(|error| {
                format!(
                    "translate error: cannot create '{}': {}",
                    parent.display(),
                    error
                )
            })?;
        }
        fs::write(&path, &module.source).map_err(|error| {
            format!(
                "translate error: cannot write '{}': {}",
                path.display(),
                error
            )
        })?;
    }
    let json = serde_json::to_string_pretty(report)
        .map_err(|error| format!("translate error: cannot encode report: {}", error))?;
    fs::write(output_root.join("talqor.translate.json"), json)
        .map_err(|error| format!("translate error: cannot write report JSON: {}", error))?;
    fs::write(output_root.join("TRANSLATION.md"), markdown)
        .map_err(|error| format!("translate error: cannot write report Markdown: {}", error))?;
    Ok(())
}

fn validate_generated_package(output_root: &Path, modules: &[ModuleOutput]) -> Result<(), String> {
    let validation_root = temp_dir("validate");
    for module in modules {
        let path = validation_root.join(&module.relative_output);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).map_err(|error| {
                format!(
                    "translate error: cannot create validation dir '{}': {}",
                    parent.display(),
                    error
                )
            })?;
        }
        fs::write(&path, &module.source).map_err(|error| {
            format!(
                "translate error: cannot write validation module '{}': {}",
                path.display(),
                error
            )
        })?;
    }

    let result = validate_generated_modules(output_root, &validation_root, modules);
    let _ = fs::remove_dir_all(&validation_root);
    result
}

fn validate_generated_modules(
    output_root: &Path,
    validation_root: &Path,
    modules: &[ModuleOutput],
) -> Result<(), String> {
    let src_root = validation_root.join("src");
    for module in modules {
        let path = output_root.join(&module.relative_output);
        let file_name = path.display().to_string();
        let (program, diag) = talqor::parser::parse(&module.source);
        if diag.has_errors() {
            return Err(diag.format(&module.source, &file_name));
        }
        talqor::hir::HirLowering::new_with_module_resolution_context(
            talqor::hir::ModuleResolutionContext::new(Some(&src_root)),
        )
        .lower(&program)
        .map_err(|diag| diag.format(&module.source, &file_name))?;
    }
    Ok(())
}

fn add_path_dependency(
    cwd: &Path,
    package_name: &str,
    version: &str,
    output_root: &Path,
) -> Result<(), String> {
    let project_root = package::find_project_root(cwd).unwrap_or_else(|| cwd.to_path_buf());
    let manifest_path = package::manifest_path(&project_root);
    let mut manifest = PackageManifest::read_from(&manifest_path)
        .map_err(|error| format!("translate error: cannot read project manifest: {}", error))?;
    let rel_path = output_root
        .strip_prefix(&project_root)
        .map(|path| path.to_string_lossy().replace('\\', "/"))
        .unwrap_or_else(|_| output_root.to_string_lossy().replace('\\', "/"));
    manifest
        .add_dependency(
            package_name,
            DependencySpec::Detailed(DependencyDetail {
                version: version.to_string(),
                registry: None,
                path: Some(rel_path),
                features: Vec::new(),
                optional: false,
            }),
        )
        .map_err(|error| format!("translate error: cannot update project manifest: {}", error))?;
    manifest
        .write_to(&manifest_path)
        .map_err(|error| format!("translate error: cannot write project manifest: {}", error))?;
    Ok(())
}

fn render_markdown_report(report: &TranslationReport) -> String {
    let mut out = String::new();
    out.push_str("# Talqor Python Translation Report\n\n");
    out.push_str(&format!(
        "- Source: {} package `{}` `{}`\n",
        report.source, report.python_package, report.python_version
    ));
    out.push_str(&format!("- Output: `{}`\n", report.output_package));
    out.push_str(&format!(
        "- Files: {} seen, {} translated\n",
        report.files_seen, report.files_translated
    ));
    out.push_str(&format!(
        "- Functions: {}, classes: {}, stubs: {}\n",
        report.functions_translated, report.classes_translated, report.stubs
    ));
    if let Some(url) = &report.source_url {
        out.push_str(&format!("- Source URL: `{}`\n", url));
    }
    if let Some(hash) = &report.sha256 {
        out.push_str(&format!("- SHA256: `{}`\n", hash));
    }
    out.push_str("\n## Generated Modules\n\n");
    for module in &report.generated_modules {
        out.push_str(&format!("- `{}`\n", module));
    }
    out.push_str("\n## Unsupported Features\n\n");
    if report.unsupported.is_empty() {
        out.push_str("No unsupported features were reported.\n");
    } else {
        for item in &report.unsupported {
            out.push_str(&format!(
                "- `{}`:{} `{}` -> `{}`\n",
                item.file, item.line, item.feature, item.action
            ));
        }
    }
    out.push_str("\n## Validation\n\n");
    out.push_str("- `cargo test -q -p talqor-cli translate_tool`\n");
    out.push_str("- `talqor install` after using `--add`\n");
    out
}

fn feature(relative: &Path, line: usize, feature: &str, action: &str) -> UnsupportedFeature {
    UnsupportedFeature {
        file: relative.to_string_lossy().replace('\\', "/"),
        line,
        feature: feature.to_string(),
        action: action.to_string(),
    }
}

fn normalize_package_name(name: &str) -> String {
    let value = name
        .chars()
        .map(|ch| {
            if ch.is_ascii_alphanumeric() || matches!(ch, '-' | '_' | '.') {
                ch
            } else {
                '_'
            }
        })
        .collect::<String>();
    if value.is_empty() {
        "translated_python".to_string()
    } else {
        value
    }
}

fn sanitize_file_stem(name: &str) -> String {
    let value = name
        .chars()
        .map(|ch| {
            if ch.is_ascii_alphanumeric() || ch == '_' {
                ch
            } else {
                '_'
            }
        })
        .collect::<String>();
    if value.is_empty() {
        "module".to_string()
    } else {
        value
    }
}

fn sanitize_ident(name: &str) -> String {
    let mut out = name
        .chars()
        .map(|ch| {
            if ch.is_ascii_alphanumeric() || ch == '_' {
                ch
            } else {
                '_'
            }
        })
        .collect::<String>();
    if out.is_empty() || out.chars().next().is_some_and(|ch| ch.is_ascii_digit()) {
        out.insert(0, '_');
    }
    if matches!(
        out.as_str(),
        "from"
            | "import"
            | "class"
            | "def"
            | "let"
            | "return"
            | "if"
            | "else"
            | "for"
            | "while"
            | "true"
            | "false"
            | "none"
    ) {
        out.push('_');
    }
    out
}

fn sanitize_type_name(name: &str) -> String {
    let mut value = sanitize_ident(name);
    if let Some(first) = value.get_mut(0..1) {
        first.make_ascii_uppercase();
    }
    value
}

fn looks_constant_name(name: &str) -> bool {
    name.chars()
        .all(|ch| ch.is_ascii_uppercase() || ch.is_ascii_digit() || ch == '_')
}

fn stripped(line: &str) -> &str {
    line.trim()
}

fn indent_width(line: &str) -> usize {
    line.chars()
        .take_while(|ch| *ch == ' ' || *ch == '\t')
        .map(|ch| if ch == '\t' { 4 } else { 1 })
        .sum()
}

fn is_string_literal(expr: &str) -> bool {
    let expr = expr.trim();
    (expr.starts_with('"') && expr.ends_with('"'))
        || (expr.starts_with('\'') && expr.ends_with('\''))
}

fn decode_python_string(expr: &str) -> Option<String> {
    let expr = expr.trim();
    let quote = expr.chars().next()?;
    if !matches!(quote, '"' | '\'') || !expr.ends_with(quote) {
        return None;
    }
    let inner = &expr[quote.len_utf8()..expr.len().saturating_sub(quote.len_utf8())];
    let mut out = String::new();
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch != '\\' {
            out.push(ch);
            continue;
        }
        match chars.next() {
            Some('n') => out.push('\n'),
            Some('r') => out.push('\r'),
            Some('t') => out.push('\t'),
            Some('\\') => out.push('\\'),
            Some('"') => out.push('"'),
            Some('\'') => out.push('\''),
            Some(other) => {
                out.push('\\');
                out.push(other);
            }
            None => out.push('\\'),
        }
    }
    Some(out)
}

fn quote_talqor_string(text: &str) -> String {
    serde_json::to_string(text).unwrap_or_else(|_| "\"\"".to_string())
}

fn replace_word(input: &str, needle: &str, replacement: &str) -> String {
    let mut out = String::new();
    let mut token = String::new();
    for ch in input.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            token.push(ch);
            continue;
        }
        if !token.is_empty() {
            if token == needle {
                out.push_str(replacement);
            } else {
                out.push_str(&token);
            }
            token.clear();
        }
        out.push(ch);
    }
    if !token.is_empty() {
        if token == needle {
            out.push_str(replacement);
        } else {
            out.push_str(&token);
        }
    }
    out
}

fn json_string_at(value: &serde_json::Value, path: &[&str]) -> Option<String> {
    let mut current = value;
    for key in path {
        current = current.get(*key)?;
    }
    current.as_str().map(str::to_string)
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    let digest = hasher.finalize();
    digest.iter().map(|byte| format!("{:02x}", byte)).collect()
}

fn relative_display(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/")
}

#[allow(dead_code)]
fn temp_dir(label: &str) -> PathBuf {
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_nanos())
        .unwrap_or(0);
    std::env::temp_dir().join(format!("talqor-translate-{}-{}", label, stamp))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;
    use zip::write::FileOptions;

    #[test]
    fn translates_simple_local_source_to_parseable_talqor() {
        let root = temp_dir("simple");
        fs::create_dir_all(&root).unwrap();
        fs::write(
            root.join("__init__.py"),
            "VALUE = 3\n\ndef add(a, b):\n    return a + b\n\ndef unsupported(xs):\n    for x in xs:\n        return x\n",
        )
        .unwrap();
        let cwd = temp_dir("out");
        fs::create_dir_all(&cwd).unwrap();
        let outcome = translate(
            TranslateOptions {
                source: TranslateSource::LocalPath(root.clone()),
                package_name: Some("simplepkg".to_string()),
                version: None,
                add_to_project: false,
                dry_run: false,
                deps: DependencyMode::Stub,
            },
            &cwd,
        )
        .unwrap();
        assert_eq!(outcome.report.files_translated, 1);
        assert_eq!(outcome.report.functions_translated, 2);
        assert_eq!(outcome.report.stubs, 1);
        assert!(cwd.join("packages/simplepkg/src/lib.tq").exists());
        let _ = fs::remove_dir_all(root);
        let _ = fs::remove_dir_all(cwd);
    }

    #[test]
    fn dry_run_validates_but_does_not_write_package() {
        let root = temp_dir("dry");
        fs::create_dir_all(&root).unwrap();
        fs::write(
            root.join("__init__.py"),
            "def add(a, b):\n    return a + b\n",
        )
        .unwrap();
        let cwd = temp_dir("dry-out");
        fs::create_dir_all(&cwd).unwrap();

        let outcome = translate(
            TranslateOptions {
                source: TranslateSource::LocalPath(root.clone()),
                package_name: Some("drypkg".to_string()),
                version: None,
                add_to_project: false,
                dry_run: true,
                deps: DependencyMode::Stub,
            },
            &cwd,
        )
        .unwrap();

        assert!(outcome.dry_run);
        assert_eq!(outcome.report.functions_translated, 1);
        assert!(!cwd.join("packages/drypkg").exists());
        let _ = fs::remove_dir_all(root);
        let _ = fs::remove_dir_all(cwd);
    }

    #[test]
    fn add_path_dependency_updates_project_manifest() {
        let root = temp_dir("dep-src");
        fs::create_dir_all(&root).unwrap();
        fs::write(root.join("__init__.py"), "def one():\n    return 1\n").unwrap();
        let cwd = temp_dir("dep-project");
        fs::create_dir_all(cwd.join("src")).unwrap();
        PackageManifest::new("host")
            .unwrap()
            .write_to(&cwd.join(package::MANIFEST_FILE_NAME))
            .unwrap();

        let outcome = translate(
            TranslateOptions {
                source: TranslateSource::LocalPath(root.clone()),
                package_name: Some("dep_pkg".to_string()),
                version: None,
                add_to_project: true,
                dry_run: false,
                deps: DependencyMode::Stub,
            },
            &cwd,
        )
        .unwrap();

        assert_eq!(outcome.report.output_package, "packages/dep_pkg");
        let manifest = PackageManifest::read_from(&cwd.join(package::MANIFEST_FILE_NAME)).unwrap();
        let dep = manifest.dependencies.get("dep_pkg").unwrap();
        assert_eq!(dep.version_req(), "0.1.0+py");
        match dep {
            DependencySpec::Detailed(detail) => {
                assert_eq!(detail.path.as_deref(), Some("packages/dep_pkg"));
            }
            DependencySpec::Version(_) => panic!("expected detailed path dependency"),
        }
        let _ = fs::remove_dir_all(root);
        let _ = fs::remove_dir_all(cwd);
    }

    #[test]
    fn deps_translate_emits_package_local_imports() {
        let root = temp_dir("deps-src");
        fs::create_dir_all(&root).unwrap();
        fs::write(
            root.join("__init__.py"),
            "from helper import inc\n\ndef use(x):\n    return inc(x)\n",
        )
        .unwrap();
        fs::write(root.join("helper.py"), "def inc(x):\n    return x + 1\n").unwrap();
        let cwd = temp_dir("deps-out");
        fs::create_dir_all(&cwd).unwrap();

        let outcome = translate(
            TranslateOptions {
                source: TranslateSource::LocalPath(root.clone()),
                package_name: Some("dep_translate_pkg".to_string()),
                version: None,
                add_to_project: false,
                dry_run: false,
                deps: DependencyMode::Translate,
            },
            &cwd,
        )
        .unwrap();

        let lib = fs::read_to_string(cwd.join("packages/dep_translate_pkg/src/lib.tq")).unwrap();
        assert!(lib.contains("import helper;"));
        assert!(outcome.report.unsupported.is_empty());
        let _ = fs::remove_dir_all(root);
        let _ = fs::remove_dir_all(cwd);
    }

    #[test]
    fn wheel_reader_accepts_single_top_level_module() {
        let cursor = Cursor::new(Vec::<u8>::new());
        let mut writer = zip::ZipWriter::new(cursor);
        writer
            .start_file("singlemod.py", FileOptions::default())
            .unwrap();
        writer.write_all(b"def value():\n    return 1\n").unwrap();
        let cursor = writer.finish().unwrap();
        let files = read_wheel_python_files(&cursor.into_inner(), "singlemod").unwrap();

        assert_eq!(files.len(), 1);
        assert_eq!(files[0].relative, PathBuf::from("__init__.py"));
    }

    #[test]
    fn local_translation_does_not_execute_python_source() {
        let root = temp_dir("no-exec-src");
        fs::create_dir_all(&root).unwrap();
        let cwd = temp_dir("no-exec-out");
        fs::create_dir_all(&cwd).unwrap();
        let sentinel = cwd.join("talqor_translate_was_executed");
        fs::write(
            root.join("__init__.py"),
            format!(
                "open({:?}, 'w').write('bad')\n\ndef value():\n    return 7\n",
                sentinel.to_string_lossy()
            ),
        )
        .unwrap();

        let outcome = translate(
            TranslateOptions {
                source: TranslateSource::LocalPath(root.clone()),
                package_name: Some("safe_pkg".to_string()),
                version: None,
                add_to_project: false,
                dry_run: true,
                deps: DependencyMode::Stub,
            },
            &cwd,
        )
        .unwrap();

        assert_eq!(outcome.report.functions_translated, 1);
        assert!(outcome
            .report
            .unsupported
            .iter()
            .any(|item| item.feature == "statement"));
        assert!(!sentinel.exists());
        let _ = fs::remove_dir_all(root);
        let _ = fs::remove_dir_all(cwd);
    }
}
