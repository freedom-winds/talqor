use std::collections::HashMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;

use sha2::{Digest, Sha256};

use talqor::hir::{ModuleResolutionContext, ResolvedPackageEnvironment, ResolvedPackageModule};

use talqor_cli::package::{
    self, add_dependency_to_project, decode_bundle, encode_bundle_from_project, find_project_root,
    init_project_files, install_bundle_into, load_project_lockfile, load_project_manifest,
    lockfile_path, manifest_path, remove_dependency_from_project, DependencyDetail, DependencySpec,
    LockedDependency, LockedPackage, PackageError, PackageLock, PackageManifest, RegistryConfig,
    DEFAULT_REGISTRY_NAME,
};
use talqor_cli::registry::{RegistryClient, RegistryServer};

const DEFAULT_LOCAL_REGISTRY: &str = "http://127.0.0.1:9000";

pub fn cmd_init(args: &[String]) {
    let mut target = PathBuf::from(".");
    if let Some(first) = args.first() {
        target = PathBuf::from(first);
    }

    let package_name = target
        .file_name()
        .and_then(|name| name.to_str())
        .filter(|name| !name.is_empty())
        .unwrap_or("talqor-app")
        .to_string();

    let project_root = if target == PathBuf::from(".") {
        env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
    } else {
        target
    };

    let mut manifest = match init_project_files(&project_root, &package_name) {
        Ok(manifest) => manifest,
        Err(error) => exit_with_error("init", error),
    };

    manifest.package.entry = "src/main.tq".to_string();
    if let Err(error) = manifest.write_to(&manifest_path(&project_root)) {
        exit_with_error("init", error);
    }

    let source_dir = project_root.join("src");
    if let Err(error) = fs::create_dir_all(&source_dir) {
        eprintln!(
            "init error: cannot create '{}': {}",
            source_dir.display(),
            error
        );
        process::exit(1);
    }

    let main_file = source_dir.join("main.tq");
    if !main_file.exists() {
        let starter = "print(\"Hello from Talqor 1.1!\");\n";
        if let Err(error) = fs::write(&main_file, starter) {
            eprintln!(
                "init error: cannot write '{}': {}",
                main_file.display(),
                error
            );
            process::exit(1);
        }
    }

    println!("initialized: {}", project_root.display());
}

pub fn cmd_add(args: &[String]) {
    install_named_dependency(args, "add", "added dependency");
}

pub fn cmd_install(args: &[String]) {
    if args.is_empty() {
        let project_root = current_project_root();
        if let Err(error) = install_project_dependencies(&project_root) {
            exit_with_error("install", error);
        }
        println!("installed dependencies for {}", project_root.display());
        return;
    }

    install_named_dependency(args, "install", "installed dependency");
}

pub fn cmd_uninstall(args: &[String]) {
    let mut package_name = String::new();
    if let Some(first) = args.first() {
        package_name = first.clone();
    }

    if package_name.is_empty() {
        eprintln!("uninstall error: expected a package name");
        process::exit(1);
    }

    let project_root = current_project_root();
    let removed = match remove_dependency_from_project(&project_root, &package_name) {
        Ok((_, removed)) => removed,
        Err(error) => exit_with_error("uninstall", error),
    };
    if !removed {
        eprintln!(
            "uninstall error: dependency '{}' is not present",
            package_name
        );
        process::exit(1);
    }

    if let Err(error) = install_project_dependencies(&project_root) {
        exit_with_error("uninstall", error);
    }

    println!("removed dependency: {}", package_name);
}

pub fn cmd_search(args: &[String]) {
    let mut query = String::new();
    let mut registry_override = None::<String>;
    let mut index = 0usize;
    while index < args.len() {
        match args[index].as_str() {
            "--registry" => {
                let Some(value) = args.get(index + 1) else {
                    eprintln!("search error: --registry requires a value");
                    process::exit(1);
                };
                registry_override = Some(value.clone());
                index += 2;
            }
            value if query.is_empty() => {
                query = value.to_string();
                index += 1;
            }
            value => {
                eprintln!("search error: unknown argument '{}'", value);
                process::exit(1);
            }
        }
    }

    let project_root = env::current_dir()
        .ok()
        .and_then(|cwd| find_project_root(&cwd));
    let registry_url =
        match resolve_search_registry_url(project_root.as_deref(), registry_override.as_deref()) {
            Ok(url) => url,
            Err(error) => exit_with_error("search", error),
        };
    let client = match RegistryClient::new(&registry_url) {
        Ok(client) => client,
        Err(error) => exit_with_error("search", error),
    };
    let index_doc = match client.fetch_index() {
        Ok(index_doc) => index_doc,
        Err(error) => exit_with_error("search", error),
    };

    let query_lower = query.to_ascii_lowercase();
    let mut matches = index_doc
        .packages
        .into_iter()
        .filter(|entry| {
            if query_lower.is_empty() {
                return true;
            }
            entry.name.to_ascii_lowercase().contains(&query_lower)
                || entry
                    .description
                    .to_ascii_lowercase()
                    .contains(&query_lower)
        })
        .collect::<Vec<_>>();
    matches.sort_by(|left, right| left.name.cmp(&right.name));

    if matches.is_empty() {
        println!("no packages matched '{}'", query);
        return;
    }

    for entry in matches {
        if entry.description.trim().is_empty() {
            println!("{} {}", entry.name, entry.latest_version);
        } else {
            println!(
                "{} {} - {}",
                entry.name, entry.latest_version, entry.description
            );
        }
    }
}

pub fn cmd_publish(args: &[String]) {
    let mut project_root = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut registry_override = None::<String>;
    let mut index = 0usize;
    while index < args.len() {
        if args[index] == "--registry" {
            let Some(value) = args.get(index + 1) else {
                eprintln!("publish error: --registry requires a value");
                process::exit(1);
            };
            registry_override = Some(value.clone());
            index += 2;
            continue;
        }
        project_root = PathBuf::from(&args[index]);
        index += 1;
    }

    let manifest = match load_project_manifest(&project_root) {
        Ok(manifest) => manifest,
        Err(error) => exit_with_error("publish", error),
    };
    if !manifest.package.publish {
        eprintln!(
            "publish error: package '{}' is marked publish = false",
            manifest.package.name
        );
        process::exit(1);
    }

    let bundle = match encode_bundle_from_project(&project_root) {
        Ok(bundle) => bundle,
        Err(error) => exit_with_error("publish", error),
    };
    let checksum = sha256_hex(&bundle);

    let temp_archive = env::temp_dir().join(format!(
        "{}-{}.tqpkg",
        manifest.package.name, manifest.package.version
    ));
    if let Err(error) = fs::write(&temp_archive, &bundle) {
        eprintln!(
            "publish error: cannot write '{}': {}",
            temp_archive.display(),
            error
        );
        process::exit(1);
    }

    let registry_url = match resolve_registry_url(&manifest, registry_override.as_deref(), None) {
        Ok(url) => url,
        Err(error) => exit_with_error("publish", error),
    };

    let client = match RegistryClient::new(&registry_url) {
        Ok(client) => client,
        Err(error) => exit_with_error("publish", error),
    };
    let response = match client.publish(
        &manifest,
        &temp_archive,
        &checksum,
        Some(&manifest.package.description),
    ) {
        Ok(response) => response,
        Err(error) => exit_with_error("publish", error),
    };

    let _ = fs::remove_file(&temp_archive);
    println!(
        "published: {} {} -> {}",
        response.package, response.version, response.download_path
    );
}

pub fn cmd_registry(args: &[String]) {
    if args.is_empty() {
        eprintln!("registry error: expected a subcommand");
        eprintln!("usage: talqor registry serve [--root dir] [--addr host:port]");
        process::exit(1);
    }

    match args[0].as_str() {
        "serve" => {
            let mut root = env::current_dir()
                .unwrap_or_else(|_| PathBuf::from("."))
                .join("registry-data");
            let mut addr = "127.0.0.1:9000".to_string();
            let mut index = 1usize;
            while index < args.len() {
                match args[index].as_str() {
                    "--root" => {
                        let Some(value) = args.get(index + 1) else {
                            eprintln!("registry error: --root requires a value");
                            process::exit(1);
                        };
                        root = PathBuf::from(value);
                        index += 2;
                    }
                    "--addr" => {
                        let Some(value) = args.get(index + 1) else {
                            eprintln!("registry error: --addr requires a value");
                            process::exit(1);
                        };
                        addr = value.clone();
                        index += 2;
                    }
                    other => {
                        eprintln!("registry error: unknown option '{}'", other);
                        process::exit(1);
                    }
                }
            }

            let server = RegistryServer::new(root);
            if let Err(error) = server.serve(&addr) {
                exit_with_error("registry", error);
            }
        }
        "index" => {
            let mut url = DEFAULT_LOCAL_REGISTRY.to_string();
            let mut index = 1usize;
            while index < args.len() {
                match args[index].as_str() {
                    "--url" | "--registry" => {
                        let Some(value) = args.get(index + 1) else {
                            eprintln!("registry error: {} requires a value", args[index]);
                            process::exit(1);
                        };
                        url = value.clone();
                        index += 2;
                    }
                    other => {
                        eprintln!("registry error: unknown option '{}'", other);
                        process::exit(1);
                    }
                }
            }

            let client = match RegistryClient::new(&url) {
                Ok(client) => client,
                Err(error) => exit_with_error("registry", error),
            };
            let index_doc = match client.fetch_index() {
                Ok(index_doc) => index_doc,
                Err(error) => exit_with_error("registry", error),
            };
            for entry in index_doc.packages {
                if entry.description.trim().is_empty() {
                    println!("{} {}", entry.name, entry.latest_version);
                } else {
                    println!(
                        "{} {} - {}",
                        entry.name, entry.latest_version, entry.description
                    );
                }
            }
        }
        other => {
            eprintln!("registry error: unknown subcommand '{}'", other);
            process::exit(1);
        }
    }
}

pub fn module_context_for_path(input_path: &Path) -> Result<ModuleResolutionContext, String> {
    let mut context = ModuleResolutionContext::new(input_path.parent());
    let Some(project_root) = find_project_root(input_path) else {
        return Ok(context);
    };

    let lock = load_project_lockfile(&project_root).map_err(|error| error.to_string())?;
    if lock.packages.is_empty() {
        return Ok(context);
    }

    let env = build_package_environment(&project_root, &lock).map_err(|error| error.to_string())?;
    context.package_env = Some(env);
    Ok(context)
}

pub fn run_file_with_project_context(path: &Path) -> Result<(), String> {
    talqor::run_file_with_module_context(path, module_context_for_path(path)?)
}

pub fn run_file_with_project_context_and_options(
    path: &Path,
    options: talqor::CompilationOptions,
) -> Result<(), String> {
    talqor::run_file_with_module_context_and_options(path, module_context_for_path(path)?, options)
}

fn current_project_root() -> PathBuf {
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    find_project_root(&cwd).unwrap_or(cwd)
}

fn ensure_default_registry(mut manifest: PackageManifest, url: &str) -> PackageManifest {
    if manifest.registries.contains_key(DEFAULT_REGISTRY_NAME) {
        return manifest;
    }
    let _ = manifest.set_registry(
        DEFAULT_REGISTRY_NAME,
        RegistryConfig {
            index: url.to_string(),
            publish: None,
            token_env: None,
        },
    );
    manifest
}

fn install_named_dependency(args: &[String], command: &str, success_label: &str) {
    if args.is_empty() {
        eprintln!("{} error: expected a package name", command);
        eprintln!(
            "usage: talqor {} <package> [version] [--registry http://host:port]",
            command
        );
        process::exit(1);
    }

    let project_root = current_project_root();
    let (package_name, version_req, registry_override) = parse_named_dependency_args(args, command);

    let spec = if registry_override.is_some() {
        DependencySpec::Detailed(DependencyDetail {
            version: version_req.clone(),
            registry: Some(DEFAULT_REGISTRY_NAME.to_string()),
            path: None,
            features: Vec::new(),
            optional: false,
        })
    } else {
        DependencySpec::version(version_req.clone())
    };

    let mut manifest = match add_dependency_to_project(&project_root, &package_name, spec) {
        Ok(manifest) => manifest,
        Err(error) => exit_with_error(command, error),
    };

    if let Some(url) = registry_override {
        manifest = ensure_default_registry(manifest, &url);
        if let Err(error) = manifest.write_to(&manifest_path(&project_root)) {
            exit_with_error(command, error);
        }
    } else if manifest.registries.is_empty() {
        manifest = ensure_default_registry(manifest, DEFAULT_LOCAL_REGISTRY);
        if let Err(error) = manifest.write_to(&manifest_path(&project_root)) {
            exit_with_error(command, error);
        }
    }

    if let Err(error) = install_project_dependencies(&project_root) {
        exit_with_error(command, error);
    }

    println!("{}: {} {}", success_label, package_name, version_req);
}

fn parse_named_dependency_args(args: &[String], command: &str) -> (String, String, Option<String>) {
    let mut package_name = String::new();
    let mut version_req = "^0.1".to_string();
    let mut registry_override = None::<String>;

    let mut index = 0usize;
    while index < args.len() {
        let arg = &args[index];
        if arg == "--registry" {
            let Some(value) = args.get(index + 1) else {
                eprintln!("{} error: --registry requires a value", command);
                process::exit(1);
            };
            registry_override = Some(value.clone());
            index += 2;
            continue;
        }
        if package_name.is_empty() {
            package_name = arg.clone();
        } else {
            version_req = arg.clone();
        }
        index += 1;
    }

    if package_name.is_empty() {
        eprintln!("{} error: expected a package name", command);
        process::exit(1);
    }

    (package_name, version_req, registry_override)
}

fn install_project_dependencies(project_root: &Path) -> Result<(), PackageError> {
    let manifest = load_project_manifest(project_root)?;
    let mut lock = PackageLock::new();
    let mut resolved = HashMap::<String, String>::new();

    for (name, spec) in &manifest.dependencies {
        install_dependency(
            project_root,
            &manifest,
            name,
            spec,
            &mut lock,
            &mut resolved,
        )?;
    }

    lock.write_to(&lockfile_path(project_root))?;
    prune_installed_packages(project_root, &lock)?;
    Ok(())
}

fn prune_installed_packages(project_root: &Path, lock: &PackageLock) -> Result<(), PackageError> {
    let packages_root = project_root.join(".talqor").join("packages");
    if !packages_root.exists() {
        return Ok(());
    }

    let mut keep = HashMap::<String, Vec<String>>::new();
    for package in &lock.packages {
        keep.entry(package.name.clone())
            .or_default()
            .push(package.version.clone());
    }

    for entry in fs::read_dir(&packages_root)? {
        let entry = entry?;
        if !entry.file_type()?.is_dir() {
            continue;
        }
        let name = entry.file_name().to_string_lossy().to_string();
        let package_dir = entry.path();
        match keep.get(&name) {
            Some(versions) => {
                for version_entry in fs::read_dir(&package_dir)? {
                    let version_entry = version_entry?;
                    if !version_entry.file_type()?.is_dir() {
                        continue;
                    }
                    let version_name = version_entry.file_name().to_string_lossy().to_string();
                    if !versions.iter().any(|version| version == &version_name) {
                        fs::remove_dir_all(version_entry.path())?;
                    }
                }

                if fs::read_dir(&package_dir)?.next().is_none() {
                    fs::remove_dir_all(&package_dir)?;
                }
            }
            None => {
                fs::remove_dir_all(&package_dir)?;
            }
        }
    }

    Ok(())
}

fn install_dependency(
    project_root: &Path,
    root_manifest: &PackageManifest,
    name: &str,
    spec: &DependencySpec,
    lock: &mut PackageLock,
    resolved: &mut HashMap<String, String>,
) -> Result<String, PackageError> {
    if let Some(version) = resolved.get(name) {
        return Ok(version.clone());
    }

    // Allow root manifest path dependencies to override transitive version-only
    // dependencies. This enables monorepo/local workflows without a registry.
    if let Some(DependencySpec::Detailed(detail)) = root_manifest.dependencies.get(name) {
        if let Some(path) = &detail.path {
            return install_path_dependency(
                project_root,
                root_manifest,
                name,
                path,
                lock,
                resolved,
            );
        }
    }

    match spec {
        DependencySpec::Version(requirement) => install_registry_dependency(
            project_root,
            root_manifest,
            name,
            requirement,
            None,
            lock,
            resolved,
        ),
        DependencySpec::Detailed(detail) => {
            if let Some(path) = &detail.path {
                install_path_dependency(project_root, root_manifest, name, path, lock, resolved)
            } else {
                install_registry_dependency(
                    project_root,
                    root_manifest,
                    name,
                    &detail.version,
                    detail.registry.as_deref(),
                    lock,
                    resolved,
                )
            }
        }
    }
}

fn install_registry_dependency(
    project_root: &Path,
    root_manifest: &PackageManifest,
    name: &str,
    requirement: &str,
    registry_name: Option<&str>,
    lock: &mut PackageLock,
    resolved: &mut HashMap<String, String>,
) -> Result<String, PackageError> {
    let registry_url = resolve_registry_url(root_manifest, None, registry_name)?;
    let client = RegistryClient::new(&registry_url)?;
    let release = client.resolve_release(name, Some(requirement))?;
    let dep_manifest = PackageManifest::from_toml_str(&release.manifest_toml)?;

    let mut dep_versions = Vec::new();
    for (dep_name, dep_spec) in &dep_manifest.dependencies {
        let version = install_dependency(
            project_root,
            root_manifest,
            dep_name,
            dep_spec,
            lock,
            resolved,
        )?;
        dep_versions.push(LockedDependency {
            name: dep_name.clone(),
            version,
        });
    }

    let archive = client.download_release(&release)?;
    let bundle = decode_bundle(&archive)?;
    install_bundle_into(project_root, name, &release.version, &bundle)?;

    let mut locked =
        LockedPackage::new(name, &release.version, format!("registry+{}", registry_url))?;
    locked.checksum = Some(release.checksum.clone());
    locked.dependencies = dep_versions;
    lock.add_or_replace(locked)?;
    resolved.insert(name.to_string(), release.version.clone());
    Ok(release.version)
}

fn install_path_dependency(
    project_root: &Path,
    root_manifest: &PackageManifest,
    name: &str,
    dependency_path: &str,
    lock: &mut PackageLock,
    resolved: &mut HashMap<String, String>,
) -> Result<String, PackageError> {
    let path = {
        let path_buf = PathBuf::from(dependency_path);
        if path_buf.is_absolute() {
            path_buf
        } else {
            project_root.join(path_buf)
        }
    };

    let manifest = load_project_manifest(&path)?;
    let mut dep_versions = Vec::new();
    for (dep_name, dep_spec) in &manifest.dependencies {
        let version = install_dependency(
            project_root,
            root_manifest,
            dep_name,
            dep_spec,
            lock,
            resolved,
        )?;
        dep_versions.push(LockedDependency {
            name: dep_name.clone(),
            version,
        });
    }

    let bundle = decode_bundle(&encode_bundle_from_project(&path)?)?;
    install_bundle_into(project_root, name, &manifest.package.version, &bundle)?;

    let mut locked = LockedPackage::new(
        name,
        &manifest.package.version,
        format!("path+{}", path.display()),
    )?;
    locked.dependencies = dep_versions;
    lock.add_or_replace(locked)?;
    resolved.insert(name.to_string(), manifest.package.version.clone());
    Ok(manifest.package.version)
}

fn resolve_registry_url(
    manifest: &PackageManifest,
    override_url: Option<&str>,
    registry_name: Option<&str>,
) -> Result<String, PackageError> {
    if let Some(url) = override_url {
        return Ok(url.to_string());
    }

    let key = registry_name.unwrap_or(DEFAULT_REGISTRY_NAME);
    if let Some(config) = manifest.registries.get(key) {
        return Ok(config.index.clone());
    }

    if let Ok(url) = env::var("TALQOR_DEFAULT_REGISTRY") {
        if !url.trim().is_empty() {
            return Ok(url);
        }
    }

    Err(PackageError::InvalidRegistry(format!(
        "registry '{}' is not configured",
        key
    )))
}

fn resolve_search_registry_url(
    project_root: Option<&Path>,
    override_url: Option<&str>,
) -> Result<String, PackageError> {
    if let Some(url) = override_url {
        return Ok(url.to_string());
    }

    if let Some(root) = project_root {
        let manifest = load_project_manifest(root)?;
        if let Ok(url) = resolve_registry_url(&manifest, None, None) {
            return Ok(url);
        }
    }

    if let Ok(url) = env::var("TALQOR_DEFAULT_REGISTRY") {
        if !url.trim().is_empty() {
            return Ok(url);
        }
    }

    Ok(DEFAULT_LOCAL_REGISTRY.to_string())
}

fn build_package_environment(
    project_root: &Path,
    lock: &PackageLock,
) -> Result<ResolvedPackageEnvironment, PackageError> {
    let mut env = ResolvedPackageEnvironment::new();
    for package in &lock.packages {
        register_installed_package_modules(project_root, package, &mut env)?;
    }
    Ok(env)
}

fn register_installed_package_modules(
    project_root: &Path,
    package: &LockedPackage,
    env: &mut ResolvedPackageEnvironment,
) -> Result<(), PackageError> {
    let install_root = project_root
        .join(".talqor")
        .join("packages")
        .join(&package.name)
        .join(&package.version);
    let manifest = PackageManifest::read_from(&install_root.join(package::MANIFEST_FILE_NAME))?;
    let entry_path = install_root.join(&manifest.package.entry);
    let source_root = entry_path
        .parent()
        .ok_or_else(|| {
            PackageError::InvalidManifest(format!(
                "'{}' has no source parent directory",
                entry_path.display()
            ))
        })?
        .to_path_buf();

    let entry_source = fs::read_to_string(&entry_path).map_err(|error| {
        PackageError::Io(format!("cannot read '{}': {}", entry_path.display(), error))
    })?;
    env.insert_module(
        package.name.clone(),
        ResolvedPackageModule::new(
            entry_source,
            entry_path.display().to_string(),
            format!(
                "package:{}@{}:{}",
                package.name, package.version, package.name
            ),
        )
        .with_base_dir(&source_root),
    );

    register_submodules(
        &package.name,
        &package.version,
        &source_root,
        &source_root,
        env,
    )?;

    Ok(())
}

fn register_submodules(
    package_name: &str,
    version: &str,
    source_root: &Path,
    current: &Path,
    env: &mut ResolvedPackageEnvironment,
) -> Result<(), PackageError> {
    for entry in fs::read_dir(current)? {
        let entry = entry?;
        let path = entry.path();
        let file_type = entry.file_type()?;
        if file_type.is_dir() {
            register_submodules(package_name, version, source_root, &path, env)?;
            continue;
        }
        if !file_type.is_file() || path.extension().and_then(|ext| ext.to_str()) != Some("tq") {
            continue;
        }

        let relative = path
            .strip_prefix(source_root)
            .map_err(|error| PackageError::Io(error.to_string()))?;
        if relative == Path::new("lib.tq") {
            continue;
        }

        let mut module_key = package_name.to_string();
        let mut components = relative
            .components()
            .filter_map(|component| component.as_os_str().to_str())
            .collect::<Vec<_>>();
        if let Some(last) = components.last_mut() {
            if let Some(stripped) = last.strip_suffix(".tq") {
                *last = stripped;
            }
        }
        for component in components {
            module_key.push('.');
            module_key.push_str(component);
        }

        let source = fs::read_to_string(&path).map_err(|error| {
            PackageError::Io(format!("cannot read '{}': {}", path.display(), error))
        })?;
        let base_dir = path.parent().unwrap_or(source_root);
        env.insert_module(
            module_key.clone(),
            ResolvedPackageModule::new(
                source,
                path.display().to_string(),
                format!("package:{}@{}:{}", package_name, version, module_key),
            )
            .with_base_dir(base_dir),
        );
    }
    Ok(())
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    let digest = hasher.finalize();
    let mut text = String::with_capacity(digest.len() * 2 + 7);
    text.push_str("sha256:");
    for byte in digest {
        text.push(hex_char(byte >> 4));
        text.push(hex_char(byte & 0x0f));
    }
    text
}

fn hex_char(value: u8) -> char {
    match value {
        0..=9 => (b'0' + value) as char,
        10..=15 => (b'a' + (value - 10)) as char,
        _ => '0',
    }
}

fn exit_with_error(context: &str, error: PackageError) -> ! {
    eprintln!("{} error: {}", context, error);
    process::exit(1);
}
