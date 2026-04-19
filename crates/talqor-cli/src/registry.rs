use std::fs;
use std::io::{ErrorKind, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use crate::package::{
    read_text_file, validate_package_name, write_bytes_file, write_text_file, PackageCacheLayout,
    PackageError, PackageManifest,
};

const HEALTH_ROUTE: &str = "/api/v1/health";
const INDEX_ROUTE: &str = "/api/v1/index";
const PACKAGES_ROUTE: &str = "/api/v1/packages";
const DOWNLOAD_ROUTE: &str = "/api/v1/download";
const PUBLISH_ROUTE: &str = "/api/v1/publish";

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegistryIndex {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub packages: Vec<RegistryIndexEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegistryIndexEntry {
    pub name: String,
    pub latest_version: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub description: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegistryPackageRecord {
    pub name: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub latest_version: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub description: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub releases: Vec<RegistryRelease>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegistryRelease {
    pub name: String,
    pub version: String,
    pub checksum: String,
    pub download_path: String,
    pub manifest_toml: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub description: String,
    pub published_at: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PublishRequest {
    pub manifest_toml: String,
    pub checksum: String,
    pub artifact_hex: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub description: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PublishResponse {
    pub accepted: bool,
    pub package: String,
    pub version: String,
    pub download_path: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegistryStorage {
    root: PathBuf,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegistryServer {
    storage: RegistryStorage,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegistryClient {
    endpoint: HttpEndpoint,
    timeout: Duration,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct HttpEndpoint {
    host: String,
    port: u16,
    base_path: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct HttpRequest {
    method: String,
    path: String,
    body: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct HttpResponse {
    status: u16,
    body: Vec<u8>,
    content_type: String,
}

impl RegistryStorage {
    pub fn new(root: impl Into<PathBuf>) -> Self {
        Self { root: root.into() }
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn ensure(&self) -> Result<(), PackageError> {
        fs::create_dir_all(self.packages_dir())?;
        fs::create_dir_all(self.blobs_dir())?;
        Ok(())
    }

    pub fn load_index(&self) -> Result<RegistryIndex, PackageError> {
        let path = self.index_path();
        if !path.exists() {
            return Ok(RegistryIndex::default());
        }
        read_json_file(&path)
    }

    pub fn save_index(&self, index: &RegistryIndex) -> Result<(), PackageError> {
        write_json_file(&self.index_path(), index)
    }

    pub fn load_package_record(
        &self,
        name: &str,
    ) -> Result<Option<RegistryPackageRecord>, PackageError> {
        let path = self.package_record_path(name);
        if !path.exists() {
            return Ok(None);
        }
        let record = read_json_file(&path)?;
        Ok(Some(record))
    }

    pub fn save_package_record(&self, record: &RegistryPackageRecord) -> Result<(), PackageError> {
        write_json_file(&self.package_record_path(&record.name), record)
    }

    pub fn publish(&self, request: PublishRequest) -> Result<PublishResponse, PackageError> {
        self.ensure()?;

        let manifest = PackageManifest::from_toml_str(&request.manifest_toml)?;
        let name = manifest.package.name.clone();
        let version = manifest.package.version.clone();
        validate_package_name(&name)?;

        let artifact = decode_hex(&request.artifact_hex)?;
        let blob_path = self.blob_path(&name, &version);
        if blob_path.exists() {
            return Err(PackageError::Protocol(format!(
                "package '{}' version '{}' already exists",
                name, version
            )));
        }

        let description = if !request.description.trim().is_empty() {
            request.description.clone()
        } else {
            manifest.package.description.clone()
        };

        let mut record =
            self.load_package_record(&name)?
                .unwrap_or_else(|| RegistryPackageRecord {
                    name: name.clone(),
                    latest_version: String::new(),
                    description: description.clone(),
                    releases: Vec::new(),
                });

        if record.releases.iter().any(|item| item.version == version) {
            return Err(PackageError::Protocol(format!(
                "package '{}' version '{}' already exists",
                name, version
            )));
        }

        write_bytes_file(&blob_path, &artifact)?;

        let release = RegistryRelease {
            name: name.clone(),
            version: version.clone(),
            checksum: request.checksum,
            download_path: format!("{}/{}/{}", DOWNLOAD_ROUTE, name, version),
            manifest_toml: request.manifest_toml,
            description: description.clone(),
            published_at: now_unix_secs(),
        };

        record.description = description.clone();
        record.latest_version = version.clone();
        record.releases.push(release);
        record
            .releases
            .sort_by(|left, right| left.version.cmp(&right.version));
        self.save_package_record(&record)?;

        let mut index = self.load_index()?;
        match index.packages.iter_mut().find(|item| item.name == name) {
            Some(entry) => {
                entry.latest_version = version.clone();
                entry.description = description.clone();
            }
            None => index.packages.push(RegistryIndexEntry {
                name: name.clone(),
                latest_version: version.clone(),
                description,
            }),
        }
        index
            .packages
            .sort_by(|left, right| left.name.cmp(&right.name));
        self.save_index(&index)?;

        Ok(PublishResponse {
            accepted: true,
            package: name.clone(),
            version: version.clone(),
            download_path: format!("{}/{}/{}", DOWNLOAD_ROUTE, name, version),
        })
    }

    pub fn read_artifact(&self, name: &str, version: &str) -> Result<Vec<u8>, PackageError> {
        let path = self.blob_path(name, version);
        fs::read(&path).map_err(|error| {
            PackageError::Io(format!("cannot read '{}': {}", path.display(), error))
        })
    }

    fn index_path(&self) -> PathBuf {
        self.root.join("index.json")
    }

    fn packages_dir(&self) -> PathBuf {
        self.root.join("packages")
    }

    fn blobs_dir(&self) -> PathBuf {
        self.root.join("blobs")
    }

    fn package_record_path(&self, name: &str) -> PathBuf {
        self.packages_dir()
            .join(format!("{}.json", safe_path_segment(name)))
    }

    fn blob_path(&self, name: &str, version: &str) -> PathBuf {
        self.blobs_dir()
            .join(safe_path_segment(name))
            .join(format!("{}.tqpkg", safe_path_segment(version)))
    }
}

impl RegistryServer {
    pub fn new(root: impl Into<PathBuf>) -> Self {
        Self {
            storage: RegistryStorage::new(root),
        }
    }

    pub fn storage(&self) -> &RegistryStorage {
        &self.storage
    }

    pub fn serve(&self, addr: &str) -> Result<(), PackageError> {
        let listener = TcpListener::bind(addr)
            .map_err(|error| PackageError::Http(format!("cannot bind '{}': {}", addr, error)))?;
        for stream in listener.incoming() {
            let stream = match stream {
                Ok(stream) => stream,
                Err(error) => return Err(PackageError::Http(error.to_string())),
            };
            self.handle_stream(stream)?;
        }
        Ok(())
    }

    pub fn serve_requests(&self, listener: TcpListener, count: usize) -> Result<(), PackageError> {
        for _ in 0..count {
            let (stream, _) = listener
                .accept()
                .map_err(|error| PackageError::Http(error.to_string()))?;
            self.handle_stream(stream)?;
        }
        Ok(())
    }

    fn handle_stream(&self, mut stream: TcpStream) -> Result<(), PackageError> {
        let request = parse_request(&mut stream)?;
        let response = self.route_request(request);
        write_response(&mut stream, response)
    }

    fn route_request(&self, request: HttpRequest) -> HttpResponse {
        let packages_prefix = format!("{}/", PACKAGES_ROUTE);
        let download_prefix = format!("{}/", DOWNLOAD_ROUTE);
        let result = match (request.method.as_str(), request.path.as_str()) {
            ("GET", HEALTH_ROUTE) => Ok(json_response(&serde_json::json!({ "status": "ok" }))),
            ("GET", INDEX_ROUTE) => self.storage.load_index().map(|index| json_response(&index)),
            ("POST", PUBLISH_ROUTE) => {
                let publish = decode_json::<PublishRequest>(&request.body);
                publish
                    .and_then(|payload| self.storage.publish(payload))
                    .map(|response| json_response(&response))
            }
            _ if request.method == "GET" && request.path.starts_with(&packages_prefix) => {
                let name = request.path.trim_start_matches(&packages_prefix);
                self.storage
                    .load_package_record(name)
                    .and_then(|record| {
                        record.ok_or_else(|| {
                            PackageError::Protocol(format!("package '{}' was not found", name))
                        })
                    })
                    .map(|record| json_response(&record))
            }
            _ if request.method == "GET" && request.path.starts_with(&download_prefix) => {
                let suffix = request.path.trim_start_matches(&download_prefix);
                let mut parts = suffix.split('/');
                let name = match parts.next() {
                    Some(name) if !name.is_empty() => name,
                    _ => {
                        return error_response(
                            400,
                            PackageError::Protocol(
                                "download path is missing a package name".to_string(),
                            ),
                        )
                    }
                };
                let version = match parts.next() {
                    Some(version) if !version.is_empty() => version,
                    _ => {
                        return error_response(
                            400,
                            PackageError::Protocol(
                                "download path is missing a package version".to_string(),
                            ),
                        )
                    }
                };
                self.storage
                    .read_artifact(name, version)
                    .map(binary_response)
            }
            _ => Err(PackageError::Protocol(format!(
                "unsupported route: {} {}",
                request.method, request.path
            ))),
        };

        match result {
            Ok(response) => response,
            Err(error) => {
                let status = if matches!(error, PackageError::Protocol(_)) {
                    404
                } else {
                    500
                };
                error_response(status, error)
            }
        }
    }
}

impl RegistryClient {
    pub fn new(base_url: impl AsRef<str>) -> Result<Self, PackageError> {
        let endpoint = HttpEndpoint::parse(base_url.as_ref())?;
        Ok(Self {
            endpoint,
            timeout: Duration::from_secs(5),
        })
    }

    pub fn with_timeout(mut self, timeout: Duration) -> Self {
        self.timeout = timeout;
        self
    }

    pub fn healthcheck(&self) -> Result<(), PackageError> {
        let response = self.send("GET", HEALTH_ROUTE, None, &[])?;
        if response.status == 200 {
            return Ok(());
        }
        Err(PackageError::Http(format!(
            "registry healthcheck returned status {}",
            response.status
        )))
    }

    pub fn fetch_index(&self) -> Result<RegistryIndex, PackageError> {
        self.get_json(INDEX_ROUTE)
    }

    pub fn fetch_package(&self, name: &str) -> Result<RegistryPackageRecord, PackageError> {
        validate_package_name(name)?;
        self.get_json(&format!("{}/{}", PACKAGES_ROUTE, name))
    }

    pub fn resolve_release(
        &self,
        name: &str,
        requirement: Option<&str>,
    ) -> Result<RegistryRelease, PackageError> {
        let record = self.fetch_package(name)?;
        if record.releases.is_empty() {
            return Err(PackageError::Protocol(format!(
                "package '{}' has no releases",
                name
            )));
        }

        let requirement = requirement.unwrap_or("").trim();
        if requirement.is_empty() {
            return record
                .releases
                .iter()
                .find(|release| release.version == record.latest_version)
                .cloned()
                .or_else(|| record.releases.last().cloned())
                .ok_or_else(|| {
                    PackageError::Protocol(format!("package '{}' has no releases", name))
                });
        }

        record
            .releases
            .iter()
            .rev()
            .find(|release| version_matches(&release.version, requirement))
            .cloned()
            .ok_or_else(|| {
                PackageError::Protocol(format!(
                    "package '{}' has no release matching '{}'",
                    name, requirement
                ))
            })
    }

    pub fn download_release(&self, release: &RegistryRelease) -> Result<Vec<u8>, PackageError> {
        let response = self.send("GET", &release.download_path, None, &[])?;
        if response.status != 200 {
            return Err(PackageError::Http(format!(
                "download failed with status {}",
                response.status
            )));
        }
        Ok(response.body)
    }

    pub fn download_to_cache(
        &self,
        cache: &PackageCacheLayout,
        release: &RegistryRelease,
    ) -> Result<PathBuf, PackageError> {
        cache.ensure()?;
        let archive = self.download_release(release)?;
        let path = cache.archive_path(&release.name, &release.version);
        write_bytes_file(&path, &archive)?;
        Ok(path)
    }

    pub fn publish(
        &self,
        manifest: &PackageManifest,
        archive_path: &Path,
        checksum: &str,
        description: Option<&str>,
    ) -> Result<PublishResponse, PackageError> {
        let archive = fs::read(archive_path).map_err(|error| {
            PackageError::Io(format!(
                "cannot read '{}': {}",
                archive_path.display(),
                error
            ))
        })?;
        let request = PublishRequest {
            manifest_toml: manifest.to_toml_string()?,
            checksum: checksum.to_string(),
            artifact_hex: encode_hex(&archive),
            description: description.unwrap_or("").to_string(),
        };
        self.post_json(PUBLISH_ROUTE, &request)
    }

    fn get_json<T: DeserializeOwned>(&self, route: &str) -> Result<T, PackageError> {
        let response = self.send("GET", route, None, &[])?;
        decode_json_response(response)
    }

    fn post_json<T: DeserializeOwned, S: Serialize>(
        &self,
        route: &str,
        payload: &S,
    ) -> Result<T, PackageError> {
        let body =
            serde_json::to_vec(payload).map_err(|error| PackageError::Json(error.to_string()))?;
        let response = self.send("POST", route, Some("application/json"), &body)?;
        decode_json_response(response)
    }

    fn send(
        &self,
        method: &str,
        route: &str,
        content_type: Option<&str>,
        body: &[u8],
    ) -> Result<HttpResponse, PackageError> {
        let mut stream = TcpStream::connect((self.endpoint.host.as_str(), self.endpoint.port))
            .map_err(|error| PackageError::Http(error.to_string()))?;
        stream
            .set_read_timeout(Some(self.timeout))
            .map_err(|error| PackageError::Http(error.to_string()))?;
        stream
            .set_write_timeout(Some(self.timeout))
            .map_err(|error| PackageError::Http(error.to_string()))?;

        let path = self.endpoint.join(route);
        let mut request = format!(
            "{} {} HTTP/1.1\r\nHost: {}\r\nConnection: close\r\nContent-Length: {}\r\n",
            method,
            path,
            self.endpoint.host,
            body.len()
        );
        if let Some(content_type) = content_type {
            request.push_str(&format!("Content-Type: {}\r\n", content_type));
        }
        request.push_str("\r\n");

        stream
            .write_all(request.as_bytes())
            .map_err(|error| PackageError::Http(error.to_string()))?;
        if !body.is_empty() {
            stream
                .write_all(body)
                .map_err(|error| PackageError::Http(error.to_string()))?;
        }

        parse_response(&mut stream)
    }
}

impl HttpEndpoint {
    fn parse(base_url: &str) -> Result<Self, PackageError> {
        let rest = base_url.strip_prefix("http://").ok_or_else(|| {
            PackageError::InvalidRegistry(
                "only http:// registries are supported by the initial client".to_string(),
            )
        })?;

        let (authority, base_path) = match rest.find('/') {
            Some(index) => (&rest[..index], &rest[index..]),
            None => (rest, ""),
        };
        if authority.is_empty() {
            return Err(PackageError::InvalidRegistry(
                "registry URL is missing a host".to_string(),
            ));
        }

        let (host, port) = match authority.rsplit_once(':') {
            Some((host, port_text)) => {
                let port = port_text.parse::<u16>().map_err(|_| {
                    PackageError::InvalidRegistry(format!(
                        "registry URL has an invalid port '{}'",
                        port_text
                    ))
                })?;
                (host.to_string(), port)
            }
            None => (authority.to_string(), 80),
        };

        Ok(Self {
            host,
            port,
            base_path: base_path.trim_end_matches('/').to_string(),
        })
    }

    fn join(&self, route: &str) -> String {
        if self.base_path.is_empty() {
            return route.to_string();
        }
        format!("{}{}", self.base_path, route)
    }
}

fn parse_request(stream: &mut TcpStream) -> Result<HttpRequest, PackageError> {
    let (header_text, body) = read_http_frame(stream)?;
    let mut lines = header_text.lines();
    let request_line = lines
        .next()
        .ok_or_else(|| PackageError::Protocol("request line is missing".to_string()))?;
    let mut parts = request_line.split_whitespace();
    let method = parts
        .next()
        .ok_or_else(|| PackageError::Protocol("request method is missing".to_string()))?;
    let path = parts
        .next()
        .ok_or_else(|| PackageError::Protocol("request path is missing".to_string()))?;

    Ok(HttpRequest {
        method: method.to_string(),
        path: path.to_string(),
        body,
    })
}

fn parse_response(stream: &mut TcpStream) -> Result<HttpResponse, PackageError> {
    let (header_text, body) = read_http_frame(stream)?;
    let mut lines = header_text.lines();
    let status_line = lines
        .next()
        .ok_or_else(|| PackageError::Protocol("response status line is missing".to_string()))?;
    let mut status_parts = status_line.split_whitespace();
    let _http_version = status_parts
        .next()
        .ok_or_else(|| PackageError::Protocol("response is missing an HTTP version".to_string()))?;
    let status = status_parts
        .next()
        .ok_or_else(|| PackageError::Protocol("response is missing a status code".to_string()))?
        .parse::<u16>()
        .map_err(|error| PackageError::Protocol(error.to_string()))?;

    let mut content_type = "application/octet-stream".to_string();
    for line in lines {
        if let Some(value) = line.strip_prefix("Content-Type:") {
            content_type = value.trim().to_string();
        }
    }

    Ok(HttpResponse {
        status,
        body,
        content_type,
    })
}

fn write_response(stream: &mut TcpStream, response: HttpResponse) -> Result<(), PackageError> {
    let header = format!(
        "HTTP/1.1 {} {}\r\nContent-Length: {}\r\nContent-Type: {}\r\nConnection: close\r\n\r\n",
        response.status,
        status_text(response.status),
        response.body.len(),
        response.content_type
    );
    stream
        .write_all(header.as_bytes())
        .map_err(|error| PackageError::Http(error.to_string()))?;
    if !response.body.is_empty() {
        stream
            .write_all(&response.body)
            .map_err(|error| PackageError::Http(error.to_string()))?;
    }
    stream
        .flush()
        .map_err(|error| PackageError::Http(error.to_string()))?;
    Ok(())
}

fn decode_json<T: DeserializeOwned>(bytes: &[u8]) -> Result<T, PackageError> {
    serde_json::from_slice(bytes).map_err(|error| PackageError::Json(error.to_string()))
}

fn decode_json_response<T: DeserializeOwned>(response: HttpResponse) -> Result<T, PackageError> {
    if response.status >= 400 {
        let message = String::from_utf8_lossy(&response.body);
        return Err(PackageError::Http(format!(
            "registry returned status {}: {}",
            response.status, message
        )));
    }
    decode_json(&response.body)
}

fn json_response<T: Serialize>(value: &T) -> HttpResponse {
    let body = serde_json::to_vec_pretty(value).unwrap_or_else(|_| b"{}".to_vec());
    HttpResponse {
        status: 200,
        body,
        content_type: "application/json".to_string(),
    }
}

fn binary_response(body: Vec<u8>) -> HttpResponse {
    HttpResponse {
        status: 200,
        body,
        content_type: "application/octet-stream".to_string(),
    }
}

fn error_response(status: u16, error: PackageError) -> HttpResponse {
    HttpResponse {
        status,
        body: error.to_string().into_bytes(),
        content_type: "text/plain; charset=utf-8".to_string(),
    }
}

fn read_json_file<T: DeserializeOwned>(path: &Path) -> Result<T, PackageError> {
    let text = read_text_file(path)?;
    serde_json::from_str(&text).map_err(|error| PackageError::Json(error.to_string()))
}

fn write_json_file<T: Serialize>(path: &Path, value: &T) -> Result<(), PackageError> {
    let text = serde_json::to_string_pretty(value)
        .map_err(|error| PackageError::Json(error.to_string()))?;
    write_text_file(path, &text)
}

fn find_header_end(bytes: &[u8]) -> Option<usize> {
    bytes.windows(4).position(|window| window == b"\r\n\r\n")
}

fn read_http_frame(stream: &mut TcpStream) -> Result<(String, Vec<u8>), PackageError> {
    let mut bytes = Vec::new();
    let mut chunk = [0u8; 4096];
    let mut header_end = None;
    let mut content_length = 0usize;

    loop {
        let count = match stream.read(&mut chunk) {
            Ok(count) => count,
            Err(error) if error.kind() == ErrorKind::ConnectionReset => 0,
            Err(error) => return Err(PackageError::Http(error.to_string())),
        };
        if count == 0 {
            break;
        }

        bytes.extend_from_slice(&chunk[..count]);
        if header_end.is_none() {
            if let Some(index) = find_header_end(&bytes) {
                let header_text = String::from_utf8(bytes[..index].to_vec())
                    .map_err(|error| PackageError::Protocol(error.to_string()))?;
                content_length = parse_content_length(&header_text)?;
                header_end = Some(index);
            }
        }

        if let Some(index) = header_end {
            if bytes.len() >= index + 4 + content_length {
                let header_text = String::from_utf8(bytes[..index].to_vec())
                    .map_err(|error| PackageError::Protocol(error.to_string()))?;
                let body = bytes[index + 4..index + 4 + content_length].to_vec();
                return Ok((header_text, body));
            }
        }
    }

    let index = header_end.ok_or_else(|| {
        PackageError::Protocol("http frame is missing a header terminator".to_string())
    })?;
    if bytes.len() < index + 4 + content_length {
        return Err(PackageError::Protocol(
            "http frame ended before the declared body length".to_string(),
        ));
    }

    let header_text = String::from_utf8(bytes[..index].to_vec())
        .map_err(|error| PackageError::Protocol(error.to_string()))?;
    let body = bytes[index + 4..index + 4 + content_length].to_vec();
    Ok((header_text, body))
}

fn parse_content_length(header_text: &str) -> Result<usize, PackageError> {
    for line in header_text.lines().skip(1) {
        if let Some(value) = line.strip_prefix("Content-Length:") {
            return value
                .trim()
                .parse::<usize>()
                .map_err(|error| PackageError::Protocol(error.to_string()));
        }
    }
    Ok(0)
}

fn status_text(status: u16) -> &'static str {
    match status {
        200 => "OK",
        400 => "Bad Request",
        404 => "Not Found",
        500 => "Internal Server Error",
        _ => "Unknown",
    }
}

fn version_matches(version: &str, requirement: &str) -> bool {
    let requirement = requirement.trim();
    if requirement.is_empty() || requirement == "*" {
        return true;
    }
    if version == requirement {
        return true;
    }
    if let Some(prefix) = requirement.strip_suffix(".*") {
        return version.starts_with(&format!("{}.", prefix)) || version == prefix;
    }
    if let Some(prefix) = requirement.strip_prefix('^') {
        return version.starts_with(&format!("{}.", prefix)) || version == prefix;
    }
    if let Some(prefix) = requirement.strip_prefix('~') {
        return version.starts_with(&format!("{}.", prefix)) || version == prefix;
    }
    false
}

fn encode_hex(bytes: &[u8]) -> String {
    let mut output = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        output.push(hex_char(byte >> 4));
        output.push(hex_char(byte & 0x0f));
    }
    output
}

fn decode_hex(text: &str) -> Result<Vec<u8>, PackageError> {
    if text.len() % 2 != 0 {
        return Err(PackageError::Protocol(
            "hex payload has an odd number of characters".to_string(),
        ));
    }

    let mut output = Vec::with_capacity(text.len() / 2);
    let bytes = text.as_bytes();
    let mut index = 0usize;
    while index < bytes.len() {
        let high = decode_hex_digit(bytes[index])?;
        let low = decode_hex_digit(bytes[index + 1])?;
        output.push((high << 4) | low);
        index += 2;
    }
    Ok(output)
}

fn hex_char(value: u8) -> char {
    match value {
        0..=9 => (b'0' + value) as char,
        10..=15 => (b'a' + (value - 10)) as char,
        _ => '0',
    }
}

fn decode_hex_digit(byte: u8) -> Result<u8, PackageError> {
    match byte {
        b'0'..=b'9' => Ok(byte - b'0'),
        b'a'..=b'f' => Ok(byte - b'a' + 10),
        b'A'..=b'F' => Ok(byte - b'A' + 10),
        _ => Err(PackageError::Protocol(format!(
            "invalid hex digit '{}'",
            byte as char
        ))),
    }
}

fn safe_path_segment(value: &str) -> String {
    value
        .chars()
        .map(|ch| {
            if ch.is_ascii_alphanumeric() || matches!(ch, '-' | '_' | '.') {
                ch
            } else {
                '_'
            }
        })
        .collect()
}

fn now_unix_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_secs())
        .unwrap_or(0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::package::{DependencySpec, PackageManifest};
    use std::env;
    use std::thread;

    #[test]
    fn publish_fetch_and_download_round_trip_over_http() {
        let root = test_dir("registry-http");
        let archive_path = root.join("demo.tqpkg");
        fs::write(&archive_path, b"talqor-demo-archive").unwrap();

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let server = RegistryServer::new(root.join("registry"));
        let handle = thread::spawn(move || server.serve_requests(listener, 5).unwrap());

        let mut manifest = PackageManifest::new("demo").unwrap();
        manifest
            .add_dependency("json", DependencySpec::version("^1.0"))
            .unwrap();

        let client = RegistryClient::new(format!("http://{}", addr)).unwrap();
        let response = client
            .publish(
                &manifest,
                &archive_path,
                "sha256:demo",
                Some("Demo package"),
            )
            .unwrap();
        assert!(response.accepted);
        assert_eq!(response.package, "demo");

        let index = client.fetch_index().unwrap();
        assert_eq!(index.packages.len(), 1);
        assert_eq!(index.packages[0].latest_version, "0.1.0");

        let record = client.fetch_package("demo").unwrap();
        assert_eq!(record.releases.len(), 1);
        assert_eq!(record.releases[0].checksum, "sha256:demo");

        let release = client.resolve_release("demo", Some("^0.1")).unwrap();
        let bytes = client.download_release(&release).unwrap();
        assert_eq!(bytes, b"talqor-demo-archive");

        handle.join().unwrap();
        let _ = fs::remove_dir_all(root);
    }

    #[test]
    fn download_to_cache_writes_the_expected_archive_path() {
        let root = test_dir("registry-cache");
        let archive_path = root.join("science.tqpkg");
        fs::write(&archive_path, b"science-bytes").unwrap();

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let server = RegistryServer::new(root.join("registry"));
        let handle = thread::spawn(move || server.serve_requests(listener, 3).unwrap());

        let manifest = PackageManifest::new("science").unwrap();
        let client = RegistryClient::new(format!("http://{}", addr)).unwrap();
        client
            .publish(&manifest, &archive_path, "sha256:science", None)
            .unwrap();
        let release = client.resolve_release("science", None).unwrap();
        let cache = PackageCacheLayout::new(root.join("cache"));
        let cached_path = client.download_to_cache(&cache, &release).unwrap();

        assert_eq!(
            cached_path,
            root.join("cache")
                .join("archives")
                .join("science")
                .join("0.1.0.tqpkg")
        );
        assert_eq!(fs::read(&cached_path).unwrap(), b"science-bytes");

        handle.join().unwrap();
        let _ = fs::remove_dir_all(root);
    }

    #[test]
    fn version_matching_accepts_exact_and_prefix_requirements() {
        assert!(version_matches("1.2.3", "1.2.3"));
        assert!(version_matches("0.1.5", "^0.1"));
        assert!(version_matches("2.4.1", "2.4.*"));
        assert!(!version_matches("2.5.0", "~2.4"));
    }

    fn test_dir(label: &str) -> PathBuf {
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|duration| duration.as_nanos())
            .unwrap_or(0);
        let path = env::temp_dir().join(format!("talqor-cli-{}-{}", label, stamp));
        if path.exists() {
            fs::remove_dir_all(&path).unwrap();
        }
        fs::create_dir_all(&path).unwrap();
        path
    }
}
