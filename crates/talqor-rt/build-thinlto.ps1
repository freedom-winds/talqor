param(
    [string]$OutputDirectory = "target/runtime-lto",
    [string]$Target = "",
    [string]$BuildDirectory = "",
    [string]$Features = "",
    [switch]$RuntimeCounters = $false
)

$ErrorActionPreference = "Stop"
$repoRoot = (Resolve-Path (Join-Path $PSScriptRoot "../..")).Path
Push-Location $repoRoot
try {
    if ([string]::IsNullOrWhiteSpace($Target)) {
        $Target = ((rustc -vV | Select-String '^host: ').Line -replace '^host: ', '').Trim()
    }
    if ([string]::IsNullOrWhiteSpace($Target)) {
        throw "rustc -vV did not report a host target"
    }

    $targetKey = $Target.ToUpperInvariant().Replace('-', '_')
    $rustflagsName = "CARGO_TARGET_${targetKey}_RUSTFLAGS"
    $oldRustflags = [Environment]::GetEnvironmentVariable($rustflagsName)
    $oldTargetDir = $env:CARGO_TARGET_DIR
    $buildDir = if ([string]::IsNullOrWhiteSpace($BuildDirectory)) {
        Join-Path $repoRoot "target/runtime-lto-build"
    }
    elseif ([IO.Path]::IsPathRooted($BuildDirectory)) {
        [IO.Path]::GetFullPath($BuildDirectory)
    }
    else {
        [IO.Path]::GetFullPath((Join-Path $repoRoot $BuildDirectory))
    }
    $featureList = [System.Collections.Generic.List[string]]::new()
    if (-not [string]::IsNullOrWhiteSpace($Features)) {
        foreach ($f in ($Features -split '[,\s]+')) {
            $trimmed = $f.Trim()
            if (-not [string]::IsNullOrWhiteSpace($trimmed) -and -not $featureList.Contains($trimmed)) {
                $featureList.Add($trimmed)
            }
        }
    }
    if ($RuntimeCounters -and -not $featureList.Contains('runtime-counters')) {
        $featureList.Add('runtime-counters')
    }
    $effectiveFeatures = ($featureList -join ',')
    $hasRuntimeCounters = $featureList.Contains('runtime-counters')

    [Environment]::SetEnvironmentVariable(
        $rustflagsName,
        "-Clinker-plugin-lto -Cembed-bitcode=yes -Copt-level=2"
    )
    $env:CARGO_TARGET_DIR = $buildDir
    try {
        # An explicit --target keeps linker-plugin flags away from host build
        # scripts, which must remain ordinary native executables.
        $cargoArgs = @('build', '--locked', '-p', 'talqor-rt', '--release', '--target', $Target)
        if (-not [string]::IsNullOrWhiteSpace($effectiveFeatures)) {
            $cargoArgs += @('--features', $effectiveFeatures)
        }
        & cargo @cargoArgs
        if ($LASTEXITCODE -ne 0) { throw "cargo build failed with exit code $LASTEXITCODE" }
    }
    finally {
        [Environment]::SetEnvironmentVariable($rustflagsName, $oldRustflags)
        $env:CARGO_TARGET_DIR = $oldTargetDir
    }

    $sourceName = if ($Target -like '*windows-msvc*') { 'talqor_rt.lib' } else { 'libtalqor_rt.a' }
    $artifactName = if ($Target -like '*windows-msvc*') { 'talqor_rt_thinlto.lib' } else { 'libtalqor_rt_thinlto.a' }
    $source = Join-Path $buildDir "$Target/release/$sourceName"
    if (-not (Test-Path -LiteralPath $source -PathType Leaf)) {
        throw "cargo did not produce expected runtime archive: $source"
    }

    $outputDir = if ([IO.Path]::IsPathRooted($OutputDirectory)) {
        [IO.Path]::GetFullPath($OutputDirectory)
    }
    else {
        [IO.Path]::GetFullPath((Join-Path $repoRoot $OutputDirectory))
    }
    New-Item -ItemType Directory -Force -Path $outputDir | Out-Null
    $artifact = Join-Path $outputDir $artifactName
    Copy-Item -LiteralPath $source -Destination $artifact -Force

    $rustcVerbose = (rustc -vV) -join "`n"
    $rustcVersion = ($rustcVerbose -split "`n" | Select-Object -First 1).Trim()
    $rustcLlvm = (($rustcVerbose -split "`n" | Select-String '^LLVM version: ').Line -replace '^LLVM version: ', '').Trim()
    $sha256 = (Get-FileHash -Algorithm SHA256 -LiteralPath $artifact).Hash.ToLowerInvariant()
    $stem = [IO.Path]::GetFileNameWithoutExtension($artifact)
    $manifestPath = Join-Path $outputDir "$stem.manifest.json"
    $manifest = [ordered]@{
        format_version = 1
        artifact_kind = 'rust-linker-plugin-thinlto'
        artifact = [IO.Path]::GetFileName($artifact)
        artifact_sha256 = $sha256
        target = $Target
        rustc_version = $rustcVersion
        rustc_llvm_version = $rustcLlvm
        cargo_version = ((cargo -V) -join '').Trim()
        rustflags = @('-Clinker-plugin-lto', '-Cembed-bitcode=yes', '-Copt-level=2')
        runtime_counters = $hasRuntimeCounters
        cargo_command = $(if ([string]::IsNullOrWhiteSpace($effectiveFeatures)) { "cargo build --locked -p talqor-rt --release --target $Target" } else { "cargo build --locked -p talqor-rt --release --target $Target --features $effectiveFeatures" })
        cargo_lock_sha256 = (Get-FileHash -Algorithm SHA256 -LiteralPath (Join-Path $repoRoot 'Cargo.lock')).Hash.ToLowerInvariant()
    }
    $manifestJson = $manifest | ConvertTo-Json -Depth 4
    [IO.File]::WriteAllText($manifestPath, $manifestJson, [Text.UTF8Encoding]::new($false))

    Write-Output "runtime ThinLTO artifact: $artifact"
    Write-Output "runtime ThinLTO manifest: $manifestPath"
    Write-Output "runtime ThinLTO sha256: $sha256"
}
finally {
    Pop-Location
}
