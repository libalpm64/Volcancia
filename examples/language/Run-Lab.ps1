# Run from PowerShell 7 with x64 MinGW GCC and a Rust toolchain.
[CmdletBinding()]
param([switch]$SkipBuild)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Push-Location (Join-Path $PSScriptRoot '../..')
try {
    if (!$SkipBuild) {
        cargo build --locked --release --bin volcanica
        if ($LASTEXITCODE) { throw "Release build failed" }
    }
    $vc = (Resolve-Path 'target/release/volcanica.exe').Path
    $dir = Join-Path (Get-Location) ("target/vc-lab/run-" + [guid]::NewGuid().ToString("N"))
    New-Item -ItemType Directory -Path $dir | Out-Null
    Write-Host "Writing evidence to $dir"
    # Keep input and pass references local to this run.
    foreach ($name in 'clear','model','inspect','compare') {
        (Get-Content -LiteralPath "$PSScriptRoot/$name.vc" -Raw).Replace('../../target/vc-lab/', '').Replace('../passes/cleanup.vc','cleanup.vc') |
            Set-Content -LiteralPath "$dir/$name.vc" -Encoding utf8NoBOM -NoNewline
    }
    Copy-Item 'examples/passes/cleanup.vc','examples/programs/copy_and_hash.vc' -Destination $dir
    gcc -shared -nostdlib '-Wl,--export-all-symbols,-e,0,--no-insert-timestamp' -o "$dir/flags.dll" "$PSScriptRoot/flags.S"
    if ($LASTEXITCODE) { throw "Fixture build failed" }
    $hash = (Get-FileHash "$dir/flags.dll").Hash
    function Invoke-LabCheck([string]$Name) {
        $lines = & $vc @args
        if ($LASTEXITCODE) { throw "Volcanica failed on $Name" }
        $lines | Set-Content -LiteralPath "$dir/$Name" -Encoding utf8NoBOM
    }
    Invoke-LabCheck after.txt ir "$dir/flags.dll" clear_flags
    Invoke-LabCheck partial.json eval "$dir/inspect.vc" --json
    Invoke-LabCheck model.json verify "$dir/model.vc" --args '255,4' --json
    Invoke-LabCheck model-compile.json compile "$dir/model.vc" --args '255,4' --json --out "$dir/model.obj"
    $model = Get-Content "$dir/model-compile.json" -Raw | ConvertFrom-Json
    if ($model.target.original_equivalence -ne 'not_checked') { throw "Model evidence mislabeled" }
    Invoke-LabCheck strict.json verify "$dir/clear.vc" --args '10,15' --strict --json
    Invoke-LabCheck transform.json verify "$dir/compare.vc" --trials 64 --json
    Invoke-LabCheck clear.json compile "$dir/clear.vc" --strict --out "$dir/clear.obj" --optimize --json
    Invoke-LabCheck copy.json compile "$dir/copy_and_hash.vc" --args 9 --out "$dir/copy_and_hash.obj" --json
    & $vc compile "$dir/model.vc" --strict --out "$dir/rejected.obj" --json 2> "$dir/strict-rejection.json"
    if (!$LASTEXITCODE -or (Test-Path "$dir/rejected.obj")) { throw "Incomplete lift accepted" }
    $failure = Get-Content "$dir/strict-rejection.json" -Raw | ConvertFrom-Json
    if ($failure.status -ne 'failed' -or !($failure.errors -match 'bzhi')) { throw "Unexpected failure" }
    (Get-Content "$dir/clear.vc" -Raw).Replace('(~mask) & flags','mask & flags') |
        Set-Content "$dir/wrong.vc" -Encoding utf8NoBOM -NoNewline
    & $vc compile "$dir/wrong.vc" --args '0,0' --out "$dir/wrong.obj" --json 2> "$dir/counterexample.json"
    if (!$LASTEXITCODE -or (Test-Path "$dir/wrong.obj")) { throw "Invalid model accepted" }
    $mismatch = Get-Content "$dir/counterexample.json" -Raw | ConvertFrom-Json
    if (!($mismatch.errors -match 'original return mismatch')) { throw "Missing counterexample" }
    $proof = Get-Content "$dir/strict.json" -Raw | ConvertFrom-Json
    if ($proof.target.truth_table_rows -ne 4 -or $proof.execution.result -ne 5) { throw "Unexpected proof result" }
    if ((Get-FileHash "$dir/flags.dll").Hash -ne $hash) { throw "Input changed" }
    gcc -O2 "$PSScriptRoot/check.c" "$dir/clear.obj" "$dir/copy_and_hash.obj" -o "$dir/check.exe"
    if ($LASTEXITCODE) { throw "Harness link failed" }
    & "$dir/check.exe" | Tee-Object -FilePath "$dir/native.txt"
    if ($LASTEXITCODE) { throw "Native check failed" }
    Write-Output $dir
} finally {
    Pop-Location
}
