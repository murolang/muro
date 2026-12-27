# Smoke the Windows x86_64 muro binary from release.yml.
#
# Verifies the SHA-256 checksum, runs the binary with a stripped PATH so a
# host Erlang or Elixir cannot satisfy it, and checks --version, built-in
# check, examples/half_ok.muro (with both slash forms), a std: library book,
# and emit --backend rust.
#
# Usage: pwsh -File scripts/release-windows-smoke.ps1 DIST_DIR
param(
    [Parameter(Mandatory = $true, Position = 0)]
    [string]$DistDir
)

$ErrorActionPreference = "Stop"
if (Get-Variable -Name PSNativeCommandUseErrorActionPreference -ErrorAction SilentlyContinue) {
    $PSNativeCommandUseErrorActionPreference = $false
}

$dist = (Resolve-Path -LiteralPath $DistDir).Path
$matches = @(Get-ChildItem -LiteralPath $dist -Filter "muro-*-windows-x86_64.exe" -File)
if ($matches.Count -ne 1) {
    Write-Error "expected one Windows binary in $dist, found $($matches.Count)"
    exit 1
}

$src = $matches[0].FullName
$name = $matches[0].Name
$sumFile = "$src.sha256"
if (-not (Test-Path -LiteralPath $sumFile -PathType Leaf)) {
    Write-Error "missing checksum file: $sumFile"
    exit 1
}

$expectedHash = ((Get-Content -LiteralPath $sumFile -Raw).Trim() -split '\s+')[0].ToLowerInvariant()
$actualHash = (Get-FileHash -LiteralPath $src -Algorithm SHA256).Hash.ToLowerInvariant()
if ($actualHash -ne $expectedHash) {
    Write-Error "checksum mismatch for ${name}: expected $expectedHash, got $actualHash"
    exit 1
}

function Invoke-Muro {
    param(
        [string]$Exe,
        [string[]]$Arguments
    )

    $output = & $Exe @Arguments
    $code = $LASTEXITCODE
    $text = ($output | Out-String)
    if ($text.Length -gt 0) {
        Write-Host $text.TrimEnd()
    }
    if ($code -ne 0) {
        Write-Error ("command failed (exit $code): $Exe " + ($Arguments -join " "))
        exit 1
    }
    return $text
}

$work = Join-Path ([System.IO.Path]::GetTempPath()) ("muro-win-smoke-" + [System.Guid]::NewGuid().ToString("N"))
New-Item -ItemType Directory -Path $work -Force | Out-Null

$savedPath = $env:PATH
$savedTemp = $env:TEMP
$savedTmp = $env:TMP
$savedNoUpdate = $env:MURO_NO_UPDATE_CHECK

try {
    $muro = Join-Path $work "muro.exe"
    Copy-Item -LiteralPath $src -Destination $muro

    $sysRoot = $env:SystemRoot
    $env:PATH = "$sysRoot\System32;$sysRoot;$sysRoot\System32\Wbem;$sysRoot\System32\WindowsPowerShell\v1.0"
    $env:TEMP = $work
    $env:TMP = $work
    $env:MURO_NO_UPDATE_CHECK = "1"

    if (Get-Command erl -ErrorAction SilentlyContinue) {
        Write-Error "erl is still on stripped PATH"
        exit 1
    }
    if (Get-Command elixir -ErrorAction SilentlyContinue) {
        Write-Error "elixir is still on stripped PATH"
        exit 1
    }

    Write-Host "SMOKE $name on Windows (stripped PATH)"

    $verOut = Invoke-Muro -Exe $muro -Arguments @("--version")
    if ($verOut -notmatch "(?m)^Muro v") {
        Write-Error "unexpected --version output: $verOut"
        exit 1
    }

    $accept = "All terms check. Design rule: evidence never becomes a run."

    $builtinOut = Invoke-Muro -Exe $muro -Arguments @("check")
    if (-not $builtinOut.Contains($accept)) {
        Write-Error "built-in check did not accept"
        exit 1
    }

    $exampleOut = Invoke-Muro -Exe $muro -Arguments @("check", "examples/half_ok.muro")
    if (-not $exampleOut.Contains($accept)) {
        Write-Error "examples/half_ok.muro did not check"
        exit 1
    }

    $exampleBackslashOut = Invoke-Muro -Exe $muro -Arguments @("check", "examples\half_ok.muro")
    if (-not $exampleBackslashOut.Contains($accept)) {
        Write-Error "examples\half_ok.muro did not check"
        exit 1
    }

    $utf8NoBom = [System.Text.UTF8Encoding]::new($false)

    $useStd = Join-Path $work "use_std.muro"
    [System.IO.File]::WriteAllText($useStd, "import `"std:bool.muro`"`ndef n : run Bool := not false`n", $utf8NoBom)
    $stdOut = Invoke-Muro -Exe $muro -Arguments @("check", $useStd)
    if (-not $stdOut.Contains($accept)) {
        Write-Error "std smoke did not accept use_std.muro"
        exit 1
    }

    $one = Join-Path $work "one.muro"
    [System.IO.File]::WriteAllText($one, "def one : run Nat := 0`n", $utf8NoBom)
    $null = Invoke-Muro -Exe $muro -Arguments @("emit", $one, "--backend", "rust")
    $oneRs = Join-Path $work "one.rs"
    if (-not (Test-Path -LiteralPath $oneRs -PathType Leaf) -or (Get-Item -LiteralPath $oneRs).Length -eq 0) {
        Write-Error "emit --backend rust did not write $oneRs"
        exit 1
    }

    Write-Host "smoked $name on Windows"
    if ($env:GITHUB_STEP_SUMMARY) {
        Add-Content -LiteralPath $env:GITHUB_STEP_SUMMARY -Value "- windows: ``$name`` on ``windows-latest`` with a stripped PATH"
    }
}
finally {
    $env:PATH = $savedPath
    $env:TEMP = $savedTemp
    $env:TMP = $savedTmp
    if ($null -eq $savedNoUpdate) {
        Remove-Item Env:MURO_NO_UPDATE_CHECK -ErrorAction SilentlyContinue
    } else {
        $env:MURO_NO_UPDATE_CHECK = $savedNoUpdate
    }
    Remove-Item -LiteralPath $work -Recurse -Force -ErrorAction SilentlyContinue
}
