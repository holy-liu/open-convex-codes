# Launch the actual Lean code from this workspace, or from a configured Lake project.
$ErrorActionPreference = 'Stop'
$localWork = [System.IO.Path]::GetFullPath((Join-Path $PSScriptRoot '../../../work'))
$bin = Join-Path $localWork 'lean-4.33.1-windows/bin'
$packages = Join-Path $localWork 'fc/.lake/packages'
$oldLeanPath = $env:LEAN_PATH
Push-Location -LiteralPath $PSScriptRoot
try {
    if ((Test-Path -LiteralPath (Join-Path $bin 'lean.exe')) -and (Test-Path -LiteralPath $packages)) {
        $parts = foreach ($dir in (Get-ChildItem -LiteralPath $packages -Directory)) {
            $lib = Join-Path $dir.FullName '.lake/build/lib/lean'
            if (Test-Path -LiteralPath $lib) { $lib }
        }
        $env:LEAN_PATH = $parts -join ';'
        & (Join-Path $bin 'lean.exe') --run Neural.lean @args
    } else {
        & lake env lean --run Neural.lean @args
    }
    $rc = $LASTEXITCODE
} finally {
    $env:LEAN_PATH = $oldLeanPath
    Pop-Location
}
exit $rc

