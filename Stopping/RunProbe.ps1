# Use the existing local check build or a portable Lake build.
$ErrorActionPreference = 'Stop'
$work = [System.IO.Path]::GetFullPath((Join-Path $PSScriptRoot '../../../work'))
$bin = Join-Path $work 'lean-4.33.1-windows/bin'
$packages = Join-Path $work 'fc/.lake/packages'
$oldLeanPath = $env:LEAN_PATH
Push-Location -LiteralPath $PSScriptRoot
try {
    if ((Test-Path -LiteralPath (Join-Path $bin 'lean.exe')) -and
        (Test-Path -LiteralPath (Join-Path $work 'convex-stop/PrefixShift.olean'))) {
        $parts = foreach ($folder in @('convex-stop','convex-extract','convex-uniform',
            'convex-real','convex-next','convex-single','convex-three')) {
            Join-Path $work $folder
        }
        foreach ($dir in (Get-ChildItem -LiteralPath $packages -Directory)) {
            $lib = Join-Path $dir.FullName '.lake/build/lib/lean'
            if (Test-Path -LiteralPath $lib) { $parts += $lib }
        }
        $env:LEAN_PATH = $parts -join ';'
        & (Join-Path $bin 'lean.exe') --run ProbeDemo.lean @args
    } else {
        & lake env lean --run ProbeDemo.lean @args
    }
    $rc = $LASTEXITCODE
} finally {
    $env:LEAN_PATH = $oldLeanPath
    Pop-Location
}
exit $rc
