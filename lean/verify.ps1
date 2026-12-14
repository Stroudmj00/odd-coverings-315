# PowerShell convenience entry point. The default is the complete proof.
[CmdletBinding()]
param([string]$Lean = 'lean', [switch]$RequireComplete, [switch]$ComponentsOnly,
      [switch]$Replay, [string]$Python = 'python')
$ErrorActionPreference = 'Stop'
if ($ComponentsOnly -and ($RequireComplete -or $Replay)) {
    throw 'A component-only check does not establish the full theorem.'
}
$options = @('-B', (Join-Path $PSScriptRoot 'verify.py'), '--lean', $Lean)
if ($ComponentsOnly) { $options += '--components-only' }
if ($Replay) { $options += '--replay' }
& $Python @options
if ($LASTEXITCODE -ne 0) { throw "Lean verification failed with exit code $LASTEXITCODE." }
