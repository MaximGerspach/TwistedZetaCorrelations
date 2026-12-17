<#
  Check that the agreed statements have not been changed.

      powershell -ExecutionPolicy Bypass -File .\verify-statement.ps1

  Compares each frozen statement file in LeanAI\TwistedCorrelations with the SHA-256
  recorded next to it when it was frozen:
    Statement.lean    (the main theorem)         against Statement.sha256
    Corollaries.lean  (Corollaries 1.3 and 1.4)  against Corollaries.sha256
  Line endings are ignored, so an editor that converts them does not raise a false alarm.
#>
$root = Split-Path -Parent $MyInvocation.MyCommand.Definition
$dir = Join-Path $root 'LeanAI\TwistedCorrelations'
$failed = $false

foreach ($name in 'Statement', 'Corollaries') {
    $text = [IO.File]::ReadAllText((Join-Path $dir "$name.lean")).Replace("`r`n", "`n")
    $sha = [Security.Cryptography.SHA256]::Create()
    $bytes = $sha.ComputeHash((New-Object Text.UTF8Encoding $false).GetBytes($text))
    $now = -join ($bytes | ForEach-Object { $_.ToString('x2') })
    $frozen = ([IO.File]::ReadAllText((Join-Path $dir "$name.sha256")) -split '\s+')[0]

    if ($now -eq $frozen) {
        Write-Host "OK - $name.lean is the frozen one ($now)." -ForegroundColor Green
    } else {
        Write-Host "CHANGED - $name.lean differs from the frozen version." -ForegroundColor Red
        Write-Host "  frozen: $frozen"
        Write-Host "  now:    $now"
        $failed = $true
    }
}

if ($failed) { exit 1 }
exit 0
