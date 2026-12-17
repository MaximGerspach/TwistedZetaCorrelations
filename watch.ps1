<#
  Rebuild automatically whenever a .lean file changes, writing every result to
  logs\build.log.  Leave this running in a terminal while you and Claude work:

      powershell -ExecutionPolicy Bypass -File .\watch.ps1

  Then Claude can edit a proof file and read the fresh build.log a few seconds
  later, with no copy-pasting in between.  Ctrl+C to stop.
#>
$root = Split-Path -Parent $MyInvocation.MyCommand.Definition
Set-Location $root
$env:Path = "$env:USERPROFILE\.elan\bin;$env:Path"
New-Item -ItemType Directory -Force -Path (Join-Path $root 'logs') | Out-Null
$log = Join-Path $root 'logs\build.log'

function Get-Stamp {
    $files = Get-ChildItem -Path $root -Filter *.lean -Recurse -File |
             Where-Object { $_.FullName -notmatch '\\\.lake\\' }
    ($files | ForEach-Object { "$($_.FullName)|$($_.LastWriteTimeUtc.Ticks)" }) -join ';'
}

Write-Host "Watching *.lean in $root  (Ctrl+C to stop)" -ForegroundColor Cyan
$last = ''
while ($true) {
    $now = Get-Stamp
    if ($now -ne $last) {
        $last = $now
        Start-Sleep -Milliseconds 400          # let the editor finish writing
        Write-Host "`n--- rebuilding $(Get-Date -Format 'HH:mm:ss') ---" -ForegroundColor Cyan
        "=== lake build started $(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') ===" | Out-File $log -Encoding utf8
        & lake build 2>&1 | Tee-Object -FilePath $log -Append
        $code = $LASTEXITCODE
        "=== lake build finished, exit code $code ===" | Out-File $log -Append -Encoding utf8
        if ($code -eq 0) { Write-Host "OK" -ForegroundColor Green } else { Write-Host "errors" -ForegroundColor Red }
        $last = Get-Stamp
    }
    Start-Sleep -Seconds 2
}
