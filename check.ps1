<#
  Build the project once and write the full result to logs\build.log.

      powershell -ExecutionPolicy Bypass -File .\check.ps1

  Claude reads logs\build.log directly from this folder, so after running this
  you can just say "check the log" instead of pasting errors.
#>
$root = Split-Path -Parent $MyInvocation.MyCommand.Definition
Set-Location $root
$env:Path = "$env:USERPROFILE\.elan\bin;$env:Path"
New-Item -ItemType Directory -Force -Path (Join-Path $root 'logs') | Out-Null
$log = Join-Path $root 'logs\build.log'

"=== lake build started $(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') ===" | Out-File $log -Encoding utf8
& lake build 2>&1 | Tee-Object -FilePath $log -Append
$code = $LASTEXITCODE
"=== lake build finished, exit code $code ===" | Out-File $log -Append -Encoding utf8
if ($code -eq 0) { Write-Host "OK - no errors." -ForegroundColor Green }
else { Write-Host "Errors: see logs\build.log" -ForegroundColor Red }
exit $code
