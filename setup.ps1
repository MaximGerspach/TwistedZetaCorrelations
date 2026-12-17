<#
  LeanAI - one-time setup for Lean 4 + Mathlib on Windows.

  Run from PowerShell in this folder:
      powershell -ExecutionPolicy Bypass -File .\setup.ps1

  Everything it prints is also written to logs\setup.log, which Claude can read
  directly from this folder if something goes wrong.

  Expect 15-40 minutes, almost all of it downloading Mathlib's prebuilt cache.
#>

$ErrorActionPreference = 'Continue'
$root = Split-Path -Parent $MyInvocation.MyCommand.Definition
Set-Location $root
New-Item -ItemType Directory -Force -Path (Join-Path $root 'logs') | Out-Null
Start-Transcript -Path (Join-Path $root 'logs\setup.log') -Force | Out-Null

function Step($msg) { Write-Host ""; Write-Host "=== $msg ===" -ForegroundColor Cyan }
function Fail($msg) { Write-Host "FAILED: $msg" -ForegroundColor Red; Stop-Transcript | Out-Null; exit 1 }

Step "0. Checking git"
if (-not (Get-Command git -ErrorAction SilentlyContinue)) {
    if (Get-Command winget -ErrorAction SilentlyContinue) {
        Write-Host "git not found - installing Git for Windows via winget..."
        winget install --id Git.Git -e --source winget --accept-source-agreements --accept-package-agreements
        $env:Path = "$env:ProgramFiles\Git\cmd;$env:Path"
    }
}
if (-not (Get-Command git -ErrorAction SilentlyContinue)) {
    Fail "git is required. Install Git for Windows from https://git-scm.com/download/win, reopen PowerShell, and rerun this script."
}
git --version

Step "1. Installing elan (the Lean version manager)"
$elanBin = Join-Path $env:USERPROFILE '.elan\bin'
if (-not (Test-Path (Join-Path $elanBin 'elan.exe'))) {
    $tmp = Join-Path $env:TEMP 'elan-install'
    New-Item -ItemType Directory -Force -Path $tmp | Out-Null
    $zip = Join-Path $tmp 'elan.zip'
    Write-Host "Downloading elan..."
    [Net.ServicePointManager]::SecurityProtocol = [Net.SecurityProtocolType]::Tls12
    Invoke-WebRequest -Uri 'https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-pc-windows-msvc.zip' -OutFile $zip -UseBasicParsing
    Expand-Archive -Path $zip -DestinationPath $tmp -Force
    & (Join-Path $tmp 'elan-init.exe') -y --default-toolchain none
} else {
    Write-Host "elan already installed."
}
$env:Path = "$elanBin;$env:Path"
if (-not (Get-Command elan -ErrorAction SilentlyContinue)) { Fail "elan not on PATH after install." }
elan --version

Step "2. Fetching Mathlib and dependencies at the revisions pinned in lake-manifest.json"
Write-Host "First run clones roughly 2 GB of git repos. Several minutes of silence is normal."
lake exe cache get
if ($LASTEXITCODE -ne 0) {
    Write-Host "First attempt failed. Re-resolving dependencies and retrying..." -ForegroundColor Yellow
    lake update
    if ($LASTEXITCODE -ne 0) { Fail "lake update failed - see above." }
    lake exe cache get
    if ($LASTEXITCODE -ne 0) { Fail "Could not download Mathlib's build cache. Check your connection to lakecache.blob.core.windows.net (VPNs and some corporate proxies block it) and rerun this script." }
}

Step "3. Building the project"
lake build
$buildExit = $LASTEXITCODE

Step "4. VS Code extension"
if (Get-Command code -ErrorAction SilentlyContinue) {
    code --install-extension leanprover.lean4 --force
} else {
    Write-Host "VS Code CLI ('code') not found."
    Write-Host "Install VS Code from https://code.visualstudio.com/ , then install the"
    Write-Host "extension named 'lean4' by leanprover from the Extensions pane."
}

Write-Host ""
if ($buildExit -eq 0) {
    Write-Host "SETUP COMPLETE. Open this folder in VS Code and open LeanAI\Basic.lean." -ForegroundColor Green
} else {
    Write-Host "Setup finished but 'lake build' reported errors (exit $buildExit)." -ForegroundColor Yellow
    Write-Host "Tell Claude to read logs\setup.log."
}
Stop-Transcript | Out-Null
