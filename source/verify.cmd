@echo off
setlocal
pushd "%~dp0"
if exist "%LOCALAPPDATA%\codex-math-tools\lean-4.19.0-windows\bin\lean.exe" set "PATH=%LOCALAPPDATA%\codex-math-tools\lean-4.19.0-windows\bin;%PATH%"
lean --version || goto failed
lake build || goto failed
lake env lean -t 0 Packing.lean || goto failed
lake env lean --run scripts/Replay.lean || goto failed
popd
exit /b 0
:failed
popd
exit /b 1
