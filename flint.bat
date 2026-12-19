@echo off
chcp 65001 >nul
setlocal
set "PY=python"
where python >nul 2>nul || set "PY=py"
if not "%PY%"=="python" if not exist "%PY%" (
  if exist "C:/Users/13918/.workbuddy-ai/binaries/python/envs/default/Scripts/python.exe" set "PY=C:/Users/13918/.workbuddy-ai/binaries/python/envs/default/Scripts/python.exe"
)
echo ==== Flint 演示：验证 5 个通过的示例 ====
for %%f in (safe_div gcd count bounds abs) do (
  echo.
  echo ---- examples\%%f.fl ----
  "%PY%" "%~dp0flint.py" run "%~dp0examples\%%f.fl"
)
echo.
echo ==== 验证 5 个应被拒绝的示例 ====
for %%f in (reject_overflow reject_div_zero reject_bounds reject_ensures reject_requires) do (
  echo.
  echo ---- examples\%%f.fl ----
  "%PY%" "%~dp0flint.py" check "%~dp0examples\%%f.fl"
)
echo.
echo ==== 测试套件 ====
"%PY%" "%~dp0tests\test_flint.py" | findstr /C:"passed:"
echo.
pause
