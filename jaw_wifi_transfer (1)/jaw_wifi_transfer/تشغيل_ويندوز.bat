@echo off
cd /d "%~dp0"
where py >nul 2>nul
if %errorlevel%==0 (
    py naqel_server.py
    goto :done
)
where python >nul 2>nul
if %errorlevel%==0 (
    python naqel_server.py
    goto :done
)
echo.
echo Python is not installed on this laptop yet.
echo Opening python.org/downloads - please install it and check 'Add python.exe to PATH'.
echo.
start https://www.python.org/downloads/
pause
:done
