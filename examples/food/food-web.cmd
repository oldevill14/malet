@echo off
rem Starts food-web.exe from the folder of this file and opens the page in the browser. The page lives as long as this window.
rem What was picked is in food-web.journal beside it. If another program uses the port, change the number here.
set PORT=8080
start "" /b cmd /c "ping -n 2 127.0.0.1 >nul & start http://127.0.0.1:%PORT%/"
echo The page is http://127.0.0.1:%PORT%/   Close this window to stop.
"%~dp0food-web.exe" --grant "db=%~dp0food-web.journal" --grant dice=random --grant g=gate --grant out=%PORT%
echo.
echo The page has ended. Press any key to close this window.
pause >nul
