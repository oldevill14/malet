@echo off
rem Starts food.exe from the folder of this file and keeps the window open. What was picked is in food.journal beside it.
:again
"%~dp0food.exe" --grant me=term --grant "db=%~dp0food.journal" --grant t=clock --grant dice=random --grant by=me
echo.
echo Press any key to ask again, or close this window.
pause >nul
goto again
