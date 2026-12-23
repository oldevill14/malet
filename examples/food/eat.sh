#!/bin/sh
# stdin -> wish.txt -> app -> answer.txt -> stdout.  EAT = command that runs the app, DATA = where the journal lives
box=$(mktemp -d) && cat > "$box/wish.txt" &&
$EAT --grant box="$box" --grant db="$DATA/journal" --grant t=clock --grant dice=random --grant by=me --log "$DATA/log" && cat "$box/answer.txt"
