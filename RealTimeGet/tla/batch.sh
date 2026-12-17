#!/bin/sh
# Run several configurations one after another: ./batch.sh <log-name> <cfg-name>...
# Summary lines go to out/<log-name>.log.
cd "$(dirname "$0")"
log=out/$1.log; shift
mkdir -p out
: > "$log"
for name in "$@"; do
    echo "== $name $(date +%H:%M:%S)" >> "$log"
    ./tlc.sh "$name" >> "$log" 2>&1
    rm -rf "${TLC_TMP:-${TMPDIR:-/tmp}/rtg-lvm-tlc}/$name"
done
echo "== done $(date +%H:%M:%S)" >> "$log"
