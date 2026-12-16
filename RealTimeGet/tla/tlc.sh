#!/bin/sh
# Model-check one configuration: ./tlc.sh <name> [extra TLC args]
# Reads cfg/<name>.cfg, writes out/<name>.out. TLC's scratch state goes to $TLC_TMP.
# tla2tools.jar is looked for here unless $TLA2TOOLS says where it is.
set -u
cd "$(dirname "$0")"
name=$1; shift
tmp=${TLC_TMP:-${TMPDIR:-/tmp}/rtg-lvm-tlc}
mkdir -p out "$tmp"
rm -rf "$tmp/$name"
java -XX:+UseParallelGC -Xmx${TLC_HEAP:-12g} -cp "${TLA2TOOLS:-tla2tools.jar}" tlc2.TLC \
    -workers ${TLC_WORKERS:-8} -noGenerateSpecTE -metadir "$tmp/$name" -config "cfg/$name.cfg" "$@" \
    ${TLC_MODULE:-RealTimeGet.tla} > "out/$name.out" 2>&1
rc=$?
grep -E "is violated|Error:|distinct states found, 0 states left|Finished in" "out/$name.out" | sed "s/^/$name: /"
exit $rc
