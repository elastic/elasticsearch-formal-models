#!/bin/sh
# Check that the interesting paths are reachable: every probe in Probes.tla
# must come back REACHED. A probe that is not reached runs its whole (small)
# configuration first, which takes a few minutes.
#   ./probes.sh
cd "$(dirname "$0")"
tmp=${TLC_TMP:-${TMPDIR:-/tmp}/rtg-lvm-tlc}
mkdir -p out cfg "$tmp"

NONE=inv=-TypeOK,-GetCorrect,-PlanSeesTruth,-LastUnsafeGenCommitted,-WaitGenAnnounced,-MissMeansSearchable,-ArchiveMinDeleteTimestampExact,-OldEmptyOutsideRefresh,-MinSafeGenerationBound

probe() { # base config, probe name
    sed -e '/^INVARIANTS/d' "cfg/$1.cfg" > "cfg/probe.cfg"
    printf 'INVARIANT %s\n' "$2" >> "cfg/probe.cfg"
    rm -rf "$tmp/probe"
    java -XX:+UseParallelGC -Xmx${TLC_HEAP:-8g} -cp "${TLA2TOOLS:-tla2tools.jar}" tlc2.TLC -workers ${TLC_WORKERS:-8} \
        -noGenerateSpecTE -metadir "$tmp/probe" -config cfg/probe.cfg Probes.tla > "out/probe-$2.out" 2>&1
    if grep -q "is violated" "out/probe-$2.out"; then
        echo "$2: REACHED in $(grep -c '^State ' "out/probe-$2.out") steps ($1)"
    else
        echo "$2: NOT REACHED ($1)"
    fi
}

python3 mkcfg.py probe-stateless $NONE
python3 mkcfg.py probe-stateful stateless=false seq=3 gets=rtg,upd $NONE
python3 mkcfg.py probe-late shards=1 late=1 atomic=put,mark,delete,enforce,merge $NONE
python3 mkcfg.py probe-relocation relocation=true atomic=all $NONE

for p in GetWaitsForNewerGeneration GetFlushes GetSkipsFlush GetRefreshesIfNeeded GetHitsArchive \
         StaleArchiveEntryUnderTombstone PruneByUidLockHolder TombstonePruned ArchiveBucketMerged \
         ArchiveNeedsTwoCommits WriterRefreshes WriteThroughMovedLookup EnforceOwedAtRefresh; do
    probe probe-stateless $p
done
probe probe-stateful IndexUnrecorded
probe probe-late ShardStartsUnnotified
probe probe-relocation CommitAboveBound

rm -f cfg/probe.cfg cfg/probe-stateless.cfg cfg/probe-stateful.cfg cfg/probe-late.cfg cfg/probe-relocation.cfg
rm -rf "$tmp/probe"
