# Real-time get and the live version map

A PlusCal/TLA+ model of how one shard's engine serves real-time gets, as
implemented on `elasticsearch` main at
[`795c88776b08`](https://github.com/elastic/elasticsearch/tree/795c88776b080480bab955e284c6ae64898420f5)
(2026-12-15). It covers indexing threads, real-time gets, refreshes, flushes,
tombstone pruning and the `LiveVersionMap`, in both flavours:

- **stateful**: `InternalEngine` with the no-op archive;
- **stateless**: `IndexEngine` with `StatelessLiveVersionMapArchive`, search
  shards that follow commits and acknowledge them, late-starting search shards
  and the source side of a primary relocation handoff.

The model follows the implementation, not a design. It puts a step boundary
wherever the code reads shared state and acts on it later without a lock that
covers both.

## The model

[`tla/RealTimeGet.tla`](tla/RealTimeGet.tla). Every label is one atomic step,
named for what it does, with a comment naming the code. State is named after
the Java fields (`maps.current.entries`, `minSafeGeneration`,
`lastUnsafeGenerationForGets`).

| Step | What happens | Code |
|---|---|---|
| **Writer** | | `InternalEngine#index`, `#delete` |
| `WriteStart` | take a permit; index: uid lock, `enforceSafeAccess`, `isUnsafe` check; delete: `enforceSafeAccess` only | `planIndexingAsPrimary`, `getVersionForWrite` |
| `DeleteLockUid` | delete: uid lock, `isUnsafe` check | `InternalEngine#delete` |
| `WriteRefreshUnsafeMap` | under `synchronized (versionMap)`: refresh if still unsafe | `getVersionForWrite` |
| `WriteEnforceSafeAccess` | `enforceSafeAccess`, leave the monitor | `getVersionForWrite` |
| `WriteResolveAndIndex` | resolve the current version, take a seqno, write to the `IndexWriter` | `resolveDocVersion`, `indexIntoLucene` |
| `WriteVersionMapRead` | the version map write up to its read of `maps` | `LiveVersionMap#put*UnderLock` |
| `WriteVersionMapApply` | the write through what was read | same |
| `WriteFinish` | mark the seqno processed, release the uid lock | `markSeqNoAsProcessed` |
| **Getter** | | `InternalEngine#get`, `#getFromTranslog`, `#getForUpdate` |
| `GetStart` | uid lock, unsynchronized unsafe check | `getVersionForRead` / `getVersionForWrite` |
| `GetMakeSafe` | under the monitor: skip the flush, or flush and refresh | `getVersionForRead` |
| `GetEnforceSafeAccess` | record the generation, `enforceSafeAccess`, leave the monitor | `getVersionForRead` |
| `GetLookup` | version map lookup, release the uid lock, decide how to answer | `getUnderLock`, `realtimeGetUnderLock`, `TransportGetFromTranslogAction` |
| `GetRefreshIfNeeded` | refresh (stateless: flush) unless the checkpoint covers the version | `refreshIfNeeded` |
| `GetReadInternalReader` | read through the indexing shard's internal reader | `getFromSearcher` |
| `GetWaitOnSearchShard` | the search shard waits for the generation and reads its commit | `TransportGetAction`, `waitForPrimaryTermAndGeneration` |
| `GetReturned` | the answer is out | |
| **Refresh** (procedure) | | `InternalEngine#refresh` |
| `RefreshBefore` | `maps = maps.buildTransitionMap()` | `LiveVersionMap#beforeRefresh` |
| `RefreshReopen` | open the new reader | `ReferenceManager#doMaybeRefresh` |
| `RefreshAfter` | hand `old` to the archive, drop it from `maps` | `LiveVersionMap#afterRefresh`, `StatelessLiveVersionMapArchive#afterRefresh` |
| `RefreshArchiveMerge` | `existing.merge(old)` outside the archive's mutex | `StatelessLiveVersionMapArchive#afterRefresh` |
| `RefreshPruneOwnTombstone` | prune the tombstone of the uid this thread holds | `maybePruneDeletes` |
| **Flush** (procedure) | | `InternalEngine#flushHoldingLock` |
| `FlushStart` | flush lock, `preCommitSegmentGeneration` | |
| `FlushCommit` | `IndexWriter#commit`; the routing table is read | `StatelessCommitService#onCommitCreation` |
| `FlushAppendCommit` | the commit is appended and announced; then the flush's refresh | `onCommitCreation`, `appendCommit` |
| `FlushFinish` | `lastCommittedSegmentInfos`, release the flush lock | |
| **Handoff** | | `StatelessPrimaryRelocationSourceService` |
| `HandoffAcquirePermits` | every primary operation permit is held | `IndexShard#relocated` |
| `HandoffFinalFlush` | the final flush | `finalFlushOrHollow` |
| `HandoffPinUploadBound` | `maxGenerationToUpload` is pinned | `StatelessCommitService#markRelocating` |
| **Environment** | | |
| `EnvironmentStep` | a search shard starts; a search shard moves to a newer commit; a notification is answered by all recipients; a tombstone is pruned | `registerCommitForUnpromotableRecovery`, `SearchEngine#onCommitNotification`, `afterUnpromotablesRefreshed`, `LiveVersionMap#pruneTombstones` |
| `BackgroundRefresh`, `BackgroundFlush` | refresh and flush forever | scheduled refresh, refresh and flush APIs, indexing buffer |

### Constants

| Constant | Meaning |
|---|---|
| `Docs`, `Writers`, `Getters`, `SearchShards` | Model-value sets: document ids, indexing threads, get threads, search shards. |
| `LateShards` | The search shards that are not started at the beginning. |
| `MaxSeqNo`, `MaxGen` | Number of write operations and of commits explored. |
| `Stateless` | `FALSE`: `InternalEngine` with the no-op archive. `TRUE`: `IndexEngine`, the archive and the search shards. |
| `WriteKinds` | Subset of `{"index", "append", "delete"}`: explicit id, auto-generated id on the append-only path, delete by id. |
| `GetKinds` | Subset of `{"rtg", "upd"}`: a GET, and the read an update does on the primary (`getForUpdate`). |
| `BgRefresh`, `BgFlush` | A thread that refreshes, and one that flushes, forever. |
| `Relocation` | A primary relocation handoff starts on the shard at some point. |

Three more select variants; their defaults are the code as written.

- `Atomic` (default `{}`): read-then-write sequences to treat as one step.
  `"put"`, `"mark"` and `"delete"` are the read of `maps` and the write that
  follows in `putIndexUnderLock`, `maybePutIndexUnderLock` and
  `putDeleteUnderLock`; `"enforce"` the same in `enforceSafeAccess`; `"merge"`
  the synchronized block of the archive's `afterRefresh` and the
  `existing.merge(old)` after it; `"append"` the routing table read and
  `appendCommit` in `onCommitCreation`.
- `AboveBoundAnswered` (default `TRUE`): a commit above the relocation upload
  bound is reported to the archive as answered by the search shards, as
  `maybeSendNewCommitNotification` does. `FALSE` leaves that report out.
- `Bugs` (default `{}`): deliberately wrong variants, to check that the
  invariants catch them: `"noPlusOne"`, `"maybePutInStateless"`,
  `"pruneIgnoresArchive"`, `"noBumpOnSkip"`, `"archiveBeforeTombstones"`,
  `"noRefreshIfNeeded"`.

### Properties

| Invariant | Meaning |
|---|---|
| `GetCorrect` | A get returns the document as left by an operation no older than the last one that had returned when the get took the uid lock. Not found only if nothing had returned or a delete came at or after that point. |
| `UpdateGetCorrect` | The same for `getForUpdate` alone. |
| `PlanSeesTruth` | Under the uid lock, `resolveDocVersion` sees the document as the `IndexWriter` has it. |
| `MissMeansSearchable` | Safe map and no entry for an idle document implies every started search shard at or past `lastUnsafeSegmentGenerationForGets` reads it as the `IndexWriter` has it. |
| `ArchiveMinDeleteTimestampExact` | The archive's `minDeleteTimestamp` is the minimum over its buckets. |
| `LastUnsafeGenCommitted` | `lastUnsafeSegmentGenerationForGets` never exceeds the last committed generation. |
| `WaitGenAnnounced` | A get is never parked on a generation this primary does not announce. |
| `MinSafeGenerationBound` | `minSafeGeneration` is at most last committed + 2. |
| `OldEmptyOutsideRefresh`, `TypeOK` | Structural. |

Only safety is checked. There are no fairness assumptions and no temporal
properties.

## What the model simplifies

Each of these either adds behaviours (so it cannot hide a violation) or is
equivalent to the code; the reason is next to it.

- **Tombstone age.** A tombstone may be pruned as soon as the other three
  conditions of `canRemoveTombstone` hold. Adds behaviours: a counterexample
  that prunes a tombstone needs it to outlive `index.gc_deletes` in the code.
- **Translog reads.** A version map hit is served from the translog or not,
  nondeterministically. Covers `trackTranslogLocation` being off and trimmed
  generations.
- **Search shards.** A started search shard may move to any announced commit
  at any time, which covers new-commit and upload notifications arriving late
  or out of order. It answers a notification once it is at or past that
  commit. Nothing forces it to move or the answer to arrive, so a lost
  notification is covered as one that never comes.
- **What a get must see** is fixed when it takes the uid lock, the latest
  moment the code allows, so the requirement is the strongest one.
- **Delete timestamps** tick once per delete. Equal timestamps (the cached
  clock) only make pruning more conservative.
- **`lastRefreshedCheckpoint`** always advances to the checkpoint read in
  `beforeRefresh`. The code advances less when the reader did not change; then
  the reader already held everything.
- **Several reads treated as one**: the two `preCommitGeneration` reads in
  `afterRefresh` (any commit created after the first read holds the rotated
  operations), the reads of `maps` inside `isUnsafe`/`isUnsafeForGets` (the
  unsafe lookup moves the same way the reads go), map lookup and reader
  acquisition in `resolveDocVersion` (the reader only moves forward).
- **A delete whose `maps` read fell inside a refresh** does not remove the
  entry from the lookup once it is archived. That leaves the state a delete
  arriving just after the refresh leaves.
- **Memory model.** Sequentially consistent; the non-volatile `unsafe` and
  `needsSafeAccess` fields are read as written.
- **Writes always apply.** No version conflicts, no document failures.
  `indexBatch` is covered by concurrent writers.
- **The relocation handoff** announces the final flush at once (the code holds
  it until `markRelocating`), and never ends: the source engine keeps running
  with the bound pinned.
- **Bounds.** `MaxSeqNo` operations, `MaxGen` commits; a flush past `MaxGen`
  blocks, so paths that need a third commit are only explored with `gen=3`.

## Not modeled

A new primary term (failover), engine reset and hollow shards, the relocation
target, search shards failing or relocating (only starting late), liveness,
`mget` (the same protocol per item), resharding, non-realtime gets, external
versioning, the replica write path in stateful (`planIndexingAsNonPrimary`,
out-of-order operations).

## Running

In `tla/`, with [`tla2tools.jar`](https://github.com/tlaplus/tlaplus/releases)
next to the scripts or its path in `TLA2TOOLS`:

```sh
python3 mkcfg.py <name> [options]    # writes cfg/<name>.cfg; options at the top of mkcfg.py
./tlc.sh <name>                      # runs it, output in out/<name>.out
python3 trace.py out/<name>.out      # a counterexample, one line per step, changed variables only
./batch.sh <log> <name>...           # several in a row, summary in out/<log>.log
python3 results.py [prefix...]       # table of the last runs
./probes.sh                          # reachability of the paths the model is meant to cover
```

After editing the algorithm: `java -cp tla2tools.jar pcal.trans -nocfg RealTimeGet.tla`.

`TLC_TMP` sets where TLC keeps its state queue (tens of GB for the larger
runs), `TLC_WORKERS` and `TLC_HEAP` the obvious.

Each probe in [`tla/Probes.tla`](tla/Probes.tla) claims that one path the
model is meant to cover is never taken, and TLC must refute it.

## Configurations

[`tla/cfg`](tla/cfg) holds 29 configurations; the first line of each is the
`mkcfg.py` command that wrote it. Defaults: 1 document, 1 writer, 1 getter, 1
search shard, 2 operations, 2 commits, all three write kinds, GETs only,
stateless, nothing glued. Sizes are small because the state space grows about
tenfold per extra operation. Symmetry reduction is on for documents, writers,
getters and search shards.

| Configurations | What they are | Expected |
|---|---|---|
| `ok-*` | Stateful as written, at three sizes. Stateless with the read-then-write sequences glued (`atomic`): all of them, all but `enforceSafeAccess`, all with a late search shard, and all with a relocation and `aboveboundanswered=false`. The read an update does on the primary, with nothing glued. | no violation |
| `rest-*` | Every sequence glued but `enforceSafeAccess`, `aboveboundanswered=false`, and one dimension widened each: getters, writers and documents, commits, operations, a late search shard, a relocation, update reads. | no violation |
| `find-*` | One read-then-write sequence left unglued, or a relocation with all of them glued. The invariants that fail a step before the get does are dropped. | a counterexample |
| `bug-*` | One injected bug each (`Bugs`). | a counterexample |

Most finish in seconds to a few minutes with 8 workers on a laptop.
`ok-stateful-2d2w2g` and `ok-stateful-seq4` are the large ones, at a quarter
of an hour to over an hour.
