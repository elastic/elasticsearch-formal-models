------------------------------ MODULE RealTimeGet ------------------------------
(***************************************************************************)
(* Real-time GET and the LiveVersionMap, stateful and stateless.           *)
(*                                                                         *)
(* One engine (one primary term) with concurrent indexing threads,         *)
(* real-time gets, refreshes, flushes, tombstone pruning and, in           *)
(* stateless, search shards that follow commits, acknowledge them and may  *)
(* start late, plus the source side of a primary relocation handoff.       *)
(*   Stateless = FALSE: InternalEngine with the NOOP archive.              *)
(*   Stateless = TRUE : IndexEngine with StatelessLiveVersionMapArchive    *)
(*                      and the search-shard half of the protocol.         *)
(*                                                                         *)
(* Every label is one atomic step, named for what it does, with a comment  *)
(* naming the code. A step boundary sits wherever the code reads shared    *)
(* state and later acts on what it read without a lock that covers both.   *)
(* Atomic lists the few such places that can be glued back together to     *)
(* see what each one costs.                                                *)
(*                                                                         *)
(* State is named after the Java fields it stands for.                     *)
(*                                                                         *)
(* Sources (elasticsearch main at 795c88776b08, 2026-12-15):               *)
(*   LVM   = server/.../index/engine/LiveVersionMap.java                   *)
(*   IE    = server/.../index/engine/InternalEngine.java                   *)
(*   SLVMA = x-pack/plugin/stateless/.../engine/                           *)
(*           StatelessLiveVersionMapArchive.java                           *)
(*   IDX   = x-pack/plugin/stateless/.../engine/IndexEngine.java           *)
(*   TGA   = server/.../action/get/TransportGetAction.java                 *)
(*   TGFT  = server/.../action/get/TransportGetFromTranslogAction.java     *)
(*   SCS   = x-pack/plugin/stateless/.../commits/                          *)
(*           StatelessCommitService.java                                   *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS
    Docs,           \* document ids (model values)
    Writers,        \* indexing threads (model values)
    Getters,        \* get threads (model values)
    SearchShards,   \* unpromotable shard copies (model values)
    LateShards,     \* the search shards that are not started yet at the beginning
    Nobody, NoDoc,  \* sentinels (model values)
    MaxSeqNo,       \* number of write operations explored
    MaxGen,         \* number of commits (flushes) explored
    Stateless,      \* FALSE: InternalEngine + NOOP archive. TRUE: IndexEngine
    WriteKinds,     \* subset of {"index", "append", "delete"}
    GetKinds,       \* subset of {"rtg", "upd"}
    BgRefresh,      \* a background thread refreshes the internal reader
    BgFlush,        \* a background thread flushes (stateless only)
    Relocation,     \* a primary relocation handoff starts on this shard at some point
    Atomic,         \* read-then-write sequences to treat as one step, {} for the real code
    AboveBoundAnswered,  \* TRUE for the real code: a commit above the relocation upload
                    \* bound is reported to the archive as answered by the search shards
    Bugs            \* deliberately wrong variants, {} for the real code

(***************************************************************************)
(* Atomic:                                                                 *)
(*   "put"     LVM#putIndexUnderLock: read of `maps`, then current.put     *)
(*   "mark"    LVM#maybePutIndexUnderLock: read of `maps`, then            *)
(*             maps.current.markAsUnsafe()                                 *)
(*   "delete"  LVM#putDeleteUnderLock: read of `maps`, then the removes    *)
(*   "enforce" LVM#enforceSafeAccess: read of `maps`, then the flag        *)
(*   "merge"   SLVMA#afterRefresh: the synchronized block, then            *)
(*             existing.merge(old) outside it                              *)
(*   "append"  SCS#onCommitCreation: read of the routing table, then       *)
(*             commitState.appendCommit                                    *)
(* AboveBoundAnswered = FALSE leaves out the report of SCS#                *)
(* maybeSendNewCommitNotification for a commit above the upload bound, to  *)
(* see what holds without it.                                              *)
(***************************************************************************)
ASSUME /\ MaxSeqNo \in Nat \ {0}
       /\ MaxGen \in Nat
       /\ Stateless \in BOOLEAN
       /\ LateShards \subseteq SearchShards
       /\ Stateless \/ LateShards = {}
       /\ WriteKinds \subseteq {"index", "append", "delete"}
       /\ GetKinds \subseteq {"rtg", "upd"}
       /\ {BgRefresh, BgFlush, Relocation} \subseteq BOOLEAN
       /\ Stateless \/ ~Relocation
       /\ Atomic \subseteq {"put", "mark", "delete", "enforce", "merge", "append"}
       /\ AboveBoundAnswered \in BOOLEAN
       /\ Bugs \subseteq {"noPlusOne", "maybePutInStateless", "pruneIgnoresArchive",
                          "noBumpOnSkip", "archiveBeforeTombstones", "noRefreshIfNeeded"}

SeqNos       == 1..MaxSeqNo
Generations  == 0..MaxGen
ArchiveKeys  == 0..(MaxGen + 1)  \* archivePerGeneration keys: preCommitGeneration + 1
MaxTimestamp == MaxSeqNo + 1     \* Long.MAX_VALUE for delete timestamps

Max(S) == CHOOSE x \in S : \A y \in S : x >= y
Min(S) == CHOOSE x \in S : \A y \in S : x <= y
Max2(a, b) == IF a >= b THEN a ELSE b
Min2(a, b) == IF a <= b THEN a ELSE b

(***************************************************************************)
(* A document version is the seqno of the operation that wrote it; 0 is    *)
(* "no entry". Whether an operation was a delete is looked up in           *)
(* deleteOperations.                                                       *)
(***************************************************************************)
NoEntries == [d \in Docs |-> 0]

\* LVM.VersionLookup: the map, its unsafe flag and minDeleteTimestamp
EmptyLookup == [entries |-> NoEntries, unsafe |-> FALSE, minDeleteTimestamp |-> MaxTimestamp]

\* LVM.Maps: current, old, needsSafeAccess, previousMapsNeededSafeAccess
FreshMaps == [current |-> EmptyLookup, old |-> EmptyLookup,
              needsSafeAccess |-> FALSE, previousMapsNeededSafeAccess |-> FALSE]

\* one entry of SLVMA.archivePerGeneration
EmptyBucket == [entries |-> NoEntries, minDeleteTimestamp |-> MaxTimestamp]

\* Where the VersionLookup a writer reached through `maps` is now. A value in
\* ArchiveKeys is the archive bucket it became.
TargetNone    == -4
TargetCurrent == -1
TargetOld     == -2
TargetGone    == -3   \* unreachable: dropped, merged into another lookup, or pruned

\* `existing` in SLVMA#afterRefresh between its synchronized block and the merge
MergeNone == -2
MergeGone == -1       \* the bucket was removed from the archive meanwhile

(* --algorithm RealTimeGet {

variables
    \* ---- ground truth and history (ghost state) ----
    nextSeqNo = 1,                          \* LocalCheckpointTracker#generateSeqNo
    operationsLeft = MaxSeqNo,              \* write operations that may still start
    docOfOperation = [s \in SeqNos |-> NoDoc],
    deleteOperations = {},                  \* the operations that are deletes
    lastReturned = NoEntries,               \* last operation that returned, per doc

    \* ---- Lucene ----
    indexWriter = NoEntries,                \* latest operation per doc in the IndexWriter
    internalReader = NoEntries,             \* internalReaderManager's current reader
    commits = (0 :> NoEntries),             \* index commits by generation
    lastCommittedGeneration = 0,            \* IE.lastCommittedSegmentInfos.getGeneration()
    preCommitGeneration = 0,                \* IE.preCommitSegmentGeneration

    \* ---- LocalCheckpointTracker and IE.LastRefreshedCheckpointListener ----
    processedSeqNos = {},                   \* markSeqNoAsProcessed
    refreshedCheckpoint = 0,
    pendingCheckpoint = 0,

    \* ---- LiveVersionMap ----
    maps = FreshMaps,                       \* LVM.maps
    tombstones = NoEntries,                 \* LVM.tombstones: seqno of the delete
    tombstoneTime = NoEntries,              \* DeleteVersionValue.time
    clock = 1,                              \* relativeTimeInMillis, one tick per delete

    \* ---- StatelessLiveVersionMapArchive ----
    archive = [k \in ArchiveKeys |-> EmptyBucket],   \* archivePerGeneration
    archiveMinDeleteTimestamp = MaxTimestamp,        \* minDeleteTimestamp
    archiveUnsafe = FALSE,                           \* isUnsafe
    minSafeGeneration = -1,

    \* ---- InternalEngine ----
    lastUnsafeGenerationForGets = 0,        \* lastUnsafeSegmentGenerationForGets

    \* ---- locks ----
    uidLock = [d \in Docs |-> Nobody],      \* LVM.keyedLock
    versionMapMonitor = Nobody,             \* synchronized (versionMap)
    refreshLock = Nobody,                   \* ReferenceManager.refreshLock
    flushLock = Nobody,                     \* IE.flushLock
    refreshIfNeededMutex = Nobody,          \* IE.refreshIfNeededMutex

    \* ---- StatelessCommitService and the search tier ----
    announcedGeneration = 0,                \* newest commit appended to the commit service
    notificationRecipients = [g \in Generations |-> {}],  \* of each new-commit notification
    pendingNotifications = {},              \* not yet answered by all their recipients
    searchShardStarted = [s \in SearchShards |-> s \notin LateShards],
    searchGeneration = [s \in SearchShards |-> 0],        \* commit each search shard reads from

    \* ---- primary relocation (source side) ----
    permitsInUse = 0,                       \* operations holding a primary operation permit
    allPermitsHeld = FALSE,                 \* the handoff holds every primary operation permit
    maxGenerationToUpload = MaxGen + 1,     \* SCS field (Long.MAX_VALUE until pinned)

    \* ---- what a thread holds between a read and the write that follows ----
    \* The VersionLookup a writer read through `maps` and has yet to write to
    \* (TargetNone, TargetCurrent, TargetOld, an archive key, TargetGone).
    writeTarget = [w \in Writers |-> TargetNone],
    \* A thread read `maps` in enforceSafeAccess and has not set the flag yet.
    enforceOwed = [p \in Writers \cup Getters |-> FALSE],
    \* `existing` once SLVMA#afterRefresh left its synchronized block
    \* (MergeNone, an archive key, MergeGone).
    mergeTarget = MergeNone;

define {
    \* LocalCheckpointTracker#getProcessedCheckpoint
    ProcessedCheckpoint == Max({n \in 0..MaxSeqNo : \A i \in 1..n : i \in processedSeqNos})

    \* What a Lucene lookup of version s yields: the live version or nothing
    LiveVersion(s) == IF s = 0 \/ s \in deleteOperations THEN 0 ELSE s

    \* LVM#isUnsafe
    IsUnsafe == maps.current.unsafe \/ maps.old.unsafe
    \* LVM#isUnsafeForGets
    IsUnsafeForGets == IsUnsafe \/ archiveUnsafe
    \* LVM.Maps#isSafeAccessMode
    IsSafeAccessMode == maps.needsSafeAccess \/ maps.previousMapsNeededSafeAccess

    \* SLVMA#get: newest generation first
    ArchiveGet(d) ==
        LET keys == {k \in ArchiveKeys : archive[k].entries[d] # 0}
        IN  IF keys = {} THEN 0 ELSE archive[Max(keys)].entries[d]

    \* LVM#getForWriteUnderLock: current, old, tombstones
    GetForWriteUnderLock(d) ==
        IF maps.current.entries[d] # 0 THEN maps.current.entries[d]
        ELSE IF maps.old.entries[d] # 0 THEN maps.old.entries[d]
        ELSE tombstones[d]

    \* LVM#getUnderLock: the above, then the archive
    GetUnderLock(d) ==
        IF "archiveBeforeTombstones" \in Bugs
        THEN IF maps.current.entries[d] # 0 THEN maps.current.entries[d]
             ELSE IF maps.old.entries[d] # 0 THEN maps.old.entries[d]
             ELSE IF ArchiveGet(d) # 0 THEN ArchiveGet(d)
             ELSE tombstones[d]
        ELSE IF GetForWriteUnderLock(d) # 0 THEN GetForWriteUnderLock(d) ELSE ArchiveGet(d)

    \* SLVMA#afterRefresh: preCommitGenerationSupplier.get() + 1
    ArchiveKey == IF "noPlusOne" \in Bugs THEN preCommitGeneration ELSE preCommitGeneration + 1

    \* LVM#safeGenerationForGets(lastCommittedGeneration)
    SafeGenerationForGets ==
        IF IsUnsafe THEN -1
        ELSE IF archiveUnsafe /\ lastCommittedGeneration >= minSafeGeneration THEN minSafeGeneration
        ELSE -1

    \* LVM#canRemoveTombstone. The age test (older than index.gc_deletes) is
    \* left to the scheduler: a tombstone may be as old as it needs to be.
    CanRemoveTombstone(d) ==
        /\ tombstones[d] # 0
        /\ tombstones[d] <= ProcessedCheckpoint
        /\ tombstoneTime[d] < Min2(maps.current.minDeleteTimestamp, maps.old.minDeleteTimestamp)
        /\ ("pruneIgnoresArchive" \in Bugs \/ tombstoneTime[d] < archiveMinDeleteTimestamp)

    \* IE#index picks putIndexUnderLock over maybePutIndexUnderLock when
    \* plan.enforceSafeAccessCalled && liveVersionMapArchive != NOOP_ARCHIVE
    AlwaysRecords(kind) == kind = "index" /\ Stateless /\ "maybePutInStateless" \notin Bugs
}

(***************************************************************************)
(* LVM#enforceSafeAccess is `maps.needsSafeAccess = true`: a read of the   *)
(* volatile `maps`, then a write to the object that was read. Either the   *)
(* write follows at once, or it is still owed when this thread takes its   *)
(* next step; a refresh that replaces `maps` in between makes it land on a *)
(* dead object (the refresh steps clear enforceOwed).                      *)
(***************************************************************************)
macro EnforceSafeAccess()
{
    if ("enforce" \in Atomic) {
        maps.needsSafeAccess := TRUE;
    } else {
        either { maps.needsSafeAccess := TRUE; } or { enforceOwed[self] := TRUE; };
    };
}

macro SettleEnforceSafeAccess()
{
    if (enforceOwed[self]) {
        maps.needsSafeAccess := TRUE;
        enforceOwed[self] := FALSE;
    };
}

macro InvalidateOldMap()
{
    \* LVM#afterRefresh: the new Maps drops old and resets needsSafeAccess
    maps := [current |-> maps.current, old |-> EmptyLookup, needsSafeAccess |-> FALSE,
             previousMapsNeededSafeAccess |-> maps.previousMapsNeededSafeAccess];
    enforceOwed := [p \in Writers \cup Getters |-> FALSE];
    \* LastRefreshedCheckpointListener#afterRefresh
    refreshedCheckpoint := Max2(refreshedCheckpoint, pendingCheckpoint);
    refreshLock := Nobody;
}

(***************************************************************************)
(* IE#refresh(source, INTERNAL, block = true).                             *)
(* ReferenceManager#doMaybeRefresh runs the beforeRefresh listeners, opens *)
(* the new reader, swaps it in and runs the afterRefresh listeners, all    *)
(* under refreshLock. refreshForever makes the caller refresh again and    *)
(* again (the background refresher), so that it has no idle step.          *)
(***************************************************************************)
procedure Refresh(refreshForever = FALSE)
{
  RefreshBefore:
      \* LVM#beforeRefresh: maps = maps.buildTransitionMap()
      \* LastRefreshedCheckpointListener#beforeRefresh
      await refreshLock = Nobody;
      refreshLock := self;
      pendingCheckpoint := ProcessedCheckpoint;
      maps := [current |-> EmptyLookup,
               old |-> maps.current,
               needsSafeAccess |-> FALSE,
               \* Maps#shouldInheritSafeAccess
               previousMapsNeededSafeAccess |->
                   maps.needsSafeAccess
                   \/ (maps.current.entries = NoEntries /\ ~maps.current.unsafe
                       /\ maps.previousMapsNeededSafeAccess)];
      writeTarget := [w \in Writers |-> IF writeTarget[w] = TargetCurrent THEN TargetOld ELSE writeTarget[w]];
      enforceOwed := [p \in Writers \cup Getters |-> FALSE];

  RefreshReopen:
      \* DirectoryReader#openIfChanged on the IndexWriter, swapReference
      internalReader := indexWriter;

  RefreshAfter:
      \* LVM#afterRefresh: maps = maps.invalidateOldMap(archive)
      if (Stateless) {
          \* SLVMA#afterRefresh(old), the synchronized block
          if (maps.old.unsafe) {
              archiveUnsafe := TRUE;
              minSafeGeneration := ArchiveKey;
          };
          if (maps.old.entries = NoEntries /\ maps.old.minDeleteTimestamp = MaxTimestamp) {
              \* nothing to archive: the lookup is dropped
              writeTarget := [w \in Writers |-> IF writeTarget[w] = TargetOld THEN TargetGone ELSE writeTarget[w]];
          } else {
              archiveMinDeleteTimestamp := Min2(archiveMinDeleteTimestamp, maps.old.minDeleteTimestamp);
              if (archive[ArchiveKey] = EmptyBucket) {
                  \* archivePerGeneration.put(generation, old): the lookup
                  \* itself becomes the bucket
                  archive[ArchiveKey] := [entries |-> maps.old.entries,
                                          minDeleteTimestamp |-> maps.old.minDeleteTimestamp];
                  writeTarget := [w \in Writers |-> IF writeTarget[w] = TargetOld THEN ArchiveKey ELSE writeTarget[w]];
              } else if ("merge" \notin Atomic) {
                  \* leave the synchronized block holding `existing`
                  mergeTarget := ArchiveKey;
              } else {
                  \* existing.merge(old)
                  archive[ArchiveKey] :=
                      [entries |-> [d \in Docs |-> IF maps.old.entries[d] # 0 THEN maps.old.entries[d]
                                                   ELSE archive[ArchiveKey].entries[d]],
                       minDeleteTimestamp |-> Min2(archive[ArchiveKey].minDeleteTimestamp,
                                                   maps.old.minDeleteTimestamp)];
                  writeTarget := [w \in Writers |-> IF writeTarget[w] = TargetOld THEN TargetGone ELSE writeTarget[w]];
              };
          };
      } else {
          \* NOOP_ARCHIVE: the lookup is dropped
          writeTarget := [w \in Writers |-> IF writeTarget[w] = TargetOld THEN TargetGone ELSE writeTarget[w]];
      };
      if (mergeTarget = MergeNone) {
          InvalidateOldMap();
      };
      if (mergeTarget # MergeNone) {
          goto RefreshArchiveMerge;
      } else if (\E d \in Docs : uidLock[d] = self /\ tombstones[d] # 0) {
          goto RefreshPruneOwnTombstone;
      } else if (refreshForever) {
          goto RefreshBefore;
      } else {
          return;
      };

  RefreshArchiveMerge:
      \* existing.merge(old), outside the SLVMA mutex: the entries and the
      \* lookup's own minDeleteTimestamp, but not the archive's
      if (mergeTarget # MergeGone) {
          archive[mergeTarget] :=
              [entries |-> [d \in Docs |-> IF maps.old.entries[d] # 0 THEN maps.old.entries[d]
                                           ELSE archive[mergeTarget].entries[d]],
               minDeleteTimestamp |-> Min2(archive[mergeTarget].minDeleteTimestamp,
                                           maps.old.minDeleteTimestamp)];
      };
      writeTarget := [w \in Writers |-> IF writeTarget[w] = TargetOld THEN TargetGone ELSE writeTarget[w]];
      mergeTarget := MergeNone;
      InvalidateOldMap();
      if (\E d \in Docs : uidLock[d] = self /\ tombstones[d] # 0) {
          goto RefreshPruneOwnTombstone;
      } else if (refreshForever) {
          goto RefreshBefore;
      } else {
          return;
      };

  RefreshPruneOwnTombstone:
      \* IE#refresh epilogue: maybePruneDeletes(). KeyedLock#tryAcquire is
      \* reentrant, so the thread can prune the tombstone of the uid it holds.
      with (d \in {x \in Docs : uidLock[x] = self}) {
          if (CanRemoveTombstone(d)) {
              either { tombstones[d] := 0; } or { skip; };
          };
      };
      if (refreshForever) {
          goto RefreshBefore;
      } else {
          return;
      };
}

(***************************************************************************)
(* IE#flushHoldingLock, for a flush that commits.                          *)
(* thenRefresh: the caller is IDX#refreshInternalSearcher for a real-time  *)
(* get, which flushes and then refreshes the internal searcher.            *)
(* flushForever: the caller flushes again and again (the background        *)
(* flusher).                                                               *)
(***************************************************************************)
procedure Flush(thenRefresh = FALSE, flushForever = FALSE)
{
  FlushStart:
      \* flushLock; preCommitSegmentGeneration.set(lastCommitted + 1)
      await flushLock = Nobody /\ lastCommittedGeneration < MaxGen;
      flushLock := self;
      preCommitGeneration := lastCommittedGeneration + 1;

  FlushCommit:
      \* commitIndexWriter: IndexWriter#commit fixes what the commit holds.
      \* SCS#onCommitCreation then reads the routing table, which decides
      \* who is told about the commit, before it appends the commit.
      \* SCS#maybeSendNewCommitNotification: a commit above the relocation
      \* upload bound is announced to nobody, and its notification counts
      \* as answered straight away.
      commits := commits @@ (preCommitGeneration :> indexWriter);
      notificationRecipients[preCommitGeneration] :=
          IF preCommitGeneration > maxGenerationToUpload THEN {}
          ELSE {s \in SearchShards : searchShardStarted[s]};
      if (LateShards = {} \/ "append" \in Atomic) {
          \* no search shard can start in between: append in the same step
          if (preCommitGeneration <= maxGenerationToUpload) {
              announcedGeneration := preCommitGeneration;
          };
          if (preCommitGeneration <= maxGenerationToUpload \/ AboveBoundAnswered) {
              pendingNotifications := pendingNotifications \cup {preCommitGeneration};
          };
          call Refresh(FALSE);
          goto FlushFinish;
      };

  FlushAppendCommit:
      \* SCS#onCommitCreation: commitState.appendCommit. From here a
      \* recovering search shard is handed this commit, and the new-commit
      \* notification goes to the recipients read in FlushCommit. Back in
      \* the engine, refresh("version_table_flush", INTERNAL, true).
      if (preCommitGeneration <= maxGenerationToUpload) {
          announcedGeneration := preCommitGeneration;
      };
      if (preCommitGeneration <= maxGenerationToUpload \/ AboveBoundAnswered) {
          pendingNotifications := pendingNotifications \cup {preCommitGeneration};
      };
      call Refresh(FALSE);

  FlushFinish:
      \* refreshLastCommittedSegmentInfos, release flushLock
      lastCommittedGeneration := preCommitGeneration;
      flushLock := Nobody;
      if (thenRefresh) {
          \* super.refreshInternalSearcher(source, block)
          call Refresh(FALSE);
          return;
      } else if (flushForever) {
          goto FlushStart;
      } else {
          return;
      };
}

(***************************************************************************)
(* IE#index and IE#delete on the primary.                                  *)
(*   "index"  : explicit id, resolves the current version                  *)
(*   "append" : auto-generated id on the optimized append-only path        *)
(*   "delete" : delete by id                                               *)
(* IE#indexBatch runs the same per-document sequence (plan, IndexWriter,   *)
(* version map, checkpoint) for several uids at once, which concurrent     *)
(* writers already cover.                                                  *)
(***************************************************************************)
process (Writer \in Writers)
    variables writeDoc = NoDoc, writeKind = "none", writeSeqNo = 0,
              resolvedVersion = 0,       \* what resolveDocVersion answered
              versionInIndexWriter = 0;  \* what the IndexWriter held at that moment
{
  WriteStart:
      while (TRUE) {
        \* the operation takes a primary operation permit
        await operationsLeft > 0 /\ ~allPermitsHeld;
        operationsLeft := operationsLeft - 1;
        permitsInUse := permitsInUse + 1;
        either {
            \* IE#delete: versionMap.enforceSafeAccess() comes before the uid lock
            await "delete" \in WriteKinds;
            writeKind := "delete";
            EnforceSafeAccess();
        } or {
            \* IE#index: versionMap.acquireLock(uid). An append-only
            \* operation carries a fresh auto-generated id, so its document
            \* was never written.
            with (d \in {x \in Docs : uidLock[x] = Nobody},
                  k \in {y \in WriteKinds \ {"delete"} : y = "append" => indexWriter[d] = 0}) {
                writeDoc := d;
                writeKind := k;
                uidLock[d] := self;
            };
            if (writeKind = "index") {
                \* planIndexingAsPrimary: versionMap.enforceSafeAccess()
                EnforceSafeAccess();
            };
            \* getVersionForWrite: if (versionMap.isUnsafe())
            if (writeKind = "append" \/ ~IsUnsafe) {
                goto WriteResolveAndIndex;
            } else {
                goto WriteRefreshUnsafeMap;
            };
        };

  DeleteLockUid:
        \* IE#delete: versionMap.acquireLock(uid), then
        \* getVersionForWrite: if (versionMap.isUnsafe())
        SettleEnforceSafeAccess();
        with (d \in {x \in Docs : uidLock[x] = Nobody}) {
            writeDoc := d;
            uidLock[d] := self;
        };
        if (~IsUnsafe) {
            goto WriteResolveAndIndex;
        };

  WriteRefreshUnsafeMap:
        \* synchronized (versionMap) { if (versionMap.isUnsafe())
        \*     refreshInternalSearcher(UNSAFE_VERSION_MAP_REFRESH_SOURCE, true)
        await versionMapMonitor = Nobody;
        versionMapMonitor := self;
        SettleEnforceSafeAccess();
        if (IsUnsafe) {
            call Refresh(FALSE);
        };

  WriteEnforceSafeAccess:
        \* versionMap.enforceSafeAccess(); }
        EnforceSafeAccess();
        versionMapMonitor := Nobody;

  WriteResolveAndIndex:
        \* resolveDocVersion: getForWriteUnderLock, else the internal reader.
        \* Then generate the seqno and write to the IndexWriter.
        SettleEnforceSafeAccess();
        versionInIndexWriter := indexWriter[writeDoc];
        resolvedVersion := IF GetForWriteUnderLock(writeDoc) # 0
                           THEN LiveVersion(GetForWriteUnderLock(writeDoc))
                           ELSE LiveVersion(internalReader[writeDoc]);
        writeSeqNo := nextSeqNo;
        docOfOperation[nextSeqNo] := writeDoc;
        indexWriter[writeDoc] := nextSeqNo;
        if (writeKind = "delete") {
            deleteOperations := deleteOperations \cup {nextSeqNo};
        };
        nextSeqNo := nextSeqNo + 1;

  WriteVersionMapRead:
        \* The version map write. The code reads the volatile `maps` and then
        \* writes through what it read. This step is everything up to and
        \* including that read; WriteVersionMapApply is the write.
        if (writeKind = "delete") {
            \* LVM#putDeleteUnderLock: putTombstone(uid, version), then
            \* maps.remove(uid, version)
            tombstones[writeDoc] := writeSeqNo;
            tombstoneTime[writeDoc] := clock;
            if ("delete" \in Atomic) {
                maps := [maps EXCEPT !.current.entries[writeDoc] = 0,
                                     !.current.minDeleteTimestamp = Min2(@, clock),
                                     !.old.entries[writeDoc] = 0];
            } else {
                writeTarget[self] := TargetCurrent;
            };
            clock := clock + 1;
        } else if (AlwaysRecords(writeKind) \/ IsSafeAccessMode) {
            \* LVM#putIndexUnderLock: maps.put(uid, version), then
            \* removeTombstoneUnderLock(uid). In stateless an operation that
            \* called enforceSafeAccess in its plan always takes this branch.
            if ("put" \in Atomic) {
                maps.current.entries[writeDoc] := writeSeqNo;
                tombstones[writeDoc] := 0;
            } else {
                writeTarget[self] := TargetCurrent;
            };
        } else {
            \* LVM#maybePutIndexUnderLock outside safe access: Maps maps =
            \* this.maps, removeTombstoneUnderLock(uid),
            \* maps.current.markAsUnsafe()
            tombstones[writeDoc] := 0;
            if ("mark" \in Atomic) {
                maps.current.unsafe := TRUE;
            } else {
                writeTarget[self] := TargetCurrent;
                writeKind := "mark";
            };
        };
        if (writeTarget[self] # TargetCurrent) {
            goto WriteFinish;
        };

  WriteVersionMapApply:
        \* The write, through the reference read in WriteVersionMapRead, to
        \* wherever a refresh has moved that VersionLookup since.
        if (writeKind = "delete") {
            \* current.remove(uid); current.updateMinDeletedTimestamp(deleted);
            \* old.remove(uid)
            if (writeTarget[self] = TargetCurrent) {
                maps := [maps EXCEPT !.current.entries[writeDoc] = 0,
                                     !.current.minDeleteTimestamp = Min2(@, tombstoneTime[writeDoc]),
                                     !.old.entries[writeDoc] = 0];
            } else if (writeTarget[self] = TargetOld) {
                maps := [maps EXCEPT !.old.entries[writeDoc] = 0,
                                     !.old.minDeleteTimestamp = Min2(@, tombstoneTime[writeDoc])];
            } else if (writeTarget[self] \in ArchiveKeys) {
                \* the lookup's own timestamp moves, the archive's does not
                archive[writeTarget[self]] :=
                    [entries |-> [archive[writeTarget[self]].entries EXCEPT ![writeDoc] = 0],
                     minDeleteTimestamp |-> Min2(archive[writeTarget[self]].minDeleteTimestamp,
                                                 tombstoneTime[writeDoc])];
            };
        } else if (writeKind = "mark") {
            \* maps.current.markAsUnsafe(). SLVMA#afterRefresh has read the
            \* flag already if the lookup is archived or gone.
            if (writeTarget[self] = TargetCurrent) {
                maps.current.unsafe := TRUE;
            } else if (writeTarget[self] = TargetOld) {
                maps.old.unsafe := TRUE;
            };
        } else {
            \* current.put(uid, version); removeTombstoneUnderLock(uid)
            if (writeTarget[self] = TargetCurrent) {
                maps.current.entries[writeDoc] := writeSeqNo;
            } else if (writeTarget[self] = TargetOld) {
                maps.old.entries[writeDoc] := writeSeqNo;
            } else if (writeTarget[self] \in ArchiveKeys) {
                archive[writeTarget[self]].entries[writeDoc] := writeSeqNo;
            };
            tombstones[writeDoc] := 0;
        };
        writeTarget[self] := TargetNone;

  WriteFinish:
        \* localCheckpointTracker.markSeqNoAsProcessed; the operation returns
        \* and releases the uid lock and its permit
        processedSeqNos := processedSeqNos \cup {writeSeqNo};
        lastReturned[writeDoc] := writeSeqNo;
        uidLock[writeDoc] := Nobody;
        permitsInUse := permitsInUse - 1;
        writeDoc := NoDoc; writeKind := "none"; writeSeqNo := 0;
        resolvedVersion := 0; versionInIndexWriter := 0;
      }
}

(***************************************************************************)
(* A real-time read of one document.                                       *)
(*   "rtg" : GET. Stateful: IE#get on the primary. Stateless: a started    *)
(*           search shard asks the indexing shard (TGFT ->                 *)
(*           IE#getFromTranslog), and on a miss waits for a generation     *)
(*           and reads its own commit (TGA).                               *)
(*   "upd" : IE#getForUpdate, the read an update does on the primary.      *)
(***************************************************************************)
process (Getter \in Getters)
    variables getDoc = NoDoc, getKind = "none",
              getShard = Nobody,         \* the search shard the GET was routed to
              mustSee = 0,               \* the last operation that had returned when the get began
              foundVersion = 0,          \* what the version map lookup answered
              flushedForGet = FALSE,
              waitGeneration = 0,        \* what the indexing shard told the search shard to wait for
              returnedVersion = 0;       \* the answer, 0 = not found
{
  GetStart:
      while (TRUE) {
        \* versionMap.acquireLock(get.uid()). An update runs under a primary
        \* operation permit; a GET does not.
        with (d \in {x \in Docs : uidLock[x] = Nobody},
              k \in {y \in GetKinds : y = "upd" => ~allPermitsHeld},
              s \in IF k = "rtg" /\ Stateless THEN {x \in SearchShards : searchShardStarted[x]} ELSE {Nobody}) {
            getDoc := d;
            getKind := k;
            getShard := s;
            mustSee := lastReturned[d];
            uidLock[d] := self;
        };
        if (getKind = "upd") {
            permitsInUse := permitsInUse + 1;
        };
        \* getVersionForRead: if (versionMap.isUnsafeForGets())
        \* getVersionForWrite: if (versionMap.isUnsafe())
        if (~ ((getKind = "rtg" /\ IsUnsafeForGets) \/ (getKind = "upd" /\ IsUnsafe))) {
            goto GetLookup;
        };

  GetMakeSafe:
        \* synchronized (versionMap) { recheck ...
        await versionMapMonitor = Nobody;
        versionMapMonitor := self;
        if (getKind = "rtg") {
            if (IsUnsafeForGets) {
                if (SafeGenerationForGets # -1) {
                    \* a committed generation already holds every unsafe operation
                    if ("noBumpOnSkip" \notin Bugs) {
                        lastUnsafeGenerationForGets := Max2(lastUnsafeGenerationForGets, SafeGenerationForGets);
                    };
                } else {
                    \* refreshInternalSearcher(REAL_TIME_GET_REFRESH_SOURCE, true),
                    \* which IDX turns into flush(true, true) plus a refresh
                    flushedForGet := TRUE;
                    if (Stateless) {
                        call Flush(TRUE, FALSE);
                    } else {
                        call Refresh(FALSE);
                    };
                };
            };
        } else {
            if (IsUnsafe) {
                \* refreshInternalSearcher(UNSAFE_VERSION_MAP_REFRESH_SOURCE, true)
                call Refresh(FALSE);
            };
        };

  GetEnforceSafeAccess:
        \* ... lastUnsafeSegmentGenerationForGets.accumulateAndGet(lastCommitted, max)
        \* after the refresh; versionMap.enforceSafeAccess(); }
        if (flushedForGet) {
            lastUnsafeGenerationForGets := Max2(lastUnsafeGenerationForGets, lastCommittedGeneration);
            flushedForGet := FALSE;
        };
        EnforceSafeAccess();
        versionMapMonitor := Nobody;

  GetLookup:
        \* versionMap.getUnderLock(id) / getForWriteUnderLock(id), release the
        \* uid lock, then realtimeGetUnderLock (which runs without that lock).
        SettleEnforceSafeAccess();
        foundVersion := IF getKind = "rtg" THEN GetUnderLock(getDoc) ELSE GetForWriteUnderLock(getDoc);
        uidLock[getDoc] := Nobody;
        if (foundVersion = 0) {
            if (getKind = "rtg" /\ Stateless) {
                \* getFromTranslog returned null: TGFT answers with
                \* engine.getLastUnsafeSegmentGenerationForGets()
                waitGeneration := lastUnsafeGenerationForGets;
                goto GetWaitOnSearchShard;
            } else {
                goto GetReadInternalReader;
            };
        } else if (foundVersion \in deleteOperations) {
            \* versionValue.isDelete(): GetResult.NOT_EXISTS
            returnedVersion := 0;
            goto GetReturned;
        } else {
            either {
                \* translog.readOperation(location) found the operation
                returnedVersion := foundVersion;
                goto GetReturned;
            } or {
                \* no location tracked, or the generation was trimmed:
                \* refreshIfNeeded(source, versionValue.seqNo)
                if (refreshedCheckpoint >= foundVersion \/ "noRefreshIfNeeded" \in Bugs) {
                    goto GetReadInternalReader;
                };
            };
        };

  GetRefreshIfNeeded:
        \* synchronized (refreshIfNeededMutex) { if (lastRefreshedCheckpoint() < seqNo)
        \*     refreshInternalSearcher(source, true) }
        await refreshIfNeededMutex = Nobody;
        refreshIfNeededMutex := self;
        if (refreshedCheckpoint < foundVersion) {
            if (getKind = "rtg" /\ Stateless) {
                \* REAL_TIME_GET_REFRESH_SOURCE: IDX flushes, then refreshes
                call Flush(TRUE, FALSE);
            } else {
                call Refresh(FALSE);
            };
        };

  GetReadInternalReader:
        \* getFromSearcher(get, acquireSearcher("realtime_get", INTERNAL))
        if (refreshIfNeededMutex = self) {
            refreshIfNeededMutex := Nobody;
        };
        returnedVersion := LiveVersion(internalReader[getDoc]);
        goto GetReturned;

  GetWaitOnSearchShard:
        \* TGA: waitForPrimaryTermAndGeneration(term, segmentGeneration), then
        \* the search shard reads from the commit it is on.
        await searchGeneration[getShard] >= waitGeneration;
        returnedVersion := LiveVersion(commits[searchGeneration[getShard]][getDoc]);

  GetReturned:
        \* the get has returned returnedVersion (0 = not found)
        if (getKind = "upd") {
            permitsInUse := permitsInUse - 1;
        };
        getDoc := NoDoc; getKind := "none"; getShard := Nobody; mustSee := 0;
        foundVersion := 0; waitGeneration := 0; returnedVersion := 0;
      }
}

\* Scheduled and external refreshes of the internal reader, forever.
process (Refresher = "refresher")
{
  BackgroundRefresh:
      await BgRefresh;
      call Refresh(TRUE);
  BackgroundRefreshStopped:
      skip;
}

\* Flushes from anything but a real-time get (scheduled refresh, refresh API,
\* flush API, indexing buffer), forever.
process (Flusher = "flusher")
{
  BackgroundFlush:
      await BgFlush /\ Stateless;
      call Flush(FALSE, TRUE);
  BackgroundFlushStopped:
      skip;
}

(***************************************************************************)
(* The source side of a primary relocation handoff for a shard that is not *)
(* hollowed (StatelessPrimaryRelocationSourceService). The IndexEngine     *)
(* stays in place and keeps answering GetFromTranslog until the handoff    *)
(* completes; the model lets that last as long as it likes.                *)
(***************************************************************************)
process (Handoff = "handoff")
{
  HandoffAcquirePermits:
      \* IndexShard#relocated holds every primary operation permit: no write
      \* is in flight and none starts. SCS#installUploadBoundListener.
      await Relocation /\ permitsInUse = 0;
      allPermitsHeld := TRUE;

  HandoffFinalFlush:
      \* The final flush, indexEngine.flush(false, true): it waits for a
      \* flush in progress and commits if the IndexWriter has anything the
      \* newest commit does not.
      await flushLock = Nobody;
      if (indexWriter # commits[Max(DOMAIN commits)]) {
          call Flush(FALSE, FALSE);
      };

  HandoffPinUploadBound:
      \* SCS#markRelocating pins maxGenerationToUpload at the newest commit
      \* there is. A commit created from here on is above the bound.
      maxGenerationToUpload := Max(DOMAIN commits);

  HandoffInProgress:
      skip;
}

(***************************************************************************)
(* Everything that happens off the engine's own threads.                   *)
(***************************************************************************)
process (Environment = "environment")
{
  EnvironmentStep:
      while (TRUE) {
        either {
            \* A search shard recovers and starts.
            \* SCS#registerCommitForUnpromotableRecovery hands it the newest
            \* commit appended to the commit service.
            with (s \in {x \in LateShards : ~searchShardStarted[x]}) {
                searchShardStarted[s] := TRUE;
                searchGeneration[s] := announcedGeneration;
            };
        } or {
            \* SearchEngine#onCommitNotification: a search shard moves to a
            \* newer commit. It learns of a commit from its new-commit
            \* notification or from the notification of the upload of the
            \* batch that ends with it, and either can be late or overtaken.
            with (s \in {x \in SearchShards : searchShardStarted[x]},
                  g \in (searchGeneration[s] + 1)..announcedGeneration) {
                searchGeneration[s] := g;
            };
        } or {
            \* Every recipient answered the new-commit notification of g:
            \* IDX#commitSuccess -> SLVMA#afterUnpromotablesRefreshed(g)
            with (g \in {x \in pendingNotifications :
                           \A s \in notificationRecipients[x] : searchGeneration[s] >= x}) {
                if (g >= minSafeGeneration) {
                    archiveUnsafe := FALSE;
                };
                archiveMinDeleteTimestamp :=
                    Min({archive[k].minDeleteTimestamp : k \in {x \in ArchiveKeys : x > g}} \cup {MaxTimestamp});
                archive := [k \in ArchiveKeys |-> IF k <= g THEN EmptyBucket ELSE archive[k]];
                writeTarget := [w \in Writers |-> IF writeTarget[w] \in ArchiveKeys /\ writeTarget[w] <= g
                                                  THEN TargetGone ELSE writeTarget[w]];
                if (mergeTarget \in ArchiveKeys /\ mergeTarget <= g) {
                    mergeTarget := MergeGone;
                };
                pendingNotifications := pendingNotifications \ {g};
            };
        } or {
            \* LVM#pruneTombstones from a thread that holds no uid lock
            with (d \in {x \in Docs : uidLock[x] = Nobody /\ CanRemoveTombstone(x)}) {
                tombstones[d] := 0;
            };
        };
      }
}

} *)
\* BEGIN TRANSLATION
VARIABLES pc, nextSeqNo, operationsLeft, docOfOperation, deleteOperations, 
          lastReturned, indexWriter, internalReader, commits, 
          lastCommittedGeneration, preCommitGeneration, processedSeqNos, 
          refreshedCheckpoint, pendingCheckpoint, maps, tombstones, 
          tombstoneTime, clock, archive, archiveMinDeleteTimestamp, 
          archiveUnsafe, minSafeGeneration, lastUnsafeGenerationForGets, 
          uidLock, versionMapMonitor, refreshLock, flushLock, 
          refreshIfNeededMutex, announcedGeneration, notificationRecipients, 
          pendingNotifications, searchShardStarted, searchGeneration, 
          permitsInUse, allPermitsHeld, maxGenerationToUpload, writeTarget, 
          enforceOwed, mergeTarget, stack

(* define statement *)
ProcessedCheckpoint == Max({n \in 0..MaxSeqNo : \A i \in 1..n : i \in processedSeqNos})


LiveVersion(s) == IF s = 0 \/ s \in deleteOperations THEN 0 ELSE s


IsUnsafe == maps.current.unsafe \/ maps.old.unsafe

IsUnsafeForGets == IsUnsafe \/ archiveUnsafe

IsSafeAccessMode == maps.needsSafeAccess \/ maps.previousMapsNeededSafeAccess


ArchiveGet(d) ==
    LET keys == {k \in ArchiveKeys : archive[k].entries[d] # 0}
    IN  IF keys = {} THEN 0 ELSE archive[Max(keys)].entries[d]


GetForWriteUnderLock(d) ==
    IF maps.current.entries[d] # 0 THEN maps.current.entries[d]
    ELSE IF maps.old.entries[d] # 0 THEN maps.old.entries[d]
    ELSE tombstones[d]


GetUnderLock(d) ==
    IF "archiveBeforeTombstones" \in Bugs
    THEN IF maps.current.entries[d] # 0 THEN maps.current.entries[d]
         ELSE IF maps.old.entries[d] # 0 THEN maps.old.entries[d]
         ELSE IF ArchiveGet(d) # 0 THEN ArchiveGet(d)
         ELSE tombstones[d]
    ELSE IF GetForWriteUnderLock(d) # 0 THEN GetForWriteUnderLock(d) ELSE ArchiveGet(d)


ArchiveKey == IF "noPlusOne" \in Bugs THEN preCommitGeneration ELSE preCommitGeneration + 1


SafeGenerationForGets ==
    IF IsUnsafe THEN -1
    ELSE IF archiveUnsafe /\ lastCommittedGeneration >= minSafeGeneration THEN minSafeGeneration
    ELSE -1



CanRemoveTombstone(d) ==
    /\ tombstones[d] # 0
    /\ tombstones[d] <= ProcessedCheckpoint
    /\ tombstoneTime[d] < Min2(maps.current.minDeleteTimestamp, maps.old.minDeleteTimestamp)
    /\ ("pruneIgnoresArchive" \in Bugs \/ tombstoneTime[d] < archiveMinDeleteTimestamp)



AlwaysRecords(kind) == kind = "index" /\ Stateless /\ "maybePutInStateless" \notin Bugs

VARIABLES refreshForever, thenRefresh, flushForever, writeDoc, writeKind, 
          writeSeqNo, resolvedVersion, versionInIndexWriter, getDoc, getKind, 
          getShard, mustSee, foundVersion, flushedForGet, waitGeneration, 
          returnedVersion

vars == << pc, nextSeqNo, operationsLeft, docOfOperation, deleteOperations, 
           lastReturned, indexWriter, internalReader, commits, 
           lastCommittedGeneration, preCommitGeneration, processedSeqNos, 
           refreshedCheckpoint, pendingCheckpoint, maps, tombstones, 
           tombstoneTime, clock, archive, archiveMinDeleteTimestamp, 
           archiveUnsafe, minSafeGeneration, lastUnsafeGenerationForGets, 
           uidLock, versionMapMonitor, refreshLock, flushLock, 
           refreshIfNeededMutex, announcedGeneration, notificationRecipients, 
           pendingNotifications, searchShardStarted, searchGeneration, 
           permitsInUse, allPermitsHeld, maxGenerationToUpload, writeTarget, 
           enforceOwed, mergeTarget, stack, refreshForever, thenRefresh, 
           flushForever, writeDoc, writeKind, writeSeqNo, resolvedVersion, 
           versionInIndexWriter, getDoc, getKind, getShard, mustSee, 
           foundVersion, flushedForGet, waitGeneration, returnedVersion >>

ProcSet == (Writers) \cup (Getters) \cup {"refresher"} \cup {"flusher"} \cup {"handoff"} \cup {"environment"}

Init == (* Global variables *)
        /\ nextSeqNo = 1
        /\ operationsLeft = MaxSeqNo
        /\ docOfOperation = [s \in SeqNos |-> NoDoc]
        /\ deleteOperations = {}
        /\ lastReturned = NoEntries
        /\ indexWriter = NoEntries
        /\ internalReader = NoEntries
        /\ commits = (0 :> NoEntries)
        /\ lastCommittedGeneration = 0
        /\ preCommitGeneration = 0
        /\ processedSeqNos = {}
        /\ refreshedCheckpoint = 0
        /\ pendingCheckpoint = 0
        /\ maps = FreshMaps
        /\ tombstones = NoEntries
        /\ tombstoneTime = NoEntries
        /\ clock = 1
        /\ archive = [k \in ArchiveKeys |-> EmptyBucket]
        /\ archiveMinDeleteTimestamp = MaxTimestamp
        /\ archiveUnsafe = FALSE
        /\ minSafeGeneration = -1
        /\ lastUnsafeGenerationForGets = 0
        /\ uidLock = [d \in Docs |-> Nobody]
        /\ versionMapMonitor = Nobody
        /\ refreshLock = Nobody
        /\ flushLock = Nobody
        /\ refreshIfNeededMutex = Nobody
        /\ announcedGeneration = 0
        /\ notificationRecipients = [g \in Generations |-> {}]
        /\ pendingNotifications = {}
        /\ searchShardStarted = [s \in SearchShards |-> s \notin LateShards]
        /\ searchGeneration = [s \in SearchShards |-> 0]
        /\ permitsInUse = 0
        /\ allPermitsHeld = FALSE
        /\ maxGenerationToUpload = MaxGen + 1
        /\ writeTarget = [w \in Writers |-> TargetNone]
        /\ enforceOwed = [p \in Writers \cup Getters |-> FALSE]
        /\ mergeTarget = MergeNone
        (* Procedure Refresh *)
        /\ refreshForever = [ self \in ProcSet |-> FALSE]
        (* Procedure Flush *)
        /\ thenRefresh = [ self \in ProcSet |-> FALSE]
        /\ flushForever = [ self \in ProcSet |-> FALSE]
        (* Process Writer *)
        /\ writeDoc = [self \in Writers |-> NoDoc]
        /\ writeKind = [self \in Writers |-> "none"]
        /\ writeSeqNo = [self \in Writers |-> 0]
        /\ resolvedVersion = [self \in Writers |-> 0]
        /\ versionInIndexWriter = [self \in Writers |-> 0]
        (* Process Getter *)
        /\ getDoc = [self \in Getters |-> NoDoc]
        /\ getKind = [self \in Getters |-> "none"]
        /\ getShard = [self \in Getters |-> Nobody]
        /\ mustSee = [self \in Getters |-> 0]
        /\ foundVersion = [self \in Getters |-> 0]
        /\ flushedForGet = [self \in Getters |-> FALSE]
        /\ waitGeneration = [self \in Getters |-> 0]
        /\ returnedVersion = [self \in Getters |-> 0]
        /\ stack = [self \in ProcSet |-> << >>]
        /\ pc = [self \in ProcSet |-> CASE self \in Writers -> "WriteStart"
                                        [] self \in Getters -> "GetStart"
                                        [] self = "refresher" -> "BackgroundRefresh"
                                        [] self = "flusher" -> "BackgroundFlush"
                                        [] self = "handoff" -> "HandoffAcquirePermits"
                                        [] self = "environment" -> "EnvironmentStep"]

RefreshBefore(self) == /\ pc[self] = "RefreshBefore"
                       /\ refreshLock = Nobody
                       /\ refreshLock' = self
                       /\ pendingCheckpoint' = ProcessedCheckpoint
                       /\ maps' = [current |-> EmptyLookup,
                                   old |-> maps.current,
                                   needsSafeAccess |-> FALSE,
                                  
                                   previousMapsNeededSafeAccess |->
                                       maps.needsSafeAccess
                                       \/ (maps.current.entries = NoEntries /\ ~maps.current.unsafe
                                           /\ maps.previousMapsNeededSafeAccess)]
                       /\ writeTarget' = [w \in Writers |-> IF writeTarget[w] = TargetCurrent THEN TargetOld ELSE writeTarget[w]]
                       /\ enforceOwed' = [p \in Writers \cup Getters |-> FALSE]
                       /\ pc' = [pc EXCEPT ![self] = "RefreshReopen"]
                       /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                       docOfOperation, deleteOperations, 
                                       lastReturned, indexWriter, 
                                       internalReader, commits, 
                                       lastCommittedGeneration, 
                                       preCommitGeneration, processedSeqNos, 
                                       refreshedCheckpoint, tombstones, 
                                       tombstoneTime, clock, archive, 
                                       archiveMinDeleteTimestamp, 
                                       archiveUnsafe, minSafeGeneration, 
                                       lastUnsafeGenerationForGets, uidLock, 
                                       versionMapMonitor, flushLock, 
                                       refreshIfNeededMutex, 
                                       announcedGeneration, 
                                       notificationRecipients, 
                                       pendingNotifications, 
                                       searchShardStarted, searchGeneration, 
                                       permitsInUse, allPermitsHeld, 
                                       maxGenerationToUpload, mergeTarget, 
                                       stack, refreshForever, thenRefresh, 
                                       flushForever, writeDoc, writeKind, 
                                       writeSeqNo, resolvedVersion, 
                                       versionInIndexWriter, getDoc, getKind, 
                                       getShard, mustSee, foundVersion, 
                                       flushedForGet, waitGeneration, 
                                       returnedVersion >>

RefreshReopen(self) == /\ pc[self] = "RefreshReopen"
                       /\ internalReader' = indexWriter
                       /\ pc' = [pc EXCEPT ![self] = "RefreshAfter"]
                       /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                       docOfOperation, deleteOperations, 
                                       lastReturned, indexWriter, commits, 
                                       lastCommittedGeneration, 
                                       preCommitGeneration, processedSeqNos, 
                                       refreshedCheckpoint, pendingCheckpoint, 
                                       maps, tombstones, tombstoneTime, clock, 
                                       archive, archiveMinDeleteTimestamp, 
                                       archiveUnsafe, minSafeGeneration, 
                                       lastUnsafeGenerationForGets, uidLock, 
                                       versionMapMonitor, refreshLock, 
                                       flushLock, refreshIfNeededMutex, 
                                       announcedGeneration, 
                                       notificationRecipients, 
                                       pendingNotifications, 
                                       searchShardStarted, searchGeneration, 
                                       permitsInUse, allPermitsHeld, 
                                       maxGenerationToUpload, writeTarget, 
                                       enforceOwed, mergeTarget, stack, 
                                       refreshForever, thenRefresh, 
                                       flushForever, writeDoc, writeKind, 
                                       writeSeqNo, resolvedVersion, 
                                       versionInIndexWriter, getDoc, getKind, 
                                       getShard, mustSee, foundVersion, 
                                       flushedForGet, waitGeneration, 
                                       returnedVersion >>

RefreshAfter(self) == /\ pc[self] = "RefreshAfter"
                      /\ IF Stateless
                            THEN /\ IF maps.old.unsafe
                                       THEN /\ archiveUnsafe' = TRUE
                                            /\ minSafeGeneration' = ArchiveKey
                                       ELSE /\ TRUE
                                            /\ UNCHANGED << archiveUnsafe, 
                                                            minSafeGeneration >>
                                 /\ IF maps.old.entries = NoEntries /\ maps.old.minDeleteTimestamp = MaxTimestamp
                                       THEN /\ writeTarget' = [w \in Writers |-> IF writeTarget[w] = TargetOld THEN TargetGone ELSE writeTarget[w]]
                                            /\ UNCHANGED << archive, 
                                                            archiveMinDeleteTimestamp, 
                                                            mergeTarget >>
                                       ELSE /\ archiveMinDeleteTimestamp' = Min2(archiveMinDeleteTimestamp, maps.old.minDeleteTimestamp)
                                            /\ IF archive[ArchiveKey] = EmptyBucket
                                                  THEN /\ archive' = [archive EXCEPT ![ArchiveKey] = [entries |-> maps.old.entries,
                                                                                                      minDeleteTimestamp |-> maps.old.minDeleteTimestamp]]
                                                       /\ writeTarget' = [w \in Writers |-> IF writeTarget[w] = TargetOld THEN ArchiveKey ELSE writeTarget[w]]
                                                       /\ UNCHANGED mergeTarget
                                                  ELSE /\ IF "merge" \notin Atomic
                                                             THEN /\ mergeTarget' = ArchiveKey
                                                                  /\ UNCHANGED << archive, 
                                                                                  writeTarget >>
                                                             ELSE /\ archive' = [archive EXCEPT ![ArchiveKey] = [entries |-> [d \in Docs |-> IF maps.old.entries[d] # 0 THEN maps.old.entries[d]
                                                                                                                                             ELSE archive[ArchiveKey].entries[d]],
                                                                                                                 minDeleteTimestamp |-> Min2(archive[ArchiveKey].minDeleteTimestamp,
                                                                                                                                             maps.old.minDeleteTimestamp)]]
                                                                  /\ writeTarget' = [w \in Writers |-> IF writeTarget[w] = TargetOld THEN TargetGone ELSE writeTarget[w]]
                                                                  /\ UNCHANGED mergeTarget
                            ELSE /\ writeTarget' = [w \in Writers |-> IF writeTarget[w] = TargetOld THEN TargetGone ELSE writeTarget[w]]
                                 /\ UNCHANGED << archive, 
                                                 archiveMinDeleteTimestamp, 
                                                 archiveUnsafe, 
                                                 minSafeGeneration, 
                                                 mergeTarget >>
                      /\ IF mergeTarget' = MergeNone
                            THEN /\ maps' = [current |-> maps.current, old |-> EmptyLookup, needsSafeAccess |-> FALSE,
                                             previousMapsNeededSafeAccess |-> maps.previousMapsNeededSafeAccess]
                                 /\ enforceOwed' = [p \in Writers \cup Getters |-> FALSE]
                                 /\ refreshedCheckpoint' = Max2(refreshedCheckpoint, pendingCheckpoint)
                                 /\ refreshLock' = Nobody
                            ELSE /\ TRUE
                                 /\ UNCHANGED << refreshedCheckpoint, maps, 
                                                 refreshLock, enforceOwed >>
                      /\ IF mergeTarget' # MergeNone
                            THEN /\ pc' = [pc EXCEPT ![self] = "RefreshArchiveMerge"]
                                 /\ UNCHANGED << stack, refreshForever >>
                            ELSE /\ IF \E d \in Docs : uidLock[d] = self /\ tombstones[d] # 0
                                       THEN /\ pc' = [pc EXCEPT ![self] = "RefreshPruneOwnTombstone"]
                                            /\ UNCHANGED << stack, 
                                                            refreshForever >>
                                       ELSE /\ IF refreshForever[self]
                                                  THEN /\ pc' = [pc EXCEPT ![self] = "RefreshBefore"]
                                                       /\ UNCHANGED << stack, 
                                                                       refreshForever >>
                                                  ELSE /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                                                       /\ refreshForever' = [refreshForever EXCEPT ![self] = Head(stack[self]).refreshForever]
                                                       /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                      /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                      docOfOperation, deleteOperations, 
                                      lastReturned, indexWriter, 
                                      internalReader, commits, 
                                      lastCommittedGeneration, 
                                      preCommitGeneration, processedSeqNos, 
                                      pendingCheckpoint, tombstones, 
                                      tombstoneTime, clock, 
                                      lastUnsafeGenerationForGets, uidLock, 
                                      versionMapMonitor, flushLock, 
                                      refreshIfNeededMutex, 
                                      announcedGeneration, 
                                      notificationRecipients, 
                                      pendingNotifications, searchShardStarted, 
                                      searchGeneration, permitsInUse, 
                                      allPermitsHeld, maxGenerationToUpload, 
                                      thenRefresh, flushForever, writeDoc, 
                                      writeKind, writeSeqNo, resolvedVersion, 
                                      versionInIndexWriter, getDoc, getKind, 
                                      getShard, mustSee, foundVersion, 
                                      flushedForGet, waitGeneration, 
                                      returnedVersion >>

RefreshArchiveMerge(self) == /\ pc[self] = "RefreshArchiveMerge"
                             /\ IF mergeTarget # MergeGone
                                   THEN /\ archive' = [archive EXCEPT ![mergeTarget] = [entries |-> [d \in Docs |-> IF maps.old.entries[d] # 0 THEN maps.old.entries[d]
                                                                                                                    ELSE archive[mergeTarget].entries[d]],
                                                                                        minDeleteTimestamp |-> Min2(archive[mergeTarget].minDeleteTimestamp,
                                                                                                                    maps.old.minDeleteTimestamp)]]
                                   ELSE /\ TRUE
                                        /\ UNCHANGED archive
                             /\ writeTarget' = [w \in Writers |-> IF writeTarget[w] = TargetOld THEN TargetGone ELSE writeTarget[w]]
                             /\ mergeTarget' = MergeNone
                             /\ maps' = [current |-> maps.current, old |-> EmptyLookup, needsSafeAccess |-> FALSE,
                                         previousMapsNeededSafeAccess |-> maps.previousMapsNeededSafeAccess]
                             /\ enforceOwed' = [p \in Writers \cup Getters |-> FALSE]
                             /\ refreshedCheckpoint' = Max2(refreshedCheckpoint, pendingCheckpoint)
                             /\ refreshLock' = Nobody
                             /\ IF \E d \in Docs : uidLock[d] = self /\ tombstones[d] # 0
                                   THEN /\ pc' = [pc EXCEPT ![self] = "RefreshPruneOwnTombstone"]
                                        /\ UNCHANGED << stack, refreshForever >>
                                   ELSE /\ IF refreshForever[self]
                                              THEN /\ pc' = [pc EXCEPT ![self] = "RefreshBefore"]
                                                   /\ UNCHANGED << stack, 
                                                                   refreshForever >>
                                              ELSE /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                                                   /\ refreshForever' = [refreshForever EXCEPT ![self] = Head(stack[self]).refreshForever]
                                                   /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                             /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                             docOfOperation, deleteOperations, 
                                             lastReturned, indexWriter, 
                                             internalReader, commits, 
                                             lastCommittedGeneration, 
                                             preCommitGeneration, 
                                             processedSeqNos, 
                                             pendingCheckpoint, tombstones, 
                                             tombstoneTime, clock, 
                                             archiveMinDeleteTimestamp, 
                                             archiveUnsafe, minSafeGeneration, 
                                             lastUnsafeGenerationForGets, 
                                             uidLock, versionMapMonitor, 
                                             flushLock, refreshIfNeededMutex, 
                                             announcedGeneration, 
                                             notificationRecipients, 
                                             pendingNotifications, 
                                             searchShardStarted, 
                                             searchGeneration, permitsInUse, 
                                             allPermitsHeld, 
                                             maxGenerationToUpload, 
                                             thenRefresh, flushForever, 
                                             writeDoc, writeKind, writeSeqNo, 
                                             resolvedVersion, 
                                             versionInIndexWriter, getDoc, 
                                             getKind, getShard, mustSee, 
                                             foundVersion, flushedForGet, 
                                             waitGeneration, returnedVersion >>

RefreshPruneOwnTombstone(self) == /\ pc[self] = "RefreshPruneOwnTombstone"
                                  /\ \E d \in {x \in Docs : uidLock[x] = self}:
                                       IF CanRemoveTombstone(d)
                                          THEN /\ \/ /\ tombstones' = [tombstones EXCEPT ![d] = 0]
                                                  \/ /\ TRUE
                                                     /\ UNCHANGED tombstones
                                          ELSE /\ TRUE
                                               /\ UNCHANGED tombstones
                                  /\ IF refreshForever[self]
                                        THEN /\ pc' = [pc EXCEPT ![self] = "RefreshBefore"]
                                             /\ UNCHANGED << stack, 
                                                             refreshForever >>
                                        ELSE /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                                             /\ refreshForever' = [refreshForever EXCEPT ![self] = Head(stack[self]).refreshForever]
                                             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                                  /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                                  docOfOperation, 
                                                  deleteOperations, 
                                                  lastReturned, indexWriter, 
                                                  internalReader, commits, 
                                                  lastCommittedGeneration, 
                                                  preCommitGeneration, 
                                                  processedSeqNos, 
                                                  refreshedCheckpoint, 
                                                  pendingCheckpoint, maps, 
                                                  tombstoneTime, clock, 
                                                  archive, 
                                                  archiveMinDeleteTimestamp, 
                                                  archiveUnsafe, 
                                                  minSafeGeneration, 
                                                  lastUnsafeGenerationForGets, 
                                                  uidLock, versionMapMonitor, 
                                                  refreshLock, flushLock, 
                                                  refreshIfNeededMutex, 
                                                  announcedGeneration, 
                                                  notificationRecipients, 
                                                  pendingNotifications, 
                                                  searchShardStarted, 
                                                  searchGeneration, 
                                                  permitsInUse, allPermitsHeld, 
                                                  maxGenerationToUpload, 
                                                  writeTarget, enforceOwed, 
                                                  mergeTarget, thenRefresh, 
                                                  flushForever, writeDoc, 
                                                  writeKind, writeSeqNo, 
                                                  resolvedVersion, 
                                                  versionInIndexWriter, getDoc, 
                                                  getKind, getShard, mustSee, 
                                                  foundVersion, flushedForGet, 
                                                  waitGeneration, 
                                                  returnedVersion >>

Refresh(self) == RefreshBefore(self) \/ RefreshReopen(self)
                    \/ RefreshAfter(self) \/ RefreshArchiveMerge(self)
                    \/ RefreshPruneOwnTombstone(self)

FlushStart(self) == /\ pc[self] = "FlushStart"
                    /\ flushLock = Nobody /\ lastCommittedGeneration < MaxGen
                    /\ flushLock' = self
                    /\ preCommitGeneration' = lastCommittedGeneration + 1
                    /\ pc' = [pc EXCEPT ![self] = "FlushCommit"]
                    /\ UNCHANGED << nextSeqNo, operationsLeft, docOfOperation, 
                                    deleteOperations, lastReturned, 
                                    indexWriter, internalReader, commits, 
                                    lastCommittedGeneration, processedSeqNos, 
                                    refreshedCheckpoint, pendingCheckpoint, 
                                    maps, tombstones, tombstoneTime, clock, 
                                    archive, archiveMinDeleteTimestamp, 
                                    archiveUnsafe, minSafeGeneration, 
                                    lastUnsafeGenerationForGets, uidLock, 
                                    versionMapMonitor, refreshLock, 
                                    refreshIfNeededMutex, announcedGeneration, 
                                    notificationRecipients, 
                                    pendingNotifications, searchShardStarted, 
                                    searchGeneration, permitsInUse, 
                                    allPermitsHeld, maxGenerationToUpload, 
                                    writeTarget, enforceOwed, mergeTarget, 
                                    stack, refreshForever, thenRefresh, 
                                    flushForever, writeDoc, writeKind, 
                                    writeSeqNo, resolvedVersion, 
                                    versionInIndexWriter, getDoc, getKind, 
                                    getShard, mustSee, foundVersion, 
                                    flushedForGet, waitGeneration, 
                                    returnedVersion >>

FlushCommit(self) == /\ pc[self] = "FlushCommit"
                     /\ commits' = commits @@ (preCommitGeneration :> indexWriter)
                     /\ notificationRecipients' = [notificationRecipients EXCEPT ![preCommitGeneration] = IF preCommitGeneration > maxGenerationToUpload THEN {}
                                                                                                          ELSE {s \in SearchShards : searchShardStarted[s]}]
                     /\ IF LateShards = {} \/ "append" \in Atomic
                           THEN /\ IF preCommitGeneration <= maxGenerationToUpload
                                      THEN /\ announcedGeneration' = preCommitGeneration
                                      ELSE /\ TRUE
                                           /\ UNCHANGED announcedGeneration
                                /\ IF preCommitGeneration <= maxGenerationToUpload \/ AboveBoundAnswered
                                      THEN /\ pendingNotifications' = (pendingNotifications \cup {preCommitGeneration})
                                      ELSE /\ TRUE
                                           /\ UNCHANGED pendingNotifications
                                /\ /\ refreshForever' = [refreshForever EXCEPT ![self] = FALSE]
                                   /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Refresh",
                                                                            pc        |->  "FlushFinish",
                                                                            refreshForever |->  refreshForever[self] ] >>
                                                                        \o stack[self]]
                                /\ pc' = [pc EXCEPT ![self] = "RefreshBefore"]
                           ELSE /\ pc' = [pc EXCEPT ![self] = "FlushAppendCommit"]
                                /\ UNCHANGED << announcedGeneration, 
                                                pendingNotifications, stack, 
                                                refreshForever >>
                     /\ UNCHANGED << nextSeqNo, operationsLeft, docOfOperation, 
                                     deleteOperations, lastReturned, 
                                     indexWriter, internalReader, 
                                     lastCommittedGeneration, 
                                     preCommitGeneration, processedSeqNos, 
                                     refreshedCheckpoint, pendingCheckpoint, 
                                     maps, tombstones, tombstoneTime, clock, 
                                     archive, archiveMinDeleteTimestamp, 
                                     archiveUnsafe, minSafeGeneration, 
                                     lastUnsafeGenerationForGets, uidLock, 
                                     versionMapMonitor, refreshLock, flushLock, 
                                     refreshIfNeededMutex, searchShardStarted, 
                                     searchGeneration, permitsInUse, 
                                     allPermitsHeld, maxGenerationToUpload, 
                                     writeTarget, enforceOwed, mergeTarget, 
                                     thenRefresh, flushForever, writeDoc, 
                                     writeKind, writeSeqNo, resolvedVersion, 
                                     versionInIndexWriter, getDoc, getKind, 
                                     getShard, mustSee, foundVersion, 
                                     flushedForGet, waitGeneration, 
                                     returnedVersion >>

FlushAppendCommit(self) == /\ pc[self] = "FlushAppendCommit"
                           /\ IF preCommitGeneration <= maxGenerationToUpload
                                 THEN /\ announcedGeneration' = preCommitGeneration
                                 ELSE /\ TRUE
                                      /\ UNCHANGED announcedGeneration
                           /\ IF preCommitGeneration <= maxGenerationToUpload \/ AboveBoundAnswered
                                 THEN /\ pendingNotifications' = (pendingNotifications \cup {preCommitGeneration})
                                 ELSE /\ TRUE
                                      /\ UNCHANGED pendingNotifications
                           /\ /\ refreshForever' = [refreshForever EXCEPT ![self] = FALSE]
                              /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Refresh",
                                                                       pc        |->  "FlushFinish",
                                                                       refreshForever |->  refreshForever[self] ] >>
                                                                   \o stack[self]]
                           /\ pc' = [pc EXCEPT ![self] = "RefreshBefore"]
                           /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                           docOfOperation, deleteOperations, 
                                           lastReturned, indexWriter, 
                                           internalReader, commits, 
                                           lastCommittedGeneration, 
                                           preCommitGeneration, 
                                           processedSeqNos, 
                                           refreshedCheckpoint, 
                                           pendingCheckpoint, maps, tombstones, 
                                           tombstoneTime, clock, archive, 
                                           archiveMinDeleteTimestamp, 
                                           archiveUnsafe, minSafeGeneration, 
                                           lastUnsafeGenerationForGets, 
                                           uidLock, versionMapMonitor, 
                                           refreshLock, flushLock, 
                                           refreshIfNeededMutex, 
                                           notificationRecipients, 
                                           searchShardStarted, 
                                           searchGeneration, permitsInUse, 
                                           allPermitsHeld, 
                                           maxGenerationToUpload, writeTarget, 
                                           enforceOwed, mergeTarget, 
                                           thenRefresh, flushForever, writeDoc, 
                                           writeKind, writeSeqNo, 
                                           resolvedVersion, 
                                           versionInIndexWriter, getDoc, 
                                           getKind, getShard, mustSee, 
                                           foundVersion, flushedForGet, 
                                           waitGeneration, returnedVersion >>

FlushFinish(self) == /\ pc[self] = "FlushFinish"
                     /\ lastCommittedGeneration' = preCommitGeneration
                     /\ flushLock' = Nobody
                     /\ IF thenRefresh[self]
                           THEN /\ /\ refreshForever' = [refreshForever EXCEPT ![self] = FALSE]
                                   /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Refresh",
                                                                            pc        |->  Head(stack[self]).pc,
                                                                            refreshForever |->  refreshForever[self] ] >>
                                                                        \o Tail(stack[self])]
                                /\ pc' = [pc EXCEPT ![self] = "RefreshBefore"]
                                /\ UNCHANGED << thenRefresh, flushForever >>
                           ELSE /\ IF flushForever[self]
                                      THEN /\ pc' = [pc EXCEPT ![self] = "FlushStart"]
                                           /\ UNCHANGED << stack, thenRefresh, 
                                                           flushForever >>
                                      ELSE /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                                           /\ thenRefresh' = [thenRefresh EXCEPT ![self] = Head(stack[self]).thenRefresh]
                                           /\ flushForever' = [flushForever EXCEPT ![self] = Head(stack[self]).flushForever]
                                           /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                                /\ UNCHANGED refreshForever
                     /\ UNCHANGED << nextSeqNo, operationsLeft, docOfOperation, 
                                     deleteOperations, lastReturned, 
                                     indexWriter, internalReader, commits, 
                                     preCommitGeneration, processedSeqNos, 
                                     refreshedCheckpoint, pendingCheckpoint, 
                                     maps, tombstones, tombstoneTime, clock, 
                                     archive, archiveMinDeleteTimestamp, 
                                     archiveUnsafe, minSafeGeneration, 
                                     lastUnsafeGenerationForGets, uidLock, 
                                     versionMapMonitor, refreshLock, 
                                     refreshIfNeededMutex, announcedGeneration, 
                                     notificationRecipients, 
                                     pendingNotifications, searchShardStarted, 
                                     searchGeneration, permitsInUse, 
                                     allPermitsHeld, maxGenerationToUpload, 
                                     writeTarget, enforceOwed, mergeTarget, 
                                     writeDoc, writeKind, writeSeqNo, 
                                     resolvedVersion, versionInIndexWriter, 
                                     getDoc, getKind, getShard, mustSee, 
                                     foundVersion, flushedForGet, 
                                     waitGeneration, returnedVersion >>

Flush(self) == FlushStart(self) \/ FlushCommit(self)
                  \/ FlushAppendCommit(self) \/ FlushFinish(self)

WriteStart(self) == /\ pc[self] = "WriteStart"
                    /\ operationsLeft > 0 /\ ~allPermitsHeld
                    /\ operationsLeft' = operationsLeft - 1
                    /\ permitsInUse' = permitsInUse + 1
                    /\ \/ /\ "delete" \in WriteKinds
                          /\ writeKind' = [writeKind EXCEPT ![self] = "delete"]
                          /\ IF "enforce" \in Atomic
                                THEN /\ maps' = [maps EXCEPT !.needsSafeAccess = TRUE]
                                     /\ UNCHANGED enforceOwed
                                ELSE /\ \/ /\ maps' = [maps EXCEPT !.needsSafeAccess = TRUE]
                                           /\ UNCHANGED enforceOwed
                                        \/ /\ enforceOwed' = [enforceOwed EXCEPT ![self] = TRUE]
                                           /\ maps' = maps
                          /\ pc' = [pc EXCEPT ![self] = "DeleteLockUid"]
                          /\ UNCHANGED <<uidLock, writeDoc>>
                       \/ /\ \E d \in {x \in Docs : uidLock[x] = Nobody}:
                               \E k \in {y \in WriteKinds \ {"delete"} : y = "append" => indexWriter[d] = 0}:
                                 /\ writeDoc' = [writeDoc EXCEPT ![self] = d]
                                 /\ writeKind' = [writeKind EXCEPT ![self] = k]
                                 /\ uidLock' = [uidLock EXCEPT ![d] = self]
                          /\ IF writeKind'[self] = "index"
                                THEN /\ IF "enforce" \in Atomic
                                           THEN /\ maps' = [maps EXCEPT !.needsSafeAccess = TRUE]
                                                /\ UNCHANGED enforceOwed
                                           ELSE /\ \/ /\ maps' = [maps EXCEPT !.needsSafeAccess = TRUE]
                                                      /\ UNCHANGED enforceOwed
                                                   \/ /\ enforceOwed' = [enforceOwed EXCEPT ![self] = TRUE]
                                                      /\ maps' = maps
                                ELSE /\ TRUE
                                     /\ UNCHANGED << maps, enforceOwed >>
                          /\ IF writeKind'[self] = "append" \/ ~IsUnsafe
                                THEN /\ pc' = [pc EXCEPT ![self] = "WriteResolveAndIndex"]
                                ELSE /\ pc' = [pc EXCEPT ![self] = "WriteRefreshUnsafeMap"]
                    /\ UNCHANGED << nextSeqNo, docOfOperation, 
                                    deleteOperations, lastReturned, 
                                    indexWriter, internalReader, commits, 
                                    lastCommittedGeneration, 
                                    preCommitGeneration, processedSeqNos, 
                                    refreshedCheckpoint, pendingCheckpoint, 
                                    tombstones, tombstoneTime, clock, archive, 
                                    archiveMinDeleteTimestamp, archiveUnsafe, 
                                    minSafeGeneration, 
                                    lastUnsafeGenerationForGets, 
                                    versionMapMonitor, refreshLock, flushLock, 
                                    refreshIfNeededMutex, announcedGeneration, 
                                    notificationRecipients, 
                                    pendingNotifications, searchShardStarted, 
                                    searchGeneration, allPermitsHeld, 
                                    maxGenerationToUpload, writeTarget, 
                                    mergeTarget, stack, refreshForever, 
                                    thenRefresh, flushForever, writeSeqNo, 
                                    resolvedVersion, versionInIndexWriter, 
                                    getDoc, getKind, getShard, mustSee, 
                                    foundVersion, flushedForGet, 
                                    waitGeneration, returnedVersion >>

DeleteLockUid(self) == /\ pc[self] = "DeleteLockUid"
                       /\ IF enforceOwed[self]
                             THEN /\ maps' = [maps EXCEPT !.needsSafeAccess = TRUE]
                                  /\ enforceOwed' = [enforceOwed EXCEPT ![self] = FALSE]
                             ELSE /\ TRUE
                                  /\ UNCHANGED << maps, enforceOwed >>
                       /\ \E d \in {x \in Docs : uidLock[x] = Nobody}:
                            /\ writeDoc' = [writeDoc EXCEPT ![self] = d]
                            /\ uidLock' = [uidLock EXCEPT ![d] = self]
                       /\ IF ~IsUnsafe
                             THEN /\ pc' = [pc EXCEPT ![self] = "WriteResolveAndIndex"]
                             ELSE /\ pc' = [pc EXCEPT ![self] = "WriteRefreshUnsafeMap"]
                       /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                       docOfOperation, deleteOperations, 
                                       lastReturned, indexWriter, 
                                       internalReader, commits, 
                                       lastCommittedGeneration, 
                                       preCommitGeneration, processedSeqNos, 
                                       refreshedCheckpoint, pendingCheckpoint, 
                                       tombstones, tombstoneTime, clock, 
                                       archive, archiveMinDeleteTimestamp, 
                                       archiveUnsafe, minSafeGeneration, 
                                       lastUnsafeGenerationForGets, 
                                       versionMapMonitor, refreshLock, 
                                       flushLock, refreshIfNeededMutex, 
                                       announcedGeneration, 
                                       notificationRecipients, 
                                       pendingNotifications, 
                                       searchShardStarted, searchGeneration, 
                                       permitsInUse, allPermitsHeld, 
                                       maxGenerationToUpload, writeTarget, 
                                       mergeTarget, stack, refreshForever, 
                                       thenRefresh, flushForever, writeKind, 
                                       writeSeqNo, resolvedVersion, 
                                       versionInIndexWriter, getDoc, getKind, 
                                       getShard, mustSee, foundVersion, 
                                       flushedForGet, waitGeneration, 
                                       returnedVersion >>

WriteRefreshUnsafeMap(self) == /\ pc[self] = "WriteRefreshUnsafeMap"
                               /\ versionMapMonitor = Nobody
                               /\ versionMapMonitor' = self
                               /\ IF enforceOwed[self]
                                     THEN /\ maps' = [maps EXCEPT !.needsSafeAccess = TRUE]
                                          /\ enforceOwed' = [enforceOwed EXCEPT ![self] = FALSE]
                                     ELSE /\ TRUE
                                          /\ UNCHANGED << maps, enforceOwed >>
                               /\ IF IsUnsafe
                                     THEN /\ /\ refreshForever' = [refreshForever EXCEPT ![self] = FALSE]
                                             /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Refresh",
                                                                                      pc        |->  "WriteEnforceSafeAccess",
                                                                                      refreshForever |->  refreshForever[self] ] >>
                                                                                  \o stack[self]]
                                          /\ pc' = [pc EXCEPT ![self] = "RefreshBefore"]
                                     ELSE /\ pc' = [pc EXCEPT ![self] = "WriteEnforceSafeAccess"]
                                          /\ UNCHANGED << stack, 
                                                          refreshForever >>
                               /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                               docOfOperation, 
                                               deleteOperations, lastReturned, 
                                               indexWriter, internalReader, 
                                               commits, 
                                               lastCommittedGeneration, 
                                               preCommitGeneration, 
                                               processedSeqNos, 
                                               refreshedCheckpoint, 
                                               pendingCheckpoint, tombstones, 
                                               tombstoneTime, clock, archive, 
                                               archiveMinDeleteTimestamp, 
                                               archiveUnsafe, 
                                               minSafeGeneration, 
                                               lastUnsafeGenerationForGets, 
                                               uidLock, refreshLock, flushLock, 
                                               refreshIfNeededMutex, 
                                               announcedGeneration, 
                                               notificationRecipients, 
                                               pendingNotifications, 
                                               searchShardStarted, 
                                               searchGeneration, permitsInUse, 
                                               allPermitsHeld, 
                                               maxGenerationToUpload, 
                                               writeTarget, mergeTarget, 
                                               thenRefresh, flushForever, 
                                               writeDoc, writeKind, writeSeqNo, 
                                               resolvedVersion, 
                                               versionInIndexWriter, getDoc, 
                                               getKind, getShard, mustSee, 
                                               foundVersion, flushedForGet, 
                                               waitGeneration, returnedVersion >>

WriteEnforceSafeAccess(self) == /\ pc[self] = "WriteEnforceSafeAccess"
                                /\ IF "enforce" \in Atomic
                                      THEN /\ maps' = [maps EXCEPT !.needsSafeAccess = TRUE]
                                           /\ UNCHANGED enforceOwed
                                      ELSE /\ \/ /\ maps' = [maps EXCEPT !.needsSafeAccess = TRUE]
                                                 /\ UNCHANGED enforceOwed
                                              \/ /\ enforceOwed' = [enforceOwed EXCEPT ![self] = TRUE]
                                                 /\ maps' = maps
                                /\ versionMapMonitor' = Nobody
                                /\ pc' = [pc EXCEPT ![self] = "WriteResolveAndIndex"]
                                /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                                docOfOperation, 
                                                deleteOperations, lastReturned, 
                                                indexWriter, internalReader, 
                                                commits, 
                                                lastCommittedGeneration, 
                                                preCommitGeneration, 
                                                processedSeqNos, 
                                                refreshedCheckpoint, 
                                                pendingCheckpoint, tombstones, 
                                                tombstoneTime, clock, archive, 
                                                archiveMinDeleteTimestamp, 
                                                archiveUnsafe, 
                                                minSafeGeneration, 
                                                lastUnsafeGenerationForGets, 
                                                uidLock, refreshLock, 
                                                flushLock, 
                                                refreshIfNeededMutex, 
                                                announcedGeneration, 
                                                notificationRecipients, 
                                                pendingNotifications, 
                                                searchShardStarted, 
                                                searchGeneration, permitsInUse, 
                                                allPermitsHeld, 
                                                maxGenerationToUpload, 
                                                writeTarget, mergeTarget, 
                                                stack, refreshForever, 
                                                thenRefresh, flushForever, 
                                                writeDoc, writeKind, 
                                                writeSeqNo, resolvedVersion, 
                                                versionInIndexWriter, getDoc, 
                                                getKind, getShard, mustSee, 
                                                foundVersion, flushedForGet, 
                                                waitGeneration, 
                                                returnedVersion >>

WriteResolveAndIndex(self) == /\ pc[self] = "WriteResolveAndIndex"
                              /\ IF enforceOwed[self]
                                    THEN /\ maps' = [maps EXCEPT !.needsSafeAccess = TRUE]
                                         /\ enforceOwed' = [enforceOwed EXCEPT ![self] = FALSE]
                                    ELSE /\ TRUE
                                         /\ UNCHANGED << maps, enforceOwed >>
                              /\ versionInIndexWriter' = [versionInIndexWriter EXCEPT ![self] = indexWriter[writeDoc[self]]]
                              /\ resolvedVersion' = [resolvedVersion EXCEPT ![self] = IF GetForWriteUnderLock(writeDoc[self]) # 0
                                                                                      THEN LiveVersion(GetForWriteUnderLock(writeDoc[self]))
                                                                                      ELSE LiveVersion(internalReader[writeDoc[self]])]
                              /\ writeSeqNo' = [writeSeqNo EXCEPT ![self] = nextSeqNo]
                              /\ docOfOperation' = [docOfOperation EXCEPT ![nextSeqNo] = writeDoc[self]]
                              /\ indexWriter' = [indexWriter EXCEPT ![writeDoc[self]] = nextSeqNo]
                              /\ IF writeKind[self] = "delete"
                                    THEN /\ deleteOperations' = (deleteOperations \cup {nextSeqNo})
                                    ELSE /\ TRUE
                                         /\ UNCHANGED deleteOperations
                              /\ nextSeqNo' = nextSeqNo + 1
                              /\ pc' = [pc EXCEPT ![self] = "WriteVersionMapRead"]
                              /\ UNCHANGED << operationsLeft, lastReturned, 
                                              internalReader, commits, 
                                              lastCommittedGeneration, 
                                              preCommitGeneration, 
                                              processedSeqNos, 
                                              refreshedCheckpoint, 
                                              pendingCheckpoint, tombstones, 
                                              tombstoneTime, clock, archive, 
                                              archiveMinDeleteTimestamp, 
                                              archiveUnsafe, minSafeGeneration, 
                                              lastUnsafeGenerationForGets, 
                                              uidLock, versionMapMonitor, 
                                              refreshLock, flushLock, 
                                              refreshIfNeededMutex, 
                                              announcedGeneration, 
                                              notificationRecipients, 
                                              pendingNotifications, 
                                              searchShardStarted, 
                                              searchGeneration, permitsInUse, 
                                              allPermitsHeld, 
                                              maxGenerationToUpload, 
                                              writeTarget, mergeTarget, stack, 
                                              refreshForever, thenRefresh, 
                                              flushForever, writeDoc, 
                                              writeKind, getDoc, getKind, 
                                              getShard, mustSee, foundVersion, 
                                              flushedForGet, waitGeneration, 
                                              returnedVersion >>

WriteVersionMapRead(self) == /\ pc[self] = "WriteVersionMapRead"
                             /\ IF writeKind[self] = "delete"
                                   THEN /\ tombstones' = [tombstones EXCEPT ![writeDoc[self]] = writeSeqNo[self]]
                                        /\ tombstoneTime' = [tombstoneTime EXCEPT ![writeDoc[self]] = clock]
                                        /\ IF "delete" \in Atomic
                                              THEN /\ maps' = [maps EXCEPT !.current.entries[writeDoc[self]] = 0,
                                                                           !.current.minDeleteTimestamp = Min2(@, clock),
                                                                           !.old.entries[writeDoc[self]] = 0]
                                                   /\ UNCHANGED writeTarget
                                              ELSE /\ writeTarget' = [writeTarget EXCEPT ![self] = TargetCurrent]
                                                   /\ maps' = maps
                                        /\ clock' = clock + 1
                                        /\ UNCHANGED writeKind
                                   ELSE /\ IF AlwaysRecords(writeKind[self]) \/ IsSafeAccessMode
                                              THEN /\ IF "put" \in Atomic
                                                         THEN /\ maps' = [maps EXCEPT !.current.entries[writeDoc[self]] = writeSeqNo[self]]
                                                              /\ tombstones' = [tombstones EXCEPT ![writeDoc[self]] = 0]
                                                              /\ UNCHANGED writeTarget
                                                         ELSE /\ writeTarget' = [writeTarget EXCEPT ![self] = TargetCurrent]
                                                              /\ UNCHANGED << maps, 
                                                                              tombstones >>
                                                   /\ UNCHANGED writeKind
                                              ELSE /\ tombstones' = [tombstones EXCEPT ![writeDoc[self]] = 0]
                                                   /\ IF "mark" \in Atomic
                                                         THEN /\ maps' = [maps EXCEPT !.current.unsafe = TRUE]
                                                              /\ UNCHANGED << writeTarget, 
                                                                              writeKind >>
                                                         ELSE /\ writeTarget' = [writeTarget EXCEPT ![self] = TargetCurrent]
                                                              /\ writeKind' = [writeKind EXCEPT ![self] = "mark"]
                                                              /\ maps' = maps
                                        /\ UNCHANGED << tombstoneTime, clock >>
                             /\ IF writeTarget'[self] # TargetCurrent
                                   THEN /\ pc' = [pc EXCEPT ![self] = "WriteFinish"]
                                   ELSE /\ pc' = [pc EXCEPT ![self] = "WriteVersionMapApply"]
                             /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                             docOfOperation, deleteOperations, 
                                             lastReturned, indexWriter, 
                                             internalReader, commits, 
                                             lastCommittedGeneration, 
                                             preCommitGeneration, 
                                             processedSeqNos, 
                                             refreshedCheckpoint, 
                                             pendingCheckpoint, archive, 
                                             archiveMinDeleteTimestamp, 
                                             archiveUnsafe, minSafeGeneration, 
                                             lastUnsafeGenerationForGets, 
                                             uidLock, versionMapMonitor, 
                                             refreshLock, flushLock, 
                                             refreshIfNeededMutex, 
                                             announcedGeneration, 
                                             notificationRecipients, 
                                             pendingNotifications, 
                                             searchShardStarted, 
                                             searchGeneration, permitsInUse, 
                                             allPermitsHeld, 
                                             maxGenerationToUpload, 
                                             enforceOwed, mergeTarget, stack, 
                                             refreshForever, thenRefresh, 
                                             flushForever, writeDoc, 
                                             writeSeqNo, resolvedVersion, 
                                             versionInIndexWriter, getDoc, 
                                             getKind, getShard, mustSee, 
                                             foundVersion, flushedForGet, 
                                             waitGeneration, returnedVersion >>

WriteVersionMapApply(self) == /\ pc[self] = "WriteVersionMapApply"
                              /\ IF writeKind[self] = "delete"
                                    THEN /\ IF writeTarget[self] = TargetCurrent
                                               THEN /\ maps' = [maps EXCEPT !.current.entries[writeDoc[self]] = 0,
                                                                            !.current.minDeleteTimestamp = Min2(@, tombstoneTime[writeDoc[self]]),
                                                                            !.old.entries[writeDoc[self]] = 0]
                                                    /\ UNCHANGED archive
                                               ELSE /\ IF writeTarget[self] = TargetOld
                                                          THEN /\ maps' = [maps EXCEPT !.old.entries[writeDoc[self]] = 0,
                                                                                       !.old.minDeleteTimestamp = Min2(@, tombstoneTime[writeDoc[self]])]
                                                               /\ UNCHANGED archive
                                                          ELSE /\ IF writeTarget[self] \in ArchiveKeys
                                                                     THEN /\ archive' = [archive EXCEPT ![writeTarget[self]] = [entries |-> [archive[writeTarget[self]].entries EXCEPT ![writeDoc[self]] = 0],
                                                                                                                                minDeleteTimestamp |-> Min2(archive[writeTarget[self]].minDeleteTimestamp,
                                                                                                                                                            tombstoneTime[writeDoc[self]])]]
                                                                     ELSE /\ TRUE
                                                                          /\ UNCHANGED archive
                                                               /\ maps' = maps
                                         /\ UNCHANGED tombstones
                                    ELSE /\ IF writeKind[self] = "mark"
                                               THEN /\ IF writeTarget[self] = TargetCurrent
                                                          THEN /\ maps' = [maps EXCEPT !.current.unsafe = TRUE]
                                                          ELSE /\ IF writeTarget[self] = TargetOld
                                                                     THEN /\ maps' = [maps EXCEPT !.old.unsafe = TRUE]
                                                                     ELSE /\ TRUE
                                                                          /\ maps' = maps
                                                    /\ UNCHANGED << tombstones, 
                                                                    archive >>
                                               ELSE /\ IF writeTarget[self] = TargetCurrent
                                                          THEN /\ maps' = [maps EXCEPT !.current.entries[writeDoc[self]] = writeSeqNo[self]]
                                                               /\ UNCHANGED archive
                                                          ELSE /\ IF writeTarget[self] = TargetOld
                                                                     THEN /\ maps' = [maps EXCEPT !.old.entries[writeDoc[self]] = writeSeqNo[self]]
                                                                          /\ UNCHANGED archive
                                                                     ELSE /\ IF writeTarget[self] \in ArchiveKeys
                                                                                THEN /\ archive' = [archive EXCEPT ![writeTarget[self]].entries[writeDoc[self]] = writeSeqNo[self]]
                                                                                ELSE /\ TRUE
                                                                                     /\ UNCHANGED archive
                                                                          /\ maps' = maps
                                                    /\ tombstones' = [tombstones EXCEPT ![writeDoc[self]] = 0]
                              /\ writeTarget' = [writeTarget EXCEPT ![self] = TargetNone]
                              /\ pc' = [pc EXCEPT ![self] = "WriteFinish"]
                              /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                              docOfOperation, deleteOperations, 
                                              lastReturned, indexWriter, 
                                              internalReader, commits, 
                                              lastCommittedGeneration, 
                                              preCommitGeneration, 
                                              processedSeqNos, 
                                              refreshedCheckpoint, 
                                              pendingCheckpoint, tombstoneTime, 
                                              clock, archiveMinDeleteTimestamp, 
                                              archiveUnsafe, minSafeGeneration, 
                                              lastUnsafeGenerationForGets, 
                                              uidLock, versionMapMonitor, 
                                              refreshLock, flushLock, 
                                              refreshIfNeededMutex, 
                                              announcedGeneration, 
                                              notificationRecipients, 
                                              pendingNotifications, 
                                              searchShardStarted, 
                                              searchGeneration, permitsInUse, 
                                              allPermitsHeld, 
                                              maxGenerationToUpload, 
                                              enforceOwed, mergeTarget, stack, 
                                              refreshForever, thenRefresh, 
                                              flushForever, writeDoc, 
                                              writeKind, writeSeqNo, 
                                              resolvedVersion, 
                                              versionInIndexWriter, getDoc, 
                                              getKind, getShard, mustSee, 
                                              foundVersion, flushedForGet, 
                                              waitGeneration, returnedVersion >>

WriteFinish(self) == /\ pc[self] = "WriteFinish"
                     /\ processedSeqNos' = (processedSeqNos \cup {writeSeqNo[self]})
                     /\ lastReturned' = [lastReturned EXCEPT ![writeDoc[self]] = writeSeqNo[self]]
                     /\ uidLock' = [uidLock EXCEPT ![writeDoc[self]] = Nobody]
                     /\ permitsInUse' = permitsInUse - 1
                     /\ writeDoc' = [writeDoc EXCEPT ![self] = NoDoc]
                     /\ writeKind' = [writeKind EXCEPT ![self] = "none"]
                     /\ writeSeqNo' = [writeSeqNo EXCEPT ![self] = 0]
                     /\ resolvedVersion' = [resolvedVersion EXCEPT ![self] = 0]
                     /\ versionInIndexWriter' = [versionInIndexWriter EXCEPT ![self] = 0]
                     /\ pc' = [pc EXCEPT ![self] = "WriteStart"]
                     /\ UNCHANGED << nextSeqNo, operationsLeft, docOfOperation, 
                                     deleteOperations, indexWriter, 
                                     internalReader, commits, 
                                     lastCommittedGeneration, 
                                     preCommitGeneration, refreshedCheckpoint, 
                                     pendingCheckpoint, maps, tombstones, 
                                     tombstoneTime, clock, archive, 
                                     archiveMinDeleteTimestamp, archiveUnsafe, 
                                     minSafeGeneration, 
                                     lastUnsafeGenerationForGets, 
                                     versionMapMonitor, refreshLock, flushLock, 
                                     refreshIfNeededMutex, announcedGeneration, 
                                     notificationRecipients, 
                                     pendingNotifications, searchShardStarted, 
                                     searchGeneration, allPermitsHeld, 
                                     maxGenerationToUpload, writeTarget, 
                                     enforceOwed, mergeTarget, stack, 
                                     refreshForever, thenRefresh, flushForever, 
                                     getDoc, getKind, getShard, mustSee, 
                                     foundVersion, flushedForGet, 
                                     waitGeneration, returnedVersion >>

Writer(self) == WriteStart(self) \/ DeleteLockUid(self)
                   \/ WriteRefreshUnsafeMap(self)
                   \/ WriteEnforceSafeAccess(self)
                   \/ WriteResolveAndIndex(self)
                   \/ WriteVersionMapRead(self)
                   \/ WriteVersionMapApply(self) \/ WriteFinish(self)

GetStart(self) == /\ pc[self] = "GetStart"
                  /\ \E d \in {x \in Docs : uidLock[x] = Nobody}:
                       \E k \in {y \in GetKinds : y = "upd" => ~allPermitsHeld}:
                         \E s \in IF k = "rtg" /\ Stateless THEN {x \in SearchShards : searchShardStarted[x]} ELSE {Nobody}:
                           /\ getDoc' = [getDoc EXCEPT ![self] = d]
                           /\ getKind' = [getKind EXCEPT ![self] = k]
                           /\ getShard' = [getShard EXCEPT ![self] = s]
                           /\ mustSee' = [mustSee EXCEPT ![self] = lastReturned[d]]
                           /\ uidLock' = [uidLock EXCEPT ![d] = self]
                  /\ IF getKind'[self] = "upd"
                        THEN /\ permitsInUse' = permitsInUse + 1
                        ELSE /\ TRUE
                             /\ UNCHANGED permitsInUse
                  /\ IF ~ ((getKind'[self] = "rtg" /\ IsUnsafeForGets) \/ (getKind'[self] = "upd" /\ IsUnsafe))
                        THEN /\ pc' = [pc EXCEPT ![self] = "GetLookup"]
                        ELSE /\ pc' = [pc EXCEPT ![self] = "GetMakeSafe"]
                  /\ UNCHANGED << nextSeqNo, operationsLeft, docOfOperation, 
                                  deleteOperations, lastReturned, indexWriter, 
                                  internalReader, commits, 
                                  lastCommittedGeneration, preCommitGeneration, 
                                  processedSeqNos, refreshedCheckpoint, 
                                  pendingCheckpoint, maps, tombstones, 
                                  tombstoneTime, clock, archive, 
                                  archiveMinDeleteTimestamp, archiveUnsafe, 
                                  minSafeGeneration, 
                                  lastUnsafeGenerationForGets, 
                                  versionMapMonitor, refreshLock, flushLock, 
                                  refreshIfNeededMutex, announcedGeneration, 
                                  notificationRecipients, pendingNotifications, 
                                  searchShardStarted, searchGeneration, 
                                  allPermitsHeld, maxGenerationToUpload, 
                                  writeTarget, enforceOwed, mergeTarget, stack, 
                                  refreshForever, thenRefresh, flushForever, 
                                  writeDoc, writeKind, writeSeqNo, 
                                  resolvedVersion, versionInIndexWriter, 
                                  foundVersion, flushedForGet, waitGeneration, 
                                  returnedVersion >>

GetMakeSafe(self) == /\ pc[self] = "GetMakeSafe"
                     /\ versionMapMonitor = Nobody
                     /\ versionMapMonitor' = self
                     /\ IF getKind[self] = "rtg"
                           THEN /\ IF IsUnsafeForGets
                                      THEN /\ IF SafeGenerationForGets # -1
                                                 THEN /\ IF "noBumpOnSkip" \notin Bugs
                                                            THEN /\ lastUnsafeGenerationForGets' = Max2(lastUnsafeGenerationForGets, SafeGenerationForGets)
                                                            ELSE /\ TRUE
                                                                 /\ UNCHANGED lastUnsafeGenerationForGets
                                                      /\ pc' = [pc EXCEPT ![self] = "GetEnforceSafeAccess"]
                                                      /\ UNCHANGED << stack, 
                                                                      refreshForever, 
                                                                      thenRefresh, 
                                                                      flushForever, 
                                                                      flushedForGet >>
                                                 ELSE /\ flushedForGet' = [flushedForGet EXCEPT ![self] = TRUE]
                                                      /\ IF Stateless
                                                            THEN /\ /\ flushForever' = [flushForever EXCEPT ![self] = FALSE]
                                                                    /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Flush",
                                                                                                             pc        |->  "GetEnforceSafeAccess",
                                                                                                             thenRefresh |->  thenRefresh[self],
                                                                                                             flushForever |->  flushForever[self] ] >>
                                                                                                         \o stack[self]]
                                                                    /\ thenRefresh' = [thenRefresh EXCEPT ![self] = TRUE]
                                                                 /\ pc' = [pc EXCEPT ![self] = "FlushStart"]
                                                                 /\ UNCHANGED refreshForever
                                                            ELSE /\ /\ refreshForever' = [refreshForever EXCEPT ![self] = FALSE]
                                                                    /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Refresh",
                                                                                                             pc        |->  "GetEnforceSafeAccess",
                                                                                                             refreshForever |->  refreshForever[self] ] >>
                                                                                                         \o stack[self]]
                                                                 /\ pc' = [pc EXCEPT ![self] = "RefreshBefore"]
                                                                 /\ UNCHANGED << thenRefresh, 
                                                                                 flushForever >>
                                                      /\ UNCHANGED lastUnsafeGenerationForGets
                                      ELSE /\ pc' = [pc EXCEPT ![self] = "GetEnforceSafeAccess"]
                                           /\ UNCHANGED << lastUnsafeGenerationForGets, 
                                                           stack, 
                                                           refreshForever, 
                                                           thenRefresh, 
                                                           flushForever, 
                                                           flushedForGet >>
                           ELSE /\ IF IsUnsafe
                                      THEN /\ /\ refreshForever' = [refreshForever EXCEPT ![self] = FALSE]
                                              /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Refresh",
                                                                                       pc        |->  "GetEnforceSafeAccess",
                                                                                       refreshForever |->  refreshForever[self] ] >>
                                                                                   \o stack[self]]
                                           /\ pc' = [pc EXCEPT ![self] = "RefreshBefore"]
                                      ELSE /\ pc' = [pc EXCEPT ![self] = "GetEnforceSafeAccess"]
                                           /\ UNCHANGED << stack, 
                                                           refreshForever >>
                                /\ UNCHANGED << lastUnsafeGenerationForGets, 
                                                thenRefresh, flushForever, 
                                                flushedForGet >>
                     /\ UNCHANGED << nextSeqNo, operationsLeft, docOfOperation, 
                                     deleteOperations, lastReturned, 
                                     indexWriter, internalReader, commits, 
                                     lastCommittedGeneration, 
                                     preCommitGeneration, processedSeqNos, 
                                     refreshedCheckpoint, pendingCheckpoint, 
                                     maps, tombstones, tombstoneTime, clock, 
                                     archive, archiveMinDeleteTimestamp, 
                                     archiveUnsafe, minSafeGeneration, uidLock, 
                                     refreshLock, flushLock, 
                                     refreshIfNeededMutex, announcedGeneration, 
                                     notificationRecipients, 
                                     pendingNotifications, searchShardStarted, 
                                     searchGeneration, permitsInUse, 
                                     allPermitsHeld, maxGenerationToUpload, 
                                     writeTarget, enforceOwed, mergeTarget, 
                                     writeDoc, writeKind, writeSeqNo, 
                                     resolvedVersion, versionInIndexWriter, 
                                     getDoc, getKind, getShard, mustSee, 
                                     foundVersion, waitGeneration, 
                                     returnedVersion >>

GetEnforceSafeAccess(self) == /\ pc[self] = "GetEnforceSafeAccess"
                              /\ IF flushedForGet[self]
                                    THEN /\ lastUnsafeGenerationForGets' = Max2(lastUnsafeGenerationForGets, lastCommittedGeneration)
                                         /\ flushedForGet' = [flushedForGet EXCEPT ![self] = FALSE]
                                    ELSE /\ TRUE
                                         /\ UNCHANGED << lastUnsafeGenerationForGets, 
                                                         flushedForGet >>
                              /\ IF "enforce" \in Atomic
                                    THEN /\ maps' = [maps EXCEPT !.needsSafeAccess = TRUE]
                                         /\ UNCHANGED enforceOwed
                                    ELSE /\ \/ /\ maps' = [maps EXCEPT !.needsSafeAccess = TRUE]
                                               /\ UNCHANGED enforceOwed
                                            \/ /\ enforceOwed' = [enforceOwed EXCEPT ![self] = TRUE]
                                               /\ maps' = maps
                              /\ versionMapMonitor' = Nobody
                              /\ pc' = [pc EXCEPT ![self] = "GetLookup"]
                              /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                              docOfOperation, deleteOperations, 
                                              lastReturned, indexWriter, 
                                              internalReader, commits, 
                                              lastCommittedGeneration, 
                                              preCommitGeneration, 
                                              processedSeqNos, 
                                              refreshedCheckpoint, 
                                              pendingCheckpoint, tombstones, 
                                              tombstoneTime, clock, archive, 
                                              archiveMinDeleteTimestamp, 
                                              archiveUnsafe, minSafeGeneration, 
                                              uidLock, refreshLock, flushLock, 
                                              refreshIfNeededMutex, 
                                              announcedGeneration, 
                                              notificationRecipients, 
                                              pendingNotifications, 
                                              searchShardStarted, 
                                              searchGeneration, permitsInUse, 
                                              allPermitsHeld, 
                                              maxGenerationToUpload, 
                                              writeTarget, mergeTarget, stack, 
                                              refreshForever, thenRefresh, 
                                              flushForever, writeDoc, 
                                              writeKind, writeSeqNo, 
                                              resolvedVersion, 
                                              versionInIndexWriter, getDoc, 
                                              getKind, getShard, mustSee, 
                                              foundVersion, waitGeneration, 
                                              returnedVersion >>

GetLookup(self) == /\ pc[self] = "GetLookup"
                   /\ IF enforceOwed[self]
                         THEN /\ maps' = [maps EXCEPT !.needsSafeAccess = TRUE]
                              /\ enforceOwed' = [enforceOwed EXCEPT ![self] = FALSE]
                         ELSE /\ TRUE
                              /\ UNCHANGED << maps, enforceOwed >>
                   /\ foundVersion' = [foundVersion EXCEPT ![self] = IF getKind[self] = "rtg" THEN GetUnderLock(getDoc[self]) ELSE GetForWriteUnderLock(getDoc[self])]
                   /\ uidLock' = [uidLock EXCEPT ![getDoc[self]] = Nobody]
                   /\ IF foundVersion'[self] = 0
                         THEN /\ IF getKind[self] = "rtg" /\ Stateless
                                    THEN /\ waitGeneration' = [waitGeneration EXCEPT ![self] = lastUnsafeGenerationForGets]
                                         /\ pc' = [pc EXCEPT ![self] = "GetWaitOnSearchShard"]
                                    ELSE /\ pc' = [pc EXCEPT ![self] = "GetReadInternalReader"]
                                         /\ UNCHANGED waitGeneration
                              /\ UNCHANGED returnedVersion
                         ELSE /\ IF foundVersion'[self] \in deleteOperations
                                    THEN /\ returnedVersion' = [returnedVersion EXCEPT ![self] = 0]
                                         /\ pc' = [pc EXCEPT ![self] = "GetReturned"]
                                    ELSE /\ \/ /\ returnedVersion' = [returnedVersion EXCEPT ![self] = foundVersion'[self]]
                                               /\ pc' = [pc EXCEPT ![self] = "GetReturned"]
                                            \/ /\ IF refreshedCheckpoint >= foundVersion'[self] \/ "noRefreshIfNeeded" \in Bugs
                                                     THEN /\ pc' = [pc EXCEPT ![self] = "GetReadInternalReader"]
                                                     ELSE /\ pc' = [pc EXCEPT ![self] = "GetRefreshIfNeeded"]
                                               /\ UNCHANGED returnedVersion
                              /\ UNCHANGED waitGeneration
                   /\ UNCHANGED << nextSeqNo, operationsLeft, docOfOperation, 
                                   deleteOperations, lastReturned, indexWriter, 
                                   internalReader, commits, 
                                   lastCommittedGeneration, 
                                   preCommitGeneration, processedSeqNos, 
                                   refreshedCheckpoint, pendingCheckpoint, 
                                   tombstones, tombstoneTime, clock, archive, 
                                   archiveMinDeleteTimestamp, archiveUnsafe, 
                                   minSafeGeneration, 
                                   lastUnsafeGenerationForGets, 
                                   versionMapMonitor, refreshLock, flushLock, 
                                   refreshIfNeededMutex, announcedGeneration, 
                                   notificationRecipients, 
                                   pendingNotifications, searchShardStarted, 
                                   searchGeneration, permitsInUse, 
                                   allPermitsHeld, maxGenerationToUpload, 
                                   writeTarget, mergeTarget, stack, 
                                   refreshForever, thenRefresh, flushForever, 
                                   writeDoc, writeKind, writeSeqNo, 
                                   resolvedVersion, versionInIndexWriter, 
                                   getDoc, getKind, getShard, mustSee, 
                                   flushedForGet >>

GetRefreshIfNeeded(self) == /\ pc[self] = "GetRefreshIfNeeded"
                            /\ refreshIfNeededMutex = Nobody
                            /\ refreshIfNeededMutex' = self
                            /\ IF refreshedCheckpoint < foundVersion[self]
                                  THEN /\ IF getKind[self] = "rtg" /\ Stateless
                                             THEN /\ /\ flushForever' = [flushForever EXCEPT ![self] = FALSE]
                                                     /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Flush",
                                                                                              pc        |->  "GetReadInternalReader",
                                                                                              thenRefresh |->  thenRefresh[self],
                                                                                              flushForever |->  flushForever[self] ] >>
                                                                                          \o stack[self]]
                                                     /\ thenRefresh' = [thenRefresh EXCEPT ![self] = TRUE]
                                                  /\ pc' = [pc EXCEPT ![self] = "FlushStart"]
                                                  /\ UNCHANGED refreshForever
                                             ELSE /\ /\ refreshForever' = [refreshForever EXCEPT ![self] = FALSE]
                                                     /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Refresh",
                                                                                              pc        |->  "GetReadInternalReader",
                                                                                              refreshForever |->  refreshForever[self] ] >>
                                                                                          \o stack[self]]
                                                  /\ pc' = [pc EXCEPT ![self] = "RefreshBefore"]
                                                  /\ UNCHANGED << thenRefresh, 
                                                                  flushForever >>
                                  ELSE /\ pc' = [pc EXCEPT ![self] = "GetReadInternalReader"]
                                       /\ UNCHANGED << stack, refreshForever, 
                                                       thenRefresh, 
                                                       flushForever >>
                            /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                            docOfOperation, deleteOperations, 
                                            lastReturned, indexWriter, 
                                            internalReader, commits, 
                                            lastCommittedGeneration, 
                                            preCommitGeneration, 
                                            processedSeqNos, 
                                            refreshedCheckpoint, 
                                            pendingCheckpoint, maps, 
                                            tombstones, tombstoneTime, clock, 
                                            archive, archiveMinDeleteTimestamp, 
                                            archiveUnsafe, minSafeGeneration, 
                                            lastUnsafeGenerationForGets, 
                                            uidLock, versionMapMonitor, 
                                            refreshLock, flushLock, 
                                            announcedGeneration, 
                                            notificationRecipients, 
                                            pendingNotifications, 
                                            searchShardStarted, 
                                            searchGeneration, permitsInUse, 
                                            allPermitsHeld, 
                                            maxGenerationToUpload, writeTarget, 
                                            enforceOwed, mergeTarget, writeDoc, 
                                            writeKind, writeSeqNo, 
                                            resolvedVersion, 
                                            versionInIndexWriter, getDoc, 
                                            getKind, getShard, mustSee, 
                                            foundVersion, flushedForGet, 
                                            waitGeneration, returnedVersion >>

GetReadInternalReader(self) == /\ pc[self] = "GetReadInternalReader"
                               /\ IF refreshIfNeededMutex = self
                                     THEN /\ refreshIfNeededMutex' = Nobody
                                     ELSE /\ TRUE
                                          /\ UNCHANGED refreshIfNeededMutex
                               /\ returnedVersion' = [returnedVersion EXCEPT ![self] = LiveVersion(internalReader[getDoc[self]])]
                               /\ pc' = [pc EXCEPT ![self] = "GetReturned"]
                               /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                               docOfOperation, 
                                               deleteOperations, lastReturned, 
                                               indexWriter, internalReader, 
                                               commits, 
                                               lastCommittedGeneration, 
                                               preCommitGeneration, 
                                               processedSeqNos, 
                                               refreshedCheckpoint, 
                                               pendingCheckpoint, maps, 
                                               tombstones, tombstoneTime, 
                                               clock, archive, 
                                               archiveMinDeleteTimestamp, 
                                               archiveUnsafe, 
                                               minSafeGeneration, 
                                               lastUnsafeGenerationForGets, 
                                               uidLock, versionMapMonitor, 
                                               refreshLock, flushLock, 
                                               announcedGeneration, 
                                               notificationRecipients, 
                                               pendingNotifications, 
                                               searchShardStarted, 
                                               searchGeneration, permitsInUse, 
                                               allPermitsHeld, 
                                               maxGenerationToUpload, 
                                               writeTarget, enforceOwed, 
                                               mergeTarget, stack, 
                                               refreshForever, thenRefresh, 
                                               flushForever, writeDoc, 
                                               writeKind, writeSeqNo, 
                                               resolvedVersion, 
                                               versionInIndexWriter, getDoc, 
                                               getKind, getShard, mustSee, 
                                               foundVersion, flushedForGet, 
                                               waitGeneration >>

GetWaitOnSearchShard(self) == /\ pc[self] = "GetWaitOnSearchShard"
                              /\ searchGeneration[getShard[self]] >= waitGeneration[self]
                              /\ returnedVersion' = [returnedVersion EXCEPT ![self] = LiveVersion(commits[searchGeneration[getShard[self]]][getDoc[self]])]
                              /\ pc' = [pc EXCEPT ![self] = "GetReturned"]
                              /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                              docOfOperation, deleteOperations, 
                                              lastReturned, indexWriter, 
                                              internalReader, commits, 
                                              lastCommittedGeneration, 
                                              preCommitGeneration, 
                                              processedSeqNos, 
                                              refreshedCheckpoint, 
                                              pendingCheckpoint, maps, 
                                              tombstones, tombstoneTime, clock, 
                                              archive, 
                                              archiveMinDeleteTimestamp, 
                                              archiveUnsafe, minSafeGeneration, 
                                              lastUnsafeGenerationForGets, 
                                              uidLock, versionMapMonitor, 
                                              refreshLock, flushLock, 
                                              refreshIfNeededMutex, 
                                              announcedGeneration, 
                                              notificationRecipients, 
                                              pendingNotifications, 
                                              searchShardStarted, 
                                              searchGeneration, permitsInUse, 
                                              allPermitsHeld, 
                                              maxGenerationToUpload, 
                                              writeTarget, enforceOwed, 
                                              mergeTarget, stack, 
                                              refreshForever, thenRefresh, 
                                              flushForever, writeDoc, 
                                              writeKind, writeSeqNo, 
                                              resolvedVersion, 
                                              versionInIndexWriter, getDoc, 
                                              getKind, getShard, mustSee, 
                                              foundVersion, flushedForGet, 
                                              waitGeneration >>

GetReturned(self) == /\ pc[self] = "GetReturned"
                     /\ IF getKind[self] = "upd"
                           THEN /\ permitsInUse' = permitsInUse - 1
                           ELSE /\ TRUE
                                /\ UNCHANGED permitsInUse
                     /\ getDoc' = [getDoc EXCEPT ![self] = NoDoc]
                     /\ getKind' = [getKind EXCEPT ![self] = "none"]
                     /\ getShard' = [getShard EXCEPT ![self] = Nobody]
                     /\ mustSee' = [mustSee EXCEPT ![self] = 0]
                     /\ foundVersion' = [foundVersion EXCEPT ![self] = 0]
                     /\ waitGeneration' = [waitGeneration EXCEPT ![self] = 0]
                     /\ returnedVersion' = [returnedVersion EXCEPT ![self] = 0]
                     /\ pc' = [pc EXCEPT ![self] = "GetStart"]
                     /\ UNCHANGED << nextSeqNo, operationsLeft, docOfOperation, 
                                     deleteOperations, lastReturned, 
                                     indexWriter, internalReader, commits, 
                                     lastCommittedGeneration, 
                                     preCommitGeneration, processedSeqNos, 
                                     refreshedCheckpoint, pendingCheckpoint, 
                                     maps, tombstones, tombstoneTime, clock, 
                                     archive, archiveMinDeleteTimestamp, 
                                     archiveUnsafe, minSafeGeneration, 
                                     lastUnsafeGenerationForGets, uidLock, 
                                     versionMapMonitor, refreshLock, flushLock, 
                                     refreshIfNeededMutex, announcedGeneration, 
                                     notificationRecipients, 
                                     pendingNotifications, searchShardStarted, 
                                     searchGeneration, allPermitsHeld, 
                                     maxGenerationToUpload, writeTarget, 
                                     enforceOwed, mergeTarget, stack, 
                                     refreshForever, thenRefresh, flushForever, 
                                     writeDoc, writeKind, writeSeqNo, 
                                     resolvedVersion, versionInIndexWriter, 
                                     flushedForGet >>

Getter(self) == GetStart(self) \/ GetMakeSafe(self)
                   \/ GetEnforceSafeAccess(self) \/ GetLookup(self)
                   \/ GetRefreshIfNeeded(self)
                   \/ GetReadInternalReader(self)
                   \/ GetWaitOnSearchShard(self) \/ GetReturned(self)

BackgroundRefresh == /\ pc["refresher"] = "BackgroundRefresh"
                     /\ BgRefresh
                     /\ /\ refreshForever' = [refreshForever EXCEPT !["refresher"] = TRUE]
                        /\ stack' = [stack EXCEPT !["refresher"] = << [ procedure |->  "Refresh",
                                                                        pc        |->  "BackgroundRefreshStopped",
                                                                        refreshForever |->  refreshForever["refresher"] ] >>
                                                                    \o stack["refresher"]]
                     /\ pc' = [pc EXCEPT !["refresher"] = "RefreshBefore"]
                     /\ UNCHANGED << nextSeqNo, operationsLeft, docOfOperation, 
                                     deleteOperations, lastReturned, 
                                     indexWriter, internalReader, commits, 
                                     lastCommittedGeneration, 
                                     preCommitGeneration, processedSeqNos, 
                                     refreshedCheckpoint, pendingCheckpoint, 
                                     maps, tombstones, tombstoneTime, clock, 
                                     archive, archiveMinDeleteTimestamp, 
                                     archiveUnsafe, minSafeGeneration, 
                                     lastUnsafeGenerationForGets, uidLock, 
                                     versionMapMonitor, refreshLock, flushLock, 
                                     refreshIfNeededMutex, announcedGeneration, 
                                     notificationRecipients, 
                                     pendingNotifications, searchShardStarted, 
                                     searchGeneration, permitsInUse, 
                                     allPermitsHeld, maxGenerationToUpload, 
                                     writeTarget, enforceOwed, mergeTarget, 
                                     thenRefresh, flushForever, writeDoc, 
                                     writeKind, writeSeqNo, resolvedVersion, 
                                     versionInIndexWriter, getDoc, getKind, 
                                     getShard, mustSee, foundVersion, 
                                     flushedForGet, waitGeneration, 
                                     returnedVersion >>

BackgroundRefreshStopped == /\ pc["refresher"] = "BackgroundRefreshStopped"
                            /\ TRUE
                            /\ pc' = [pc EXCEPT !["refresher"] = "Done"]
                            /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                            docOfOperation, deleteOperations, 
                                            lastReturned, indexWriter, 
                                            internalReader, commits, 
                                            lastCommittedGeneration, 
                                            preCommitGeneration, 
                                            processedSeqNos, 
                                            refreshedCheckpoint, 
                                            pendingCheckpoint, maps, 
                                            tombstones, tombstoneTime, clock, 
                                            archive, archiveMinDeleteTimestamp, 
                                            archiveUnsafe, minSafeGeneration, 
                                            lastUnsafeGenerationForGets, 
                                            uidLock, versionMapMonitor, 
                                            refreshLock, flushLock, 
                                            refreshIfNeededMutex, 
                                            announcedGeneration, 
                                            notificationRecipients, 
                                            pendingNotifications, 
                                            searchShardStarted, 
                                            searchGeneration, permitsInUse, 
                                            allPermitsHeld, 
                                            maxGenerationToUpload, writeTarget, 
                                            enforceOwed, mergeTarget, stack, 
                                            refreshForever, thenRefresh, 
                                            flushForever, writeDoc, writeKind, 
                                            writeSeqNo, resolvedVersion, 
                                            versionInIndexWriter, getDoc, 
                                            getKind, getShard, mustSee, 
                                            foundVersion, flushedForGet, 
                                            waitGeneration, returnedVersion >>

Refresher == BackgroundRefresh \/ BackgroundRefreshStopped

BackgroundFlush == /\ pc["flusher"] = "BackgroundFlush"
                   /\ BgFlush /\ Stateless
                   /\ /\ flushForever' = [flushForever EXCEPT !["flusher"] = TRUE]
                      /\ stack' = [stack EXCEPT !["flusher"] = << [ procedure |->  "Flush",
                                                                    pc        |->  "BackgroundFlushStopped",
                                                                    thenRefresh |->  thenRefresh["flusher"],
                                                                    flushForever |->  flushForever["flusher"] ] >>
                                                                \o stack["flusher"]]
                      /\ thenRefresh' = [thenRefresh EXCEPT !["flusher"] = FALSE]
                   /\ pc' = [pc EXCEPT !["flusher"] = "FlushStart"]
                   /\ UNCHANGED << nextSeqNo, operationsLeft, docOfOperation, 
                                   deleteOperations, lastReturned, indexWriter, 
                                   internalReader, commits, 
                                   lastCommittedGeneration, 
                                   preCommitGeneration, processedSeqNos, 
                                   refreshedCheckpoint, pendingCheckpoint, 
                                   maps, tombstones, tombstoneTime, clock, 
                                   archive, archiveMinDeleteTimestamp, 
                                   archiveUnsafe, minSafeGeneration, 
                                   lastUnsafeGenerationForGets, uidLock, 
                                   versionMapMonitor, refreshLock, flushLock, 
                                   refreshIfNeededMutex, announcedGeneration, 
                                   notificationRecipients, 
                                   pendingNotifications, searchShardStarted, 
                                   searchGeneration, permitsInUse, 
                                   allPermitsHeld, maxGenerationToUpload, 
                                   writeTarget, enforceOwed, mergeTarget, 
                                   refreshForever, writeDoc, writeKind, 
                                   writeSeqNo, resolvedVersion, 
                                   versionInIndexWriter, getDoc, getKind, 
                                   getShard, mustSee, foundVersion, 
                                   flushedForGet, waitGeneration, 
                                   returnedVersion >>

BackgroundFlushStopped == /\ pc["flusher"] = "BackgroundFlushStopped"
                          /\ TRUE
                          /\ pc' = [pc EXCEPT !["flusher"] = "Done"]
                          /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                          docOfOperation, deleteOperations, 
                                          lastReturned, indexWriter, 
                                          internalReader, commits, 
                                          lastCommittedGeneration, 
                                          preCommitGeneration, processedSeqNos, 
                                          refreshedCheckpoint, 
                                          pendingCheckpoint, maps, tombstones, 
                                          tombstoneTime, clock, archive, 
                                          archiveMinDeleteTimestamp, 
                                          archiveUnsafe, minSafeGeneration, 
                                          lastUnsafeGenerationForGets, uidLock, 
                                          versionMapMonitor, refreshLock, 
                                          flushLock, refreshIfNeededMutex, 
                                          announcedGeneration, 
                                          notificationRecipients, 
                                          pendingNotifications, 
                                          searchShardStarted, searchGeneration, 
                                          permitsInUse, allPermitsHeld, 
                                          maxGenerationToUpload, writeTarget, 
                                          enforceOwed, mergeTarget, stack, 
                                          refreshForever, thenRefresh, 
                                          flushForever, writeDoc, writeKind, 
                                          writeSeqNo, resolvedVersion, 
                                          versionInIndexWriter, getDoc, 
                                          getKind, getShard, mustSee, 
                                          foundVersion, flushedForGet, 
                                          waitGeneration, returnedVersion >>

Flusher == BackgroundFlush \/ BackgroundFlushStopped

HandoffAcquirePermits == /\ pc["handoff"] = "HandoffAcquirePermits"
                         /\ Relocation /\ permitsInUse = 0
                         /\ allPermitsHeld' = TRUE
                         /\ pc' = [pc EXCEPT !["handoff"] = "HandoffFinalFlush"]
                         /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                         docOfOperation, deleteOperations, 
                                         lastReturned, indexWriter, 
                                         internalReader, commits, 
                                         lastCommittedGeneration, 
                                         preCommitGeneration, processedSeqNos, 
                                         refreshedCheckpoint, 
                                         pendingCheckpoint, maps, tombstones, 
                                         tombstoneTime, clock, archive, 
                                         archiveMinDeleteTimestamp, 
                                         archiveUnsafe, minSafeGeneration, 
                                         lastUnsafeGenerationForGets, uidLock, 
                                         versionMapMonitor, refreshLock, 
                                         flushLock, refreshIfNeededMutex, 
                                         announcedGeneration, 
                                         notificationRecipients, 
                                         pendingNotifications, 
                                         searchShardStarted, searchGeneration, 
                                         permitsInUse, maxGenerationToUpload, 
                                         writeTarget, enforceOwed, mergeTarget, 
                                         stack, refreshForever, thenRefresh, 
                                         flushForever, writeDoc, writeKind, 
                                         writeSeqNo, resolvedVersion, 
                                         versionInIndexWriter, getDoc, getKind, 
                                         getShard, mustSee, foundVersion, 
                                         flushedForGet, waitGeneration, 
                                         returnedVersion >>

HandoffFinalFlush == /\ pc["handoff"] = "HandoffFinalFlush"
                     /\ flushLock = Nobody
                     /\ IF indexWriter # commits[Max(DOMAIN commits)]
                           THEN /\ /\ flushForever' = [flushForever EXCEPT !["handoff"] = FALSE]
                                   /\ stack' = [stack EXCEPT !["handoff"] = << [ procedure |->  "Flush",
                                                                                 pc        |->  "HandoffPinUploadBound",
                                                                                 thenRefresh |->  thenRefresh["handoff"],
                                                                                 flushForever |->  flushForever["handoff"] ] >>
                                                                             \o stack["handoff"]]
                                   /\ thenRefresh' = [thenRefresh EXCEPT !["handoff"] = FALSE]
                                /\ pc' = [pc EXCEPT !["handoff"] = "FlushStart"]
                           ELSE /\ pc' = [pc EXCEPT !["handoff"] = "HandoffPinUploadBound"]
                                /\ UNCHANGED << stack, thenRefresh, 
                                                flushForever >>
                     /\ UNCHANGED << nextSeqNo, operationsLeft, docOfOperation, 
                                     deleteOperations, lastReturned, 
                                     indexWriter, internalReader, commits, 
                                     lastCommittedGeneration, 
                                     preCommitGeneration, processedSeqNos, 
                                     refreshedCheckpoint, pendingCheckpoint, 
                                     maps, tombstones, tombstoneTime, clock, 
                                     archive, archiveMinDeleteTimestamp, 
                                     archiveUnsafe, minSafeGeneration, 
                                     lastUnsafeGenerationForGets, uidLock, 
                                     versionMapMonitor, refreshLock, flushLock, 
                                     refreshIfNeededMutex, announcedGeneration, 
                                     notificationRecipients, 
                                     pendingNotifications, searchShardStarted, 
                                     searchGeneration, permitsInUse, 
                                     allPermitsHeld, maxGenerationToUpload, 
                                     writeTarget, enforceOwed, mergeTarget, 
                                     refreshForever, writeDoc, writeKind, 
                                     writeSeqNo, resolvedVersion, 
                                     versionInIndexWriter, getDoc, getKind, 
                                     getShard, mustSee, foundVersion, 
                                     flushedForGet, waitGeneration, 
                                     returnedVersion >>

HandoffPinUploadBound == /\ pc["handoff"] = "HandoffPinUploadBound"
                         /\ maxGenerationToUpload' = Max(DOMAIN commits)
                         /\ pc' = [pc EXCEPT !["handoff"] = "HandoffInProgress"]
                         /\ UNCHANGED << nextSeqNo, operationsLeft, 
                                         docOfOperation, deleteOperations, 
                                         lastReturned, indexWriter, 
                                         internalReader, commits, 
                                         lastCommittedGeneration, 
                                         preCommitGeneration, processedSeqNos, 
                                         refreshedCheckpoint, 
                                         pendingCheckpoint, maps, tombstones, 
                                         tombstoneTime, clock, archive, 
                                         archiveMinDeleteTimestamp, 
                                         archiveUnsafe, minSafeGeneration, 
                                         lastUnsafeGenerationForGets, uidLock, 
                                         versionMapMonitor, refreshLock, 
                                         flushLock, refreshIfNeededMutex, 
                                         announcedGeneration, 
                                         notificationRecipients, 
                                         pendingNotifications, 
                                         searchShardStarted, searchGeneration, 
                                         permitsInUse, allPermitsHeld, 
                                         writeTarget, enforceOwed, mergeTarget, 
                                         stack, refreshForever, thenRefresh, 
                                         flushForever, writeDoc, writeKind, 
                                         writeSeqNo, resolvedVersion, 
                                         versionInIndexWriter, getDoc, getKind, 
                                         getShard, mustSee, foundVersion, 
                                         flushedForGet, waitGeneration, 
                                         returnedVersion >>

HandoffInProgress == /\ pc["handoff"] = "HandoffInProgress"
                     /\ TRUE
                     /\ pc' = [pc EXCEPT !["handoff"] = "Done"]
                     /\ UNCHANGED << nextSeqNo, operationsLeft, docOfOperation, 
                                     deleteOperations, lastReturned, 
                                     indexWriter, internalReader, commits, 
                                     lastCommittedGeneration, 
                                     preCommitGeneration, processedSeqNos, 
                                     refreshedCheckpoint, pendingCheckpoint, 
                                     maps, tombstones, tombstoneTime, clock, 
                                     archive, archiveMinDeleteTimestamp, 
                                     archiveUnsafe, minSafeGeneration, 
                                     lastUnsafeGenerationForGets, uidLock, 
                                     versionMapMonitor, refreshLock, flushLock, 
                                     refreshIfNeededMutex, announcedGeneration, 
                                     notificationRecipients, 
                                     pendingNotifications, searchShardStarted, 
                                     searchGeneration, permitsInUse, 
                                     allPermitsHeld, maxGenerationToUpload, 
                                     writeTarget, enforceOwed, mergeTarget, 
                                     stack, refreshForever, thenRefresh, 
                                     flushForever, writeDoc, writeKind, 
                                     writeSeqNo, resolvedVersion, 
                                     versionInIndexWriter, getDoc, getKind, 
                                     getShard, mustSee, foundVersion, 
                                     flushedForGet, waitGeneration, 
                                     returnedVersion >>

Handoff == HandoffAcquirePermits \/ HandoffFinalFlush
              \/ HandoffPinUploadBound \/ HandoffInProgress

EnvironmentStep == /\ pc["environment"] = "EnvironmentStep"
                   /\ \/ /\ \E s \in {x \in LateShards : ~searchShardStarted[x]}:
                              /\ searchShardStarted' = [searchShardStarted EXCEPT ![s] = TRUE]
                              /\ searchGeneration' = [searchGeneration EXCEPT ![s] = announcedGeneration]
                         /\ UNCHANGED <<tombstones, archive, archiveMinDeleteTimestamp, archiveUnsafe, pendingNotifications, writeTarget, mergeTarget>>
                      \/ /\ \E s \in {x \in SearchShards : searchShardStarted[x]}:
                              \E g \in (searchGeneration[s] + 1)..announcedGeneration:
                                searchGeneration' = [searchGeneration EXCEPT ![s] = g]
                         /\ UNCHANGED <<tombstones, archive, archiveMinDeleteTimestamp, archiveUnsafe, pendingNotifications, searchShardStarted, writeTarget, mergeTarget>>
                      \/ /\ \E g \in {x \in pendingNotifications :
                                        \A s \in notificationRecipients[x] : searchGeneration[s] >= x}:
                              /\ IF g >= minSafeGeneration
                                    THEN /\ archiveUnsafe' = FALSE
                                    ELSE /\ TRUE
                                         /\ UNCHANGED archiveUnsafe
                              /\ archiveMinDeleteTimestamp' = Min({archive[k].minDeleteTimestamp : k \in {x \in ArchiveKeys : x > g}} \cup {MaxTimestamp})
                              /\ archive' = [k \in ArchiveKeys |-> IF k <= g THEN EmptyBucket ELSE archive[k]]
                              /\ writeTarget' = [w \in Writers |-> IF writeTarget[w] \in ArchiveKeys /\ writeTarget[w] <= g
                                                                   THEN TargetGone ELSE writeTarget[w]]
                              /\ IF mergeTarget \in ArchiveKeys /\ mergeTarget <= g
                                    THEN /\ mergeTarget' = MergeGone
                                    ELSE /\ TRUE
                                         /\ UNCHANGED mergeTarget
                              /\ pendingNotifications' = pendingNotifications \ {g}
                         /\ UNCHANGED <<tombstones, searchShardStarted, searchGeneration>>
                      \/ /\ \E d \in {x \in Docs : uidLock[x] = Nobody /\ CanRemoveTombstone(x)}:
                              tombstones' = [tombstones EXCEPT ![d] = 0]
                         /\ UNCHANGED <<archive, archiveMinDeleteTimestamp, archiveUnsafe, pendingNotifications, searchShardStarted, searchGeneration, writeTarget, mergeTarget>>
                   /\ pc' = [pc EXCEPT !["environment"] = "EnvironmentStep"]
                   /\ UNCHANGED << nextSeqNo, operationsLeft, docOfOperation, 
                                   deleteOperations, lastReturned, indexWriter, 
                                   internalReader, commits, 
                                   lastCommittedGeneration, 
                                   preCommitGeneration, processedSeqNos, 
                                   refreshedCheckpoint, pendingCheckpoint, 
                                   maps, tombstoneTime, clock, 
                                   minSafeGeneration, 
                                   lastUnsafeGenerationForGets, uidLock, 
                                   versionMapMonitor, refreshLock, flushLock, 
                                   refreshIfNeededMutex, announcedGeneration, 
                                   notificationRecipients, permitsInUse, 
                                   allPermitsHeld, maxGenerationToUpload, 
                                   enforceOwed, stack, refreshForever, 
                                   thenRefresh, flushForever, writeDoc, 
                                   writeKind, writeSeqNo, resolvedVersion, 
                                   versionInIndexWriter, getDoc, getKind, 
                                   getShard, mustSee, foundVersion, 
                                   flushedForGet, waitGeneration, 
                                   returnedVersion >>

Environment == EnvironmentStep

Next == Refresher \/ Flusher \/ Handoff \/ Environment
           \/ (\E self \in ProcSet: Refresh(self) \/ Flush(self))
           \/ (\E self \in Writers: Writer(self))
           \/ (\E self \in Getters: Getter(self))

Spec == Init /\ [][Next]_vars

\* END TRANSLATION

Symmetry == Permutations(Docs) \cup Permutations(Writers) \cup Permutations(Getters)
            \cup Permutations(SearchShards \ LateShards) \cup Permutations(LateShards)

(***************************************************************************)
(* Type invariant                                                          *)
(***************************************************************************)
Entries == [Docs -> 0..MaxSeqNo]
Lookups == [entries : Entries, unsafe : BOOLEAN, minDeleteTimestamp : 1..MaxTimestamp]

TypeOK ==
    /\ nextSeqNo \in 1..(MaxSeqNo + 1)
    /\ operationsLeft \in 0..MaxSeqNo
    /\ docOfOperation \in [SeqNos -> Docs \cup {NoDoc}]
    /\ deleteOperations \subseteq SeqNos
    /\ lastReturned \in Entries /\ indexWriter \in Entries /\ internalReader \in Entries
    /\ DOMAIN commits \subseteq Generations
    /\ \A g \in DOMAIN commits : commits[g] \in Entries
    /\ lastCommittedGeneration \in Generations
    /\ preCommitGeneration \in Generations
    /\ announcedGeneration \in Generations
    /\ processedSeqNos \subseteq SeqNos
    /\ refreshedCheckpoint \in 0..MaxSeqNo /\ pendingCheckpoint \in 0..MaxSeqNo
    /\ maps \in [current : Lookups, old : Lookups,
                 needsSafeAccess : BOOLEAN, previousMapsNeededSafeAccess : BOOLEAN]
    /\ tombstones \in Entries /\ tombstoneTime \in Entries
    /\ clock \in 1..MaxTimestamp
    /\ archive \in [ArchiveKeys -> [entries : Entries, minDeleteTimestamp : 1..MaxTimestamp]]
    /\ archiveMinDeleteTimestamp \in 1..MaxTimestamp
    /\ archiveUnsafe \in BOOLEAN
    /\ minSafeGeneration \in -1..(MaxGen + 1)
    /\ lastUnsafeGenerationForGets \in Generations
    /\ uidLock \in [Docs -> Writers \cup Getters \cup {Nobody}]
    /\ notificationRecipients \in [Generations -> SUBSET SearchShards]
    /\ pendingNotifications \subseteq Generations
    /\ searchShardStarted \in [SearchShards -> BOOLEAN]
    /\ searchGeneration \in [SearchShards -> Generations]
    /\ permitsInUse \in 0..(Cardinality(Writers) + Cardinality(Getters))
    /\ allPermitsHeld \in BOOLEAN
    /\ maxGenerationToUpload \in 0..(MaxGen + 1)
    /\ writeTarget \in [Writers -> {TargetNone, TargetCurrent, TargetOld, TargetGone} \cup ArchiveKeys]
    /\ mergeTarget \in {MergeNone, MergeGone} \cup ArchiveKeys

(***************************************************************************)
(* Real-time get: the get returns the document as some operation left it,  *)
(* and that operation is no older than the last one that had returned      *)
(* when the get took the uid lock. Not found is right only if nothing had  *)
(* returned yet or the document was deleted at or after that point.        *)
(***************************************************************************)
GetIsCorrect(g) ==
    IF returnedVersion[g] = 0
    THEN \/ mustSee[g] = 0
         \/ \E s \in mustSee[g]..(nextSeqNo - 1) : docOfOperation[s] = getDoc[g] /\ s \in deleteOperations
    ELSE /\ returnedVersion[g] >= mustSee[g]
         /\ docOfOperation[returnedVersion[g]] = getDoc[g]
         /\ returnedVersion[g] \notin deleteOperations

GetCorrect == \A g \in Getters : pc[g] = "GetReturned" => GetIsCorrect(g)

\* The same for the read an update does (IE#getForUpdate) alone.
UpdateGetCorrect ==
    \A g \in Getters : (pc[g] = "GetReturned" /\ getKind[g] = "upd") => GetIsCorrect(g)

(***************************************************************************)
(* Write path: under the uid lock, resolveDocVersion sees the document as  *)
(* the IndexWriter has it. A stale answer makes an update look like a      *)
(* create.                                                                 *)
(***************************************************************************)
PlanSeesTruth ==
    \A w \in Writers : pc[w] = "WriteVersionMapRead" /\ writeKind[w] \in {"index", "delete"} =>
        resolvedVersion[w] = LiveVersion(versionInIndexWriter[w])

(***************************************************************************)
(* A get is never told to wait for a generation that is not committed.     *)
(***************************************************************************)
LastUnsafeGenCommitted == lastUnsafeGenerationForGets <= lastCommittedGeneration

(***************************************************************************)
(* A get is never parked on a generation this primary does not announce to *)
(* search shards (it would wait for some later commit, or for another      *)
(* primary, to move the search shard past it).                             *)
(***************************************************************************)
WaitGenAnnounced ==
    \A g \in Getters : pc[g] = "GetWaitOnSearchShard" => waitGeneration[g] <= announcedGeneration

(***************************************************************************)
(* The lemma the stateless protocol rests on (it is also what              *)
(* TransportEnsureDocsSearchableAction relies on): while the version map   *)
(* is safe for gets and has no entry for a document nobody is writing,     *)
(* every started search shard that reached lastUnsafeGenerationForGets     *)
(* reads that document as the IndexWriter has it.                          *)
(***************************************************************************)
MissMeansSearchable ==
    Stateless =>
        \A d \in Docs :
            (uidLock[d] = Nobody /\ ~IsUnsafeForGets /\ GetUnderLock(d) = 0) =>
                \A s \in SearchShards :
                    (searchShardStarted[s] /\ searchGeneration[s] >= lastUnsafeGenerationForGets) =>
                        LiveVersion(commits[searchGeneration[s]][d]) = LiveVersion(indexWriter[d])

(***************************************************************************)
(* SLVMA.minDeleteTimestamp is the minimum over the archived lookups.      *)
(***************************************************************************)
ArchiveMinDeleteTimestampExact ==
    archiveMinDeleteTimestamp = Min({archive[k].minDeleteTimestamp : k \in ArchiveKeys} \cup {MaxTimestamp})

(***************************************************************************)
(* `old` is the empty lookup outside a refresh.                            *)
(***************************************************************************)
OldEmptyOutsideRefresh == refreshLock = Nobody => maps.old = EmptyLookup

(***************************************************************************)
(* With today's flush ordering an unsafe archive needs at most two more    *)
(* commits: minSafeGeneration is at most lastCommitted + 2.                *)
(***************************************************************************)
MinSafeGenerationBound == archiveUnsafe => minSafeGeneration <= lastCommittedGeneration + 2

=============================================================================
