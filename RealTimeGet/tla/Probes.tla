------------------------------- MODULE Probes -------------------------------
(***************************************************************************)
(* Reachability probes. Each "invariant" claims a path is never taken, so  *)
(* a TLC violation shows the path is reachable in the model. They guard    *)
(* against a model that passes only because the interesting behaviour      *)
(* cannot happen in it. Run with ./probes.sh.                              *)
(***************************************************************************)
EXTENDS RealTimeGet

\* a get parks on a search shard that has yet to reach the generation
GetWaitsForNewerGeneration ==
    \A g \in Getters : pc[g] = "GetWaitOnSearchShard" => searchGeneration[getShard[g]] >= waitGeneration[g]
\* a get flushes because the map is unsafe
GetFlushes == \A g \in Getters : ~flushedForGet[g]
\* a get takes the skip-flush path (safeGenerationForGets != -1)
GetSkipsFlush ==
    \A g \in Getters : ~(pc[g] = "GetEnforceSafeAccess" /\ ~flushedForGet[g] /\ archiveUnsafe
                         /\ lastUnsafeGenerationForGets = minSafeGeneration)
\* a get refreshes through refreshIfNeeded
GetRefreshesIfNeeded == \A g \in Getters : pc[g] # "GetRefreshIfNeeded"
\* a get is answered out of the archive
GetHitsArchive ==
    \A g \in Getters :
        ~(pc[g] = "GetLookup" /\ getKind[g] = "rtg" /\ GetForWriteUnderLock(getDoc[g]) = 0
          /\ ArchiveGet(getDoc[g]) # 0)
\* the archive holds a stale index entry under a tombstone
StaleArchiveEntryUnderTombstone == \A d \in Docs : ~(tombstones[d] # 0 /\ ArchiveGet(d) # 0)
\* a tombstone can be pruned by the thread holding its uid lock
PruneByUidLockHolder == \A p \in ProcSet : pc[p] # "RefreshPruneOwnTombstone"
\* a tombstone of the latest operation on a document is pruned
TombstonePruned ==
    \A d \in Docs : ~(indexWriter[d] \in deleteOperations /\ lastReturned[d] = indexWriter[d] /\ tombstones[d] = 0)
\* two refreshes land in the same archive bucket
ArchiveBucketMerged == mergeTarget = MergeNone
\* the archive is unsafe and needs two more commits
ArchiveNeedsTwoCommits == ~(archiveUnsafe /\ minSafeGeneration = lastCommittedGeneration + 2)
\* a writer refreshes because the map is unsafe
WriterRefreshes == \A w \in Writers : pc[w] # "WriteRefreshUnsafeMap"
\* an explicit-id write goes unrecorded (stateful, safe access lost)
IndexUnrecorded ==
    \A w \in Writers : ~(pc[w] = "WriteVersionMapRead" /\ writeKind[w] = "index" /\ ~Stateless /\ ~IsSafeAccessMode)
\* a version map write lands on a lookup a refresh has moved
WriteThroughMovedLookup ==
    \A w \in Writers : ~(pc[w] = "WriteVersionMapApply" /\ writeTarget[w] # TargetCurrent)
\* an enforceSafeAccess is still owed when a refresh replaces the maps
EnforceOwedAtRefresh ==
    \A p \in Writers \cup Getters : ~(enforceOwed[p] /\ refreshLock # Nobody)
\* a search shard starts after a commit's recipients were read
ShardStartsUnnotified ==
    \A s \in SearchShards, g \in Generations :
        ~(searchShardStarted[s] /\ g \in pendingNotifications /\ s \notin notificationRecipients[g]
          /\ g <= announcedGeneration)
\* a commit is created above the relocation upload bound
CommitAboveBound == \A g \in DOMAIN commits : g <= maxGenerationToUpload
=============================================================================
