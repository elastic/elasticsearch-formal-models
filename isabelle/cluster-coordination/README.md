# Isabelle/HOL model of cluster coordination

The `Elasticsearch_Cluster_Coordination` session (see `ROOT`) models Elasticsearch cluster coordination and proves safety properties of it, including linearizability of a client-facing register service built on top.

The theories are organised in layers, each refining the one before:

- `Basics/`: quorums, positions (term and version) and publications.
- `Abstract/`: the abstract protocol model (`State`), its invariants, and the proof that committed publications are never lost
  (`Commit_Safety`, `Current_History`).
- `Java/`: a model of the Java classes (`Model`, with its state in `Base`), a link to the abstract model (`Link`), simulation
  proofs for each kind of call (`Simulation/`), and the resulting safety theorem (`Refinement`, `Safety`).
- `Client/`: a register service that clients update atomically, run on top of the Java model (`Service`), and the proof that
  it is correct and linearizable (`Correctness`, `Linearizability`).

To check the proofs, run `isabelle build -D isabelle/cluster-coordination` from the repository root.

## What is modelled

The model follows Elasticsearch `main` at `3087140d6f7a` (the merge of [elastic/elasticsearch#171327](https://github.com/elastic/elasticsearch/pull/171327)). The
protocol and persistence follow `e5b00efe0558`, apart from the persistence of nodes that are not master-eligible, which follows
[#170335](https://github.com/elastic/elasticsearch/pull/170335) (data-only persisted state) together with #171327. Between the
two revisions the only other change to `cluster/coordination` is [#169491](https://github.com/elastic/elasticsearch/pull/169491)
(stateless consistent reads), which is not modelled. #171327 persists the term of the committed state together with the
state, so the data-only writer never persists a new term with an old accepted state.

### Recovery sets

A started node has a nonempty set D of **possible recovery states**, each a complete `node_disk_state` (term, accepted
position, accepted value, and both the last-accepted and last-committed voting configurations). Each candidate is a
snapshot of a single write: the fields of one candidate are never mixed with those of another, so a recovered node never
combines, say, the term of one write with the accepted state of a different one. D abstracts uncertainty about recovery, including outstanding
asynchronous writes. It is not a list of copies or a queue, and there are no worker, ordering or completion steps.

- A master-eligible node writes through synchronously, so D is the singleton of what it persisted.
- The first successful commit of a data-only node since it started replaces D with the committed snapshot (`data_commit_disk`:
  the term and position of the committed state, its accepted value, stale configurations). Later commits **insert** the
  snapshot into D, keeping every older candidate. Insertion is a safety overapproximation: it admits recoveries that a real
  worker, having completed a newer write, would exclude. Term advances and acceptances leave D unchanged.
- The first successful commit of a coordinating-only node replaces D with `replaced_disk` of the pair that it read at startup.
- A restart `Java_Restart node role chosen_disk` chooses any member of D (an invalid choice stutters, and every valid choice is
  possible). A master-eligible restart reads the full state and collapses D to the chosen state (this matters when |D| > 1, e.g. for a node
  that was not master-eligible before the restart and so may have several possible recoveries). A data-only restart reads
  only the term and position (a skeleton with the placeholder value and stale configurations). Both ineligible roles keep D.
- The **abstract node** is the node's state in the abstract protocol model (`Abstract/State`), the idealised state against which
  the Java model is checked (see `Java/Link`). Each Java node is linked to one abstract node, which holds its term, last accepted
  state and configurations as the protocol sees them. The abstract node of a master-ineligible node is **frozen**, including across role changes. Only a restart into a
  master-eligible role catches the abstract node up with the chosen state (`catch_up_correct`).

Only **successful writes** are modelled, for every role. A restart carries no caller obligations.

### Not modelled

Failed or ambiguous master writes and continued execution after `IOError`; failed data-only first writes; leases; stateless
consistent reads ([#169491](https://github.com/elastic/elasticsearch/pull/169491)); cluster UUIDs; shard writes; legacy
metadata; corruption; multi-path selection of disks. No theorem is claimed about these.

### Status of the link to Java

The link between the Java source and `Java/Model` is a **hand transcription**. The safety claims are `one_leader_per_term`,
`one_publisher_per_term`, `publications_agree`, `committed_history_never_diverges`, `leader_completeness`,
`register_linearizable`, `register_published_values` and `register_node_values`.
