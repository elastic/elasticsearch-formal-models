# Isabelle/HOL model of cluster coordination

The `Elasticsearch_Cluster_Coordination` session (see `ROOT`) models Elasticsearch cluster coordination as at `e5b00efe0558` and proves safety properties of it, including linearizability of a client-facing register service built on top.

The theories are organised in layers, each refining the one before:

- `Basics/`: quorums, positions (term and version) and publications.
- `Abstract/`: the abstract protocol model (`State`), its invariants, and the proof that committed publications are never lost
  (`Commit_Safety`, `Current_History`).
- `Java/`: a model of the Java classes (`Model`, with its state in `Base`), a link to the abstract model (`Link`), simulation
  proofs for each kind of call (`Simulation/`), and the resulting safety theorem (`Refinement`, `Safety`).
- `Client/`: a register service that clients update atomically, run on top of the Java model (`Service`), and the proof that
  it is correct and linearizable (`Correctness`, `Linearizability`).

To check the proofs, run `isabelle build -D isabelle/cluster-coordination` from the repository root.
