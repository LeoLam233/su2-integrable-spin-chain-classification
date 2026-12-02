# Kernel verification record

The released project matches the verified R001 project. All 37 paths in the [R001 source manifest](../verification/LEAN_SOURCE_SHA256SUMS) match their SHA-256 values. The [publication source manifest](publication-source-integrity.log) records the byte-for-byte comparison with the complete delivered source and replay files. The publication inherits the following recorded run on Lean 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`, with the pinned packages.

- A clean project build, nine ordinary kernel checks, and aggregate `leanchecker --fresh` all passed.
- All 36 audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`. See [axiom audit](expanded_axioms_assertion.log).
- The aggregate proof dependency graph contains 4,998 project declarations, 378,934 proof-body edges, 91,569 type edges, and 8 structure edges. See [dependency summary](kernel_dependency_summary.tsv) and [complete kernel tables](kernel-dependencies.tar.gz).

The [successful phase log](successful-phases.log) records the exit statuses of the accepted run. [SHA256SUMS](SHA256SUMS) checks the published evidence, and the complete kernel tables include the original data hashes. The [replay instructions](../verification/README.md) describe how to generate fresh logs.
