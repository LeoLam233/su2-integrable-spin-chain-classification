# Kernel verification record

The recorded verification used Lean 4.34.1 at commit `5045d0056413266e57c625dcd7c365b10e377c52` with the [pinned dependencies](../lake-manifest.json). The [source checksums](../verification/LEAN_SOURCE_SHA256SUMS) identify the 37 proof and project files. The [extended manifest](publication-source-integrity.log) includes the scripts used for this run.

- A clean project build, nine ordinary kernel checks, and aggregate `leanchecker --fresh` all passed.
- The [36 checked statements](expanded_axioms.stdout.log) use only `propext`, `Classical.choice`, and `Quot.sound`. See [axiom audit](expanded_axioms_assertion.log).
- The aggregate proof dependency graph contains 4,998 project declarations, 378,934 proof-body edges, 91,569 type edges, and 8 structure edges. See [dependency summary](kernel_dependency_summary.tsv) and [complete kernel tables](kernel-dependencies.tar.gz).

The [successful phase log](successful-phases.log) records the exit statuses of the recorded run. [SHA256SUMS](SHA256SUMS) checks the published evidence, and the complete kernel tables include the original data hashes. The [replay instructions](../verification/README.md) describe how to generate fresh logs.
