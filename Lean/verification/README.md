# Replay the Lean verification

Use Linux with elan, Bash, Git, Python 3.10 or later, GNU coreutils and util-linux `flock`. In a fresh checkout, start at the repository root.

```sh
sha256sum -c SHA256SUMS
cd Lean
python3 verification/check_paper.py
elan toolchain install leanprover/lean4:v4.34.1
bash verification/verify.sh ./verification_output
python3 verification/check_paper.py --replay ./verification_output
```

The first Python command checks the [paper map](../PAPER.md) against the TeX source, the Lean declarations and the archived kernel graph. The [declaration index](../declarations.tsv) lists the checked roots from which each result is reachable through proof, type or structure references.

The verifier checks the source manifest, populates the official mathlib cache, checks every dependency checkout against the Lake manifest, and builds the project from a root without `.lake/build`. It audits 36 named declarations, scans the project proof source, runs nine ordinary kernel checks and an aggregate `leanchecker --fresh` check, and writes the declaration value and type dependency tables.

The last command compares the new graph with the index and writes the types and axiom reports of the 230 public declarations in the map to `verification_output/paper-statements.log`. It checks the axiom sets against `propext`, `Classical.choice` and `Quot.sound`. The three private calculation lemmas are identified by their kernel names in the dependency graph.

## Replay options

- `SKIP_DEPENDENCY_CACHE_DOWNLOAD=1` uses prepopulated dependency sources and build artifacts at the exact locked revisions.
- `ALLOW_EXISTING_PROJECT_BUILD=1` permits an incremental replay.
- `LEAN_NUM_THREADS` sets the thread count. The default is 3.

The exact toolchain is Lean 4.34.1 at commit `5045d0056413266e57c625dcd7c365b10e377c52`. Mathlib is pinned to `d13f23b723b8a846827a245b89c10fc7d3f11612`. The [Lake manifest](../lake-manifest.json) records the other dependency commits.
