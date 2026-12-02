# Replay the Lean verification

Use Linux with elan, Bash, Git, Python 3, GNU coreutils, and util-linux `flock`. Run the following commands from the Lean project root in a fresh checkout or an extracted release archive:

```sh
elan toolchain install leanprover/lean4:v4.34.1
bash verification/verify.sh ./verification_output
```

The verifier checks the source manifest, populates the official mathlib cache, checks every dependency checkout against the Lake manifest, and builds the project from a root without `.lake/build`. It audits 36 named declarations, scans the project proof source, runs nine ordinary kernel checks and an aggregate `leanchecker --fresh` check, and writes the declaration value and type dependency tables.

- `SKIP_DEPENDENCY_CACHE_DOWNLOAD=1` uses prepopulated dependency sources and build artifacts at the exact locked revisions.
- `ALLOW_EXISTING_PROJECT_BUILD=1` permits an incremental replay.
- `LEAN_NUM_THREADS` sets the thread count. The default is 3.

The exact toolchain is Lean 4.34.1 at commit `5045d0056413266e57c625dcd7c365b10e377c52`. Mathlib is pinned to `d13f23b723b8a846827a245b89c10fc7d3f11612`. The [Lake manifest](../lake-manifest.json) records the other dependency commits.
