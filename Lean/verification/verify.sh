#!/usr/bin/env bash
# Run after unpacking; mathematical source paths are relative to the project root.
set -Eeuo pipefail
src="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$src"
out="$(realpath -m "${1:-./verification_output}")"
mkdir -p "$out"
exec 7>"$out/.verify.lock"
flock -n 7 || { echo "Verification already running in $out" >&2; exit 9; }
if [[ -d .lake/build && "${ALLOW_EXISTING_PROJECT_BUILD:-0}" != 1 ]]; then
  echo "Expected an unbuilt project (.lake/build absent). Keep .lake/packages if already pinned." >&2
  exit 12
fi
export MATHLIB_CACHE_DIR="$src/.cache/mathlib"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
mkdir -p "$MATHLIB_CACHE_DIR"
sha256sum -c verification/LEAN_SOURCE_SHA256SUMS > "$out/00_source_integrity.log"
lean --version | tee "$out/01_toolchain.log"
lake --version | tee -a "$out/01_toolchain.log"
grep -q 'version 4.34.1, .*commit 5045d0056413266e57c625dcd7c365b10e377c52' "$out/01_toolchain.log"
stage() {
  local label="$1"; shift
  echo "START $(date -u +'%FT%TZ') $label" | tee -a "$out/status.log"
  set +e
  ( time "$@" ) > "$out/$label.stdout.log" 2> "$out/$label.stderr.log"
  local code=$?
  set -e
  echo "END   $(date -u +'%FT%TZ') $label exit=$code" | tee -a "$out/status.log"
  return "$code"
}
if [[ "${SKIP_DEPENDENCY_CACHE_DOWNLOAD:-0}" != 1 ]]; then
  stage mathlib_cache lake exe cache get
fi
python3 - "$src" <<'PY' | tee "$out/02_dependency_pins.log"
from pathlib import Path
import json
import subprocess
import sys
p = Path(sys.argv[1])
for d in json.loads((p/"lake-manifest.json").read_text())["packages"]:
    local = p/".lake/packages"/d["name"]
    got = subprocess.check_output(["git", "-C", str(local), "rev-parse", "HEAD"], text=True).strip()
    assert d["rev"] == got, (d["name"], d["rev"], got)
    print(f"{d['name']}\t{got}")
PY
stage clean_project_build lake build AllSpin
export ALLSPIN_AUDIT_FILE="checks/DotReviewAudit.lean"
export ALLSPIN_DIRECT_OUTPUT="$out/direct_anchors.tsv"
export ALLSPIN_DAG_OUTPUT="$out/kernel_dependency_dag.tsv"
stage expanded_axioms lake env lean "$ALLSPIN_AUDIT_FILE"
python3 verification/verify_expanded_axioms.py \
  checks/ExpectedAxiomAnchors.txt "$out/expanded_axioms.stdout.log" | tee "$out/03_expanded_axiom_assertion.log"
python3 verification/scan_proof_source.py | tee "$out/04_forbidden_scan.log"
for mod in AllSpin.OperatorClassification AllSpin.LocalChargeDescent \
  AllSpin.InfiniteChainBoost AllSpin.EndpointInjectivity AllSpin.PhysicalChain \
  AllSpin.FamilyVPhysical AllSpin.PhysicalTheorem1 AllSpin.Theorem1 \
  AllSpin.RationalXXXOffPoles; do
  stage "ordinary_kernel_${mod//./_}" lake env leanchecker --verbose "$mod"
done
stage direct_dependencies lake env lean verification/KernelDirectAnchors.lean
stage kernel_fresh lake env leanchecker --verbose --fresh AllSpin
stage kernel_dependencies lake env lean verification/KernelDependencyReadback.lean
python3 verification/summarize_dependency_dag.py "$ALLSPIN_DAG_OUTPUT" > "$out/kernel_dependency_summary.tsv"
echo "LEAN VERIFICATION COMPLETE $(date -u +'%FT%TZ')" | tee -a "$out/status.log"
