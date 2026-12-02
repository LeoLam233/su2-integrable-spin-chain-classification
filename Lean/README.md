# Lean formalization

This is the complete formalization of the all-spin classification and its local-conservation corollaries. The root module is [AllSpin.lean](AllSpin.lean).

## Paper-to-Lean map

| Manuscript | Lean declarations |
| --- | --- |
| Theorem 1. Operator-level classification under the full three-site Reshetikhin condition | [`AllSpin.theorem1_physical_operator`](AllSpin/OperatorClassification.lean#L238), [`AllSpin.PhysicalRC`](AllSpin/SU2Rep.lean#L463) |
| Local-conservation corollary. Arbitrary site-dependent charges and the positive hierarchy on a periodic ring | [`AllSpin.corollary2_physical_ring_operator`](AllSpin/OperatorClassification.lean#L466) |
| Local-conservation corollary. Formal finite-range interactions on the infinite chain | [`AllSpin.corollary2_physical_infinite_operator`](AllSpin/OperatorClassification.lean#L580) |
| Appendix B. Canonical hierarchy and its finite-ring bounds | [`AllSpin.hokkyo_theorem1_physical`](AllSpin/InfiniteChainBoost.lean#L4542), [`AllSpin.hokkyo_corollary2_physical`](AllSpin/InfiniteChainBoost.lean#L4582) |
| Rational fusion lemma. Normalized Yang–Baxter equation over complex parameters with s, z, and s + z away from the spectral poles | [`AllSpin.R_xxx_complex_ybe`](AllSpin/RationalXXXOffPoles.lean#L361) |

The operator-level entry points express SU(2) symmetry by commutation with the total spin generators. Section 2 of the paper gives the equivalence with invariance under the group action. The map pairs mathematical statements with their formal interfaces. The paper uses a direct orbit calculation for family II and a rational highest-weight calculation for the spin-three sufficiency check.

## Replay

Use Linux with elan, Bash, Git, Python 3, GNU coreutils, and util-linux `flock`. Start in this directory, the root of the Lean project:

```sh
elan toolchain install leanprover/lean4:v4.34.1
bash verification/verify.sh ./verification_output
```

The verifier uses the pinned [Lean toolchain](lean-toolchain) and [dependency commits](lake-manifest.json). A clean replay uses the official mathlib dependency cache and builds the project without any existing project build products. See the [verification instructions](verification/README.md) for the stages and options, and the [verification record](evidence/README.md) for the accepted run and source hashes.

Copyright © 2026 Dehao Lin. See [Apache-2.0](LICENSE) and the [third-party notices](THIRD_PARTY_NOTICES.md).
