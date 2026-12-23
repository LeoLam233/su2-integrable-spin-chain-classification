# Lean formalization

[AllSpin.lean](AllSpin.lean) imports the classification theorem and both parts of the local-conservation corollary.

[Section-by-section guide](PAPER.md) · [Declaration index](declarations.tsv) · [Verification record](evidence/README.md) · [Replay instructions](verification/README.md)

## Paper-to-Lean map

| Manuscript | Lean declarations |
| --- | --- |
| Theorem 1. Operator-level classification under the full three-site Reshetikhin condition | [`AllSpin.theorem1_physical_operator`](AllSpin/OperatorClassification.lean#L238), [`AllSpin.PhysicalRC`](AllSpin/SU2Rep.lean#L463) |
| Corollary 2. Arbitrary site-dependent charges and the boost hierarchy on a periodic ring | [`AllSpin.corollary2_physical_ring_operator`](AllSpin/OperatorClassification.lean#L466) |
| Corollary 2. Formal finite-range interactions on the infinite chain | [`AllSpin.corollary2_physical_infinite_operator`](AllSpin/OperatorClassification.lean#L580) |
| Appendix B. Canonical hierarchy and its finite-ring bounds | [`AllSpin.hokkyo_theorem1_physical`](AllSpin/InfiniteChainBoost.lean#L4542), [`AllSpin.hokkyo_corollary2_physical`](AllSpin/InfiniteChainBoost.lean#L4582) |
| Lemma 5. Normalized Yang–Baxter equation over complex parameters with s, z, and s + z away from the spectral poles | [`AllSpin.R_xxx_complex_ybe`](AllSpin/RationalXXXOffPoles.lean#L361) |

The operator-level entry points express SU(2) symmetry by commutation with the total spin generators. Section 2 of the paper gives the equivalence with invariance under the group action.

Copyright © 2026 Dehao Lin. See [Apache-2.0](LICENSE) and the [third-party notices](THIRD_PARTY_NOTICES.md).
