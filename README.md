# All-spin classification of isotropic nearest-neighbour integrable chains

**Dehao Lin** · [ORCID](https://orcid.org/0009-0001-4551-8490) · School of Physics, Sun Yat-sen University, Guangzhou 510275, China

Correspondence [lindh9@mail2.sysu.edu.cn](mailto:lindh9@mail2.sysu.edu.cn)

[Paper (PDF)](classification.pdf) · [LaTeX source](classification.tex) · [Release v1.0.0](https://github.com/LeoLam233/su2-integrable-spin-chain-classification/releases/tag/v1.0.0) · [Lean project and replay](Lean/README.md)

The paper classifies non-scalar Hermitian SU(2)-invariant nearest-neighbour Hamiltonian densities on every positive irreducible spin representation. Up to real affine equivalence, the Reshetikhin condition holds exactly for the permutation, orthogonal/symplectic, rational XXX, and singlet-projector families, and for the exceptional G₂ family at spin three.

For the classified families, the canonical boost hierarchy gives mutually commuting local charges on the line and at each fixed range on sufficiently large rings. For the remaining densities, site-dependent conserved charges of exact range k ≥ 3 are excluded on the line and in the window 2(k + 1) ≤ N on an N-site ring. The infinite-chain statements use formal finite-range interactions modulo scalars. The paper gives separate ring-size bounds for exact range, conservation, and mutual commutation.

## Lean formalization and verification

The Lean 4 project proves the operator classification in Theorem 1 and the infinite-chain and periodic-ring statements of Corollary 2. It also proves the normalized rational Yang–Baxter equation for complex parameters whenever s, z and s + z avoid the spectral poles.

[Paper and Lean proofs](Lean/PAPER.md) · [Main statements](Lean/README.md#paper-to-lean-map) · [Kernel verification](Lean/evidence/README.md) · [Reproduction guide](Lean/verification/README.md)

## Contributions

Dehao Lin designed and directed the research. Generative AI, primarily OpenAI’s ChatGPT, discovered the results and developed the proofs. Generative AI also assisted with the manuscript and the Lean formalization.

## Licenses

The paper and its source are licensed under [CC BY 4.0](LICENSE-PAPER). The Lean project is licensed under [Apache 2.0](LICENSE). See [copyright and scope](COPYRIGHT.md), [dependency and font notices](Lean/THIRD_PARTY_NOTICES.md), and [citation metadata](CITATION.cff).
