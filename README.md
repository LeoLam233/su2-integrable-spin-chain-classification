# All-spin classification of isotropic nearest-neighbour integrable chains

**Dehao Lin** · School of Physics, Sun Yat-sen University, Guangzhou 510275, China

Correspondence [lindh9@mail2.sysu.edu.cn](mailto:lindh9@mail2.sysu.edu.cn)

[Paper (PDF)](classification.pdf) · [LaTeX source](classification.tex) · [Release v1.0.0](https://github.com/LeoLam233/su2-integrable-spin-chain-classification/releases/tag/v1.0.0) · [Lean project and replay](Lean/README.md)

The paper classifies non-scalar Hermitian SU(2)-invariant nearest-neighbour Hamiltonian densities on every positive irreducible spin representation. Up to real affine equivalence, the Reshetikhin condition holds exactly for the permutation, orthogonal/symplectic, rational XXX, and singlet-projector families, and for the exceptional G₂ family at spin three.

For the classified families, the canonical boost hierarchy gives mutually commuting local charges on the line and at each fixed range on sufficiently large rings. For the remaining densities, site-dependent conserved charges of exact range k ≥ 3 are excluded on the line and in the window 2(k + 1) ≤ N on an N-site ring. The infinite-chain statements use formal finite-range interactions modulo scalars. The paper gives separate ring-size bounds for exact range, conservation, and mutual commutation.

## Formalization and reproduction

The Lean project proves the operator-level classification, both exact-range conservation corollaries, and the normalized rational Yang–Baxter equation over complex parameters away from the poles of all three arguments. See the [paper-to-Lean map](Lean/README.md#paper-to-lean-map) and the [recorded kernel verification](Lean/evidence/README.md).

For an independent replay on Linux with elan, Bash, Git, Python 3, GNU coreutils, and util-linux, start from a fresh checkout of the release:

```sh
sha256sum -c SHA256SUMS
cd Lean
elan toolchain install leanprover/lean4:v4.34.1
bash verification/verify.sh ./verification_output
```

The verification script checks the frozen sources and dependency revisions before building the project and invoking the Lean kernel checks. The [toolchain](Lean/lean-toolchain) and [Lake manifest](Lean/lake-manifest.json) pin the replay environment.

To compile the paper, use a TeX Live installation with pdfLaTeX and run this command twice, or until cross-references stabilize:

```sh
pdflatex -halt-on-error classification.tex
```

## Citation, licensing, and history

Cite the paper using [CITATION.cff](CITATION.cff). The paper and its TeX source are licensed under [CC BY 4.0](LICENSE-PAPER). The Lean project is licensed under [Apache-2.0](LICENSE). See [copyright and scope](COPYRIGHT.md) and [dependency and font notices](Lean/THIRD_PARTY_NOTICES.md).

The [previous public manuscript and verification materials](https://github.com/LeoLam233/su2-integrable-spin-chain-classification/tree/ab2dbd14ddeec9bb90e22b93826df5fea883626e) are available in the original commit.
