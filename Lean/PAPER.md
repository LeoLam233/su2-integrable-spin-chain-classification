# The paper and its Lean proofs

[Paper](../classification.pdf) · [Source](../classification.tex) · [Lean project](README.md) · [Kernel verification](evidence/README.md)

The paper has one theorem, one corollary and four lemmas. The links below follow the argument through both appendices. The theorem and the two parts of the corollary have operator-level statements. Some lemmas are proved in stages, with the physical representation supplying the hypotheses of the intermediate block arguments. The [declaration index](declarations.tsv) lists each linked declaration, the TeX passages that use it and its relation to the [36 recorded checks](evidence/expanded_axioms.stdout.log). A root has a direct type and axiom report. A dependency occurs in the recorded graph of a root. A separate declaration is available in the imported project outside those closures. The replay also checks the public declarations linked here individually.

## 1. Classification and local conservation

**[Scope](../classification.tex#L35-L63)**  For positive spin the classification concerns non-scalar Hermitian invariant two-site densities. The abstract and proof outline summarize the results below. The historical discussion and literature attributions are background.

[`theorem1_physical_operator`](AllSpin/OperatorClassification.lean#L238) · [`corollary2_physical_infinite_operator`](AllSpin/OperatorClassification.lean#L580) · [`corollary2_physical_ring_operator`](AllSpin/OperatorClassification.lean#L466)

**[Three-site condition](../classification.tex#L64-L77)**  The auxiliary two-site matrix E is initially arbitrary. The invariant Hermitian representative follows by projecting with the adjoint Casimir in Lean. The paper uses group averaging. A real affine change with nonzero slope scales the cubic expression by the cube of the slope.

[`IsSU2Invariant2`](AllSpin/SU2Rep.lean#L446) · [`PhysicalRC`](AllSpin/SU2Rep.lean#L463) · [`reshetikhinD_affine`](AllSpin/Basic.lean#L89) · [`physicalRC_su2_hermitian_E`](AllSpin/SU2Bridge.lean#L381) · [`PhysicalRC.affine`](AllSpin/SU2Bridge.lean#L530)

**[Theorem 1](../classification.tex#L78-L88)**  With n = 2S ≥ 1 the equivalence holds for the full operator on three sites. Real affine equivalence permits an arbitrary real shift and a nonzero real scale. The exceptional summand carries the equality n = 6. The list permits coincidences.

[`theorem1_physical_operator`](AllSpin/OperatorClassification.lean#L238) · [`RealAffineEquivOp`](AllSpin/OperatorClassification.lean#L181) · [`InFiveFamiliesOp`](AllSpin/OperatorClassification.lean#L185) · [`inFiveFamiliesOp_iff`](AllSpin/OperatorClassification.lean#L214) · [`theorem1_physical`](AllSpin/FamilyVPhysical.lean#L2289)

**[Five spectra](../classification.tex#L78-L88)**  In increasing pair spin the first two use the sign (−1)^(n−j). The next two use the harmonic number and the singlet indicator. At n = 6 the last spectrum is (11, 7, −17, −11, −17, 7, −17).

[`familyI`](AllSpin/Basic.lean#L106) · [`familyII`](AllSpin/Basic.lean#L111) · [`familyIII`](AllSpin/Basic.lean#L116) · [`familyIV`](AllSpin/Basic.lean#L120) · [`familyV`](AllSpin/Basic.lean#L125) · [`swapOp_eq_sum_pairProj`](AllSpin/TwoSiteCG.lean#L817) · [`pairProj_zero_eq_singletProj`](AllSpin/TwoSiteCG.lean#L827)

**[Corollary 2 on the line](../classification.tex#L89-L111)**  The existence of a single conserved charge of exact range k ≥ 3 implies membership in the list, with no translation hypothesis on the charge. The converse constructs a translation-invariant commuting family of exact ranges m + 2 for every m ≥ 0. Interactions are taken modulo scalars.

[`InfOp`](AllSpin/InfiniteChainBoost.lean#L2072) · [`InfOp.HasExactRange`](AllSpin/OperatorClassification.lean#L564) · [`infHamOfOp`](AllSpin/OperatorClassification.lean#L569) · [`corollary2_physical_infinite`](AllSpin/LocalChargeDescent.lean#L3368) · [`corollary2_physical_infinite_operator`](AllSpin/OperatorClassification.lean#L580)

**[Corollary 2 on a ring](../classification.tex#L89-L111)**  Site-dependent charges are allowed. Necessity holds for k ≥ 3 and 2(k + 1) ≤ N. For the converse the three size thresholds appear separately in the operator theorem and at the end of Appendix B.

[`HasRingRange`](AllSpin/OperatorClassification.lean#L252) · [`HasExactRingRange`](AllSpin/OperatorClassification.lean#L257) · [`corollary2_physical_ring`](AllSpin/LocalChargeDescent.lean#L2740) · [`corollary2_physical_ring_operator`](AllSpin/OperatorClassification.lean#L466)

**[Proof outline](../classification.tex#L113-L139)**  The block argument proves necessity. The physical construction supplies the recoupling, orbit and residue identities used there. Sufficiency on the full tensor cube is proved for all five families. The cited integrability of the known models in the introduction is historical context.

[`SpinRecouplingData`](AllSpin/Theorem1.lean#L128) · [`physicalSpinRecouplingData`](AllSpin/PhysicalTheorem1.lean#L1481) · [`theorem1_physical_necessity`](AllSpin/PhysicalTheorem1.lean#L1535) · [`theorem1_physical_sufficiency_I_to_IV`](AllSpin/PhysicalTheorem1.lean#L1560) · [`physicalRC_familyV`](AllSpin/FamilyVPhysical.lean#L2073)


## 2. Reduction to the multiplicity spaces

**[Invariance and spectrum](../classification.tex#L140-L149)**  The formal hypothesis is commutation with the x, y and z total spin generators. The group-to-generator equivalence by differentiation and Euler angles is explained in the paper. The matrix proof constructs a unique real spectrum for invariant Hermitian operators and detects scalars.

[`IsSU2Invariant2`](AllSpin/SU2Rep.lean#L446) · [`pairProj`](AllSpin/SU2Rep.lean#L455) · [`cgVec_linearIndependent`](AllSpin/TwoSiteCG.lean#L687) · [`pairProj_sum`](AllSpin/TwoSiteCG.lean#L808) · [`su2_invariant2_hermitian_spectral_decomp`](AllSpin/OperatorClassification.lean#L111) · [`not_scalar_iff_nonconstantSpec`](AllSpin/OperatorClassification.lean#L145)

**[Block equation](../classification.tex#L150-L169)**  Deficit i corresponds to spin n − i. In the upper sectors 0 ≤ k ≤ n the coupled basis gives the real involution F. The physical three-site identity restricts to the displayed cubic block equation.

[`toDeficit`](AllSpin/Basic.lean#L136) · [`physicalRC_real_spectral_E`](AllSpin/PhysicalTheorem1.lean#L1390) · [`e3L_expansion`](AllSpin/ThreeSiteRecoupling.lean#L339) · [`F_phys`](AllSpin/ThreeSiteRecoupling.lean#L431) · [`F_phys_symm`](AllSpin/ThreeSiteRecoupling.lean#L450) · [`F_phys_sq`](AllSpin/ThreeSiteRecoupling.lean#L470) · [`physicalRC_to_blockRC`](AllSpin/ThreeSiteIdent.lean#L1552) · [`reshetikhinD_expand`](AllSpin/Basic.lean#L35)

**[Last two columns](../classification.tex#L170-L195)**  The signed last diagonal, its bound and the two next diagonals give the overlap test. The nonzero last column and the two-row determinant give the independence needed below.

[`recouplingF_last_col_ne_zero`](AllSpin/Racah.lean#L295) · [`recouplingF_kk`](AllSpin/Racah.lean#L320) · [`abs_tVal_le`](AllSpin/Racah.lean#L355) · [`recouplingF_next_kk`](AllSpin/Racah.lean#L717) · [`recouplingF_next_k1k1`](AllSpin/Racah.lean#L414) · [`recouplingF_next_ratio`](AllSpin/Racah.lean#L630) · [`recouplingF_next_two_row_det_ne_zero`](AllSpin/Racah.lean#L678)

**[Auxiliary spectrum](../classification.tex#L196-L202)**  Once earlier auxiliary entries agree, the strict diagonal bound makes the two last-channel projectors distinct. Iteration gives uniqueness of the normalized prefix.

[`abs_tVal_lt_one`](AllSpin/Racah.lean#L406) · [`outer_conj_ne_self_of_abs_diag_lt_one`](AllSpin/BlockAlgebra.lean#L210) · [`aux_unique`](AllSpin/BlockAlgebra.lean#L225)


## 3. The first nonzero channel

**[Lemma 3, first block](../classification.tex#L203-L215)**  An isolated first channel fixes its auxiliary coefficient by the rank-one identity. The proof normalizes the auxiliary spectrum before using the adjacent-block obstruction.

[`reshetikhinD_rank_one`](AllSpin/BlockAlgebra.lean#L276) · [`rank_one_ek`](AllSpin/BlockAlgebra.lean#L310) · [`aux_unique`](AllSpin/BlockAlgebra.lean#L225)

**[Lemma 3, adjacent blocks](../classification.tex#L216-L237)**  The four vectors are independent. The mixed coefficients exclude every 2 ≤ k < n. The singlet branch propagates vanishing through the earlier channels. Spin one-half is handled separately.

[`outer_linear_indep`](AllSpin/BlockAlgebra.lean#L179) · [`next_block_four_vecs_indep`](AllSpin/BlockAlgebra.lean#L502) · [`two_projector_contradiction`](AllSpin/BlockAlgebra.lean#L363) · [`first_nonzero_channel_impossible`](AllSpin/BlockAlgebra.lean#L573) · [`singlet_branch_classification`](AllSpin/Theorem1.lean#L300) · [`nonconstant_n1_familyI`](AllSpin/Theorem1.lean#L43)

**[Lemma 4, reflection identity](../classification.tex#L238-L263)**  For a real unit vector with all coordinates nonzero, the formula holds for every pair of indices in arbitrary finite dimension. The variance and centered cubes use the weights wᵢ².

[`reflection_identity`](AllSpin/BlockAlgebra.lean#L676)

**[Initial bifurcation](../classification.tex#L264-L275)**  The trace and the three-dimensional reflection determine the two possibilities for the normalized third entry, 0 and (2n − 1)/(n − 1) for n ≥ 2.

[`symmInvolution_three_trace_eq_one`](AllSpin/BlockAlgebra.lean#L959) · [`symmInvolution_three_reflection`](AllSpin/BlockAlgebra.lean#L815) · [`initial_bifurcation`](AllSpin/BlockAlgebra.lean#L979) · [`aPerm`](AllSpin/Basic.lean#L197) · [`aXXX`](AllSpin/Basic.lean#L200)


## 4. Rational branch

**[Lemma 5, normalized solution](../classification.tex#L276-L290)**  The complex spectral sum satisfies the braided equation wherever s, z and s + z avoid the integers 1 through n. The polynomial identity after clearing denominators holds for all complex arguments.

[`XXXOffPoles`](AllSpin/RationalXXXOffPoles.lean#L21) · [`rhoXXXComplex`](AllSpin/RationalXXXOffPoles.lean#L25) · [`R_xxx_complex`](AllSpin/RationalXXXOffPoles.lean#L29) · [`xxxCleared_ybe`](AllSpin/RationalXXXOffPoles.lean#L307) · [`R_xxx_complex_ybe`](AllSpin/RationalXXXOffPoles.lean#L361)

**[Lemma 5, normalization and inversion](../classification.tex#L281-L290)**  The value at zero is the identity. The channel derivative at zero is twice the harmonic difference. Inversion is evaluated where both z and −z avoid poles. These give the rational identities on their common domain.

[`R_xxx_complex_zero`](AllSpin/RationalXXXOffPoles.lean#L101) · [`hasDerivAt_rhoXXXComplex_zero`](AllSpin/RationalXXXOffPoles.lean#L106) · [`R_xxx_complex_mul_neg`](AllSpin/RationalXXXOffPoles.lean#L168)

**[Fusion rows and rectangles](../classification.tex#L291-L325)**  The elementary permutation identity extends successively to one string, two strings and three strings using disjoint supports.

[`Rpair_ybe`](AllSpin/RationalXXXFusion.lean#L180) · [`R_list1_ybe`](AllSpin/RationalXXXFusion.lean#L284) · [`R_list2_list1_ybe`](AllSpin/RationalXXXFusion.lean#L320) · [`R_list2_ybe`](AllSpin/RationalXXXFusion.lean#L359)

**[Symmetric powers](../classification.tex#L326-L340)**  The two strings preserve their symmetric subspaces. Restriction and exchange give a braided solution commuting with the total spin.

[`R_list1_preserves_sym`](AllSpin/RationalXXXFusion.lean#L509) · [`R_list2_preserves_sym_A`](AllSpin/RationalXXXFusion.lean#L568) · [`R_list2_preserves_sym_B`](AllSpin/RationalXXXFusion.lean#L580) · [`R_phys_ybe`](AllSpin/RationalXXXFusion.lean#L2124) · [`R_braid_ybe`](AllSpin/RationalXXXFusion.lean#L2336) · [`R_braid_su2_invariant`](AllSpin/RationalXXXSpectrum.lean#L1623)

**[Auxiliary qubit](../classification.tex#L341-L369)**  The row reduction yields the Lax intertwiner and the raising and lowering relations for adjacent spin sectors.

[`R_list1_on_sym`](AllSpin/RationalXXXSpectrum.lean#L30) · [`R_braid_L_intertwine`](AllSpin/RationalXXXSpectrum.lean#L840) · [`R_braid_krs_intertwine`](AllSpin/RationalXXXSufficiency.lean#L78)

**[Channel recursion](../classification.tex#L370-L379)**  A nonzero lowering matrix element fixes the successive eigenvalue ratio. The highest-weight eigenvalue fixes the scalar factor.

[`hwVec_Sm_diff_ne_zero`](AllSpin/RationalXXXSufficiency.lean#L242) · [`R_braid_eigenvalue_ratio`](AllSpin/RationalXXXSufficiency.lean#L427) · [`R_braid_top_eigenvalue`](AllSpin/RationalXXXSufficiency.lean#L547)

**[Continuation](../classification.tex#L380-L391)**  Division by the highest-weight scalar requires that it be nonzero. Clearing the channel denominators extends the equation through removable zeros of that scalar. The real restriction follows as well.

[`R_braid_eq_cXXX_mul_Rxxx_complex`](AllSpin/RationalXXXOffPoles.lean#L51) · [`R_xxx_complex_eq_normalized_fusion`](AllSpin/RationalXXXOffPoles.lean#L92) · [`xxxDenominator_eval_ne_zero_iff`](AllSpin/RationalXXXOffPoles.lean#L201) · [`xxxDenominator_eval_ne_zero`](AllSpin/RationalXXXOffPoles.lean#L208) · [`xxxOffPoles_of_im_ne_zero`](AllSpin/RationalXXXOffPoles.lean#L193) · [`xxxCleared_ybe`](AllSpin/RationalXXXOffPoles.lean#L307) · [`R_xxx_ybe_offPoles`](AllSpin/RationalXXXOffPoles.lean#L384)

**[Lemma 6, compression](../classification.tex#L392-L404)**  At the first changed coefficient, projection removes the change of auxiliary spectrum. A nonzero defect would impose the affine ratio condition with either sign.

[`xxx_compression_identity`](AllSpin/RationalXXX.lean#L133) · [`xxx_affine_ratio`](AllSpin/RationalXXX.lean#L290)

**[Residue at the lowest channel](../classification.tex#L405-L422)**  The physical block identity supplies the residue relation for 0 < ε < 1/2. Its limit gives a common nonzero proportionality constant. The proof term supplies the explicit factor used in the paper.

[`R_xxx_ybe_pos`](AllSpin/RationalXXXSufficiency.lean#L765) · [`ybe_to_block_ybe`](AllSpin/ThreeSiteIdent.lean#L1613) · [`hXXX_res_physical`](AllSpin/PhysicalTheorem1.lean#L105) · [`xxx_residue_ratio_from_ybe`](AllSpin/RationalXXX.lean#L529)

**[Lemma 6, conclusion](../classification.tex#L423-L430)**  The ratio of two differences excludes an affine relation. Induction fixes all entries of the normalized XXX branch. The physical recoupling data discharge the block hypotheses.

[`xxx_diff_quotient_contradiction`](AllSpin/RationalXXX.lean#L755) · [`xxx_rigidity_step`](AllSpin/RationalXXX.lean#L859) · [`xxx_branch_classification`](AllSpin/Theorem1.lean#L377) · [`physicalSpinRecouplingData`](AllSpin/PhysicalTheorem1.lean#L1481)


## 5. Permutation branch

**[Cyclic orbits](../classification.tex#L431-L446)**  Reversal and pair parity determine the cycle and the Gram matrix of the two orbits. The orbit construction works with a possibly dependent column family.

[`recouplingF_cycle`](AllSpin/ThreeSiteIdent.lean#L1425) · [`buildOrbitConfig`](AllSpin/OrbitBridge.lean#L50) · [`orbitGram`](AllSpin/PermutationBranch.lean#L31) · [`OrbitConfig`](AllSpin/PermutationBranch.lean#L195)

**[Cubic coefficients](../classification.tex#L447-L498)**  Gram multiplication and the signed permutation action give the residual blocks. The formal calculation evaluates the coefficient arrays directly.

[`orbitD_simplified`](AllSpin/PermutationBranch.lean#L124) · [`orbitD_entries`](AllSpin/PermutationBranch.lean#L146) · [`OrbitConfig.reshetikhinD_sub`](AllSpin/PermutationBranch.lean#L223) · [`orbitD_y_zero_support`](AllSpin/PermutationBranch.lean#L171)

**[First deviation](../classification.tex#L499-L505)**  The first nonzero defect and auxiliary change are fixed. A terminal defect yields family II. Agreement throughout yields family I.

[`orbit3_linearIndependent`](AllSpin/PermutationBranch.lean#L378) · [`first_deviation_formula`](AllSpin/PermutationBranch.lean#L409) · [`terminal_deviation_familyII`](AllSpin/PermutationBranch.lean#L484) · [`deficit_perm_familyI`](AllSpin/Theorem1.lean#L77)

**[Next block](../classification.tex#L506-L518)**  For k ≥ 4 the six independent vectors make a nonterminal defect impossible. The contradiction uses the strict bound on q/t.

[`q_div_t_lt_neg_one`](AllSpin/Racah.lean#L445) · [`next_block_six_indep_contradiction`](AllSpin/PermutationBranch.lean#L536) · [`perm_next_ge4_of_cycle`](AllSpin/OrbitCorollaries.lean#L469)

**[Degenerate third channel](../classification.tex#L519-L531)**  The zero orbit sum changes the independence test in block 4. The remaining equations force the fourth entry and fix the exceptional prefix.

[`orbit3_sum_zero`](AllSpin/PermutationBranch.lean#L599) · [`degenerate_k3_block4`](AllSpin/PermutationBranch.lean#L631) · [`perm_k3_block4_of_cycle`](AllSpin/OrbitCorollaries.lean#L763) · [`k3_prefix_values`](AllSpin/PermutationBranch.lean#L720)

**[Spin two](../classification.tex#L532-L533)**  The lower J = 1 sector at n = 4 has diagonal (1/5, 1/2, 3/10). Its reflection equation contradicts the prefix.

[`F_n4_J1_phys_diag`](AllSpin/PhysicalTheorem1.lean#L1030) · [`physicalRC_to_blockRC_n4_J1`](AllSpin/PhysicalTheorem1.lean#L1266) · [`n4_J1_reflection_contradiction`](AllSpin/BlockAlgebra.lean#L1065)

**[Sign representation](../classification.tex#L534-L554)**  For n ≥ 5 the odd channels 1, 3, 5 determine three positive weights with sum one.

[`block5_weights_from_racah`](AllSpin/PermutationBranch.lean#L772) · [`block5_weights_pos_and_sum`](AllSpin/PermutationBranch.lean#L784) · [`perm_block5_sign_of_cycle`](AllSpin/OrbitCorollaries.lean#L991)

**[Odd-space compression](../classification.tex#L555-L587)**  Compression separates the skew and symmetric equations. The skew equation leaves the two possible fifth entries. The auxiliary fifth entry is then determined.

[`block5_compressed_equations`](AllSpin/PermutationBranch.lean#L808) · [`block5_sign_rep_forces_n6`](AllSpin/PermutationBranch.lean#L1026)

**[Spin selection](../classification.tex#L588-L608)**  The two weighted means in the symmetric equation select n = 6, with fifth entry 1 and auxiliary entry −1/2.

[`block5_weighted_mean_X1`](AllSpin/PermutationBranch.lean#L932) · [`block5_weighted_mean_Xd`](AllSpin/PermutationBranch.lean#L976) · [`block5_sign_rep_forces_n6`](AllSpin/PermutationBranch.lean#L1026)

**[Singlet at spin three](../classification.tex#L609-L644)**  The overlaps at n = 6 fix the last scalar equation. Its solution y = −7/3 gives the normalized singlet value 7/6 and hence family V.

[`recouplingF_6_3`](AllSpin/Racah.lean#L1150) · [`recouplingF_6_6`](AllSpin/Racah.lean#L1156) · [`recouplingF_6_36_sq`](AllSpin/Racah.lean#L1162) · [`n6_final_singlet_channel`](AllSpin/PermutationBranch.lean#L1286) · [`perm_n6_block6_of_cycle`](AllSpin/OrbitCorollaries.lean#L1251) · [`affineEquiv_familyV_deficit`](AllSpin/Basic.lean#L220)


## 6. Necessity and sufficiency

**[Exhaustion](../classification.tex#L645-L665)**  The branch proofs cover every nonconstant spectrum. The physical theorem instantiates the block data and recovers the full operator statement.

[`permutation_branch_classification`](AllSpin/Theorem1.lean#L487) · [`theorem1_necessity`](AllSpin/Theorem1.lean#L737) · [`theorem1_physical_necessity`](AllSpin/PhysicalTheorem1.lean#L1535) · [`theorem1_physical`](AllSpin/FamilyVPhysical.lean#L2289)

**[Families I and IV](../classification.tex#L666-L678)**  The braid relation and both singlet contractions prove the identity on the full tensor cube.

[`swapOp_braid`](AllSpin/SU2Rep.lean#L395) · [`singletProj_TL12`](AllSpin/SU2Bridge.lean#L806) · [`singletProj_TL23`](AllSpin/SU2Bridge.lean#L870) · [`physicalRC_familyI`](AllSpin/SU2Bridge.lean#L1152) · [`physicalRC_familyIV`](AllSpin/SU2Bridge.lean#L1163)

**[Family II](../classification.tex#L679-L692)**  The paper uses a single cyclic orbit in each weight space. Lean works directly with the swap and the singlet projector using their Brauer relations. Both give the three-site condition for the same density.

[`brauer_PK2P`](AllSpin/SU2Bridge.lean#L934) · [`brauer_K1QK1`](AllSpin/SU2Bridge.lean#L1023) · [`physicalRC_familyII`](AllSpin/SU2Bridge.lean#L1177)

**[Family III](../classification.tex#L693-L709)**  The paper reads the mixed Taylor coefficient using inversion. Lean bounds the channel expansions to fourth order and extracts the cubic condition along s = z from the real positive-parameter identity. The complex extension is a separate result of Section 4.

[`rhoXXX_taylor3`](AllSpin/RationalXXXSufficiency.lean#L799) · [`ybe_s3_expansion`](AllSpin/RationalXXXSufficiency.lean#L940) · [`physicalRC_familyIII`](AllSpin/RationalXXXSufficiency.lean#L1053) · [`theorem1_physical_sufficiency_I_to_IV`](AllSpin/PhysicalTheorem1.lean#L1560)

**[Family V, sector calculation](../classification.tex#L710-L735)**  For J = 0 through 9 the normalized spectral numerators have denominators 12 and 3456. The paper evaluates rational matrices in an unnormalized basis. Lean checks integer-scaled factorizations of the recoupling matrices.

[`familyV_aZ_j`](AllSpin/FamilyVSufficiency.lean#L401) · [`familyV_eZ_j`](AllSpin/FamilyVSufficiency.lean#L404) · [`n6_dim`](AllSpin/FamilyVSufficiency.lean#L408) · [`familyV_all_sectors_blockRC`](AllSpin/FamilyVSufficiency.lean#L889)

**[Family V, return to operators](../classification.tex#L736-L746)**  The sector equations transfer to the physical highest-weight blocks and then to the full tensor cube. This proves the vanishing residual independently of the coefficient enumeration in the paper.

[`F_n6_phys_blockRC`](AllSpin/FamilyVPhysical.lean#L1876) · [`su2_invariant3_eq_zero_of_hw`](AllSpin/FamilyVPhysical.lean#L192) · [`physicalRC_familyV`](AllSpin/FamilyVPhysical.lean#L2073)


## Appendix A. Recoupling

**[Coupled vectors](../classification.tex#L747-L771)**  Binary forms in the paper correspond to coefficient vectors in the spin basis. Lean constructs the pair and triple highest-weight vectors, their norms and the upper-sector basis. The lower sectors used for spins two and three have dedicated calculations.

[`hwVec`](AllSpin/TwoSiteCG.lean#L255) · [`S2p_mulVec_hwVec`](AllSpin/TwoSiteCG.lean#L295) · [`cgVec_linearIndependent`](AllSpin/TwoSiteCG.lean#L687) · [`v3L`](AllSpin/ThreeSiteCG.lean#L492) · [`S3p_mulVec_v3L`](AllSpin/ThreeSiteCG.lean#L604) · [`e3L_orthonormal`](AllSpin/ThreeSiteRecoupling.lean#L182) · [`e3L_expansion`](AllSpin/ThreeSiteRecoupling.lean#L339)

**[Jacobi matrix](../classification.tex#L772-L789)**  The third-coordinate filtration and Casimir identities give the diagonal and adjacent entries, with zero entries beyond the first off-diagonal.

[`hwSpace_support`](AllSpin/ThreeSiteRecoupling.lean#L220) · [`C12_add_C23_add_C13`](AllSpin/ThreeSiteIdent.lean#L524) · [`C23_diag`](AllSpin/ThreeSiteIdent.lean#L631) · [`C23_tridiag_zero`](AllSpin/ThreeSiteIdent.lean#L667) · [`C23_off_diag`](AllSpin/ThreeSiteIdent.lean#L901)

**[Normalization](../classification.tex#L790-L806)**  The coefficient-vector normalization absorbs factors from the binary forms. The comparison is through the resulting normalized matrix entries and positive off-diagonal, which are independent of the initial scaling.

[`hwVec_dot_self`](AllSpin/ThreeSiteCG.lean#L119) · [`v3L_dot_self`](AllSpin/ThreeSiteCG.lean#L717) · [`T_off`](AllSpin/RacahRecurrence.lean#L65) · [`T_off_pos`](AllSpin/RacahRecurrence.lean#L71)

**[Phase and last column](../classification.tex#L807-L823)**  The common signed last overlap and the tridiagonal recurrence identify the physical matrix with the Racah formula. The finite sum proves nonvanishing directly. The paper uses the lowest eigenvector.

[`F_phys_tridiag`](AllSpin/ThreeSiteIdent.lean#L1282) · [`F_phys_last_diag`](AllSpin/ThreeSiteRecoupling.lean#L578) · [`recouplingF_tridiag`](AllSpin/RacahRecurrence.lean#L747) · [`tridiag_symm_eq`](AllSpin/RacahRecurrence.lean#L827) · [`F_phys_eq_recouplingF`](AllSpin/ThreeSiteIdent.lean#L1406) · [`recouplingF_last_col_formula`](AllSpin/Racah.lean#L258)

**[Backward substitution](../classification.tex#L824-L840)**  The paper computes entries with scalar polynomials. Lean obtains the needed column ratios and nonzero minors from the explicit recoupling sum.

[`recouplingF_next_ratio`](AllSpin/Racah.lean#L630) · [`recouplingF_next_two_row_det_ne_zero`](AllSpin/Racah.lean#L678)

**[Lower sector](../classification.tex#L841-L849)**  The spin-two overlap data are checked in the physical lower sector.

[`F_n4_J1_phys_diag`](AllSpin/PhysicalTheorem1.lean#L1030)

**[Additional entries](../classification.tex#L850-L865)**  The fifth-block diagonal entries and the sixth-block entries at n = 6 supply the exceptional branch.

[`recouplingF_5_1`](AllSpin/Racah.lean#L919) · [`recouplingF_5_3`](AllSpin/Racah.lean#L1024) · [`recouplingF_5_5`](AllSpin/Racah.lean#L893) · [`recouplingF_6_3`](AllSpin/Racah.lean#L1150) · [`recouplingF_6_6`](AllSpin/Racah.lean#L1156)


## Appendix B. Local conservation

**[Canonical blocks](../classification.tex#L866-L885)**  Endpoint-traceless blocks encode line interactions modulo scalars. On rings, decomposition and extraction connect the top nonzero block to the least range of a sum of translates with site-dependent coefficients.

[`IsTracelessBlock`](AllSpin/InfiniteChainBoost.lean#L276) · [`projExactBlock`](AllSpin/InfiniteChainBoost.lean#L290) · [`InfOp.HasRange`](AllSpin/InfiniteChainBoost.lean#L2079) · [`ring_canonical_decomp`](AllSpin/OperatorClassification.lean#L332) · [`ring_exact_range_unique`](AllSpin/InfiniteChainBoost.lean#L1564) · [`hasRingRange_of_canonical`](AllSpin/OperatorClassification.lean#L309)

**[Centered interaction](../classification.tex#L886-L898)**  The partial traces of the centered interaction vanish. The adjoint spin spaces decompose the matrix space, and the bond map acts diagonally on them.

[`hTraceless_tr2_1`](AllSpin/EndpointInjectivity.lean#L1165) · [`hTraceless_tr2_2`](AllSpin/EndpointInjectivity.lean#L1185) · [`Wl_decomp_dims`](AllSpin/EndpointInjectivity.lean#L453) · [`Wl_irreducible`](AllSpin/EndpointInjectivity.lean#L763) · [`bondMapL_hTraceless_diag`](AllSpin/EndpointInjectivity.lean#L1364)

**[Endpoint injectivity](../classification.tex#L899-L911)**  The commutant of a positive rank is scalar. Nonzero brackets between active ranks yield injective extensions at both ends.

[`commutant_Wl_scalar`](AllSpin/EndpointInjectivity.lean#L918) · [`bracket_Wl_Wm_ne_zero`](AllSpin/EndpointInjectivity.lean#L994) · [`endpoint_comm_injective_left`](AllSpin/EndpointInjectivity.lean#L1466) · [`endpoint_comm_injective_right`](AllSpin/EndpointInjectivity.lean#L1492)

**[Two-site rigidity](../classification.tex#L912-L929)**  The intertwiner equation forces a single site-independent multiple of the centered interaction.

[`ad_intertwiner_on_Wl`](AllSpin/EndpointInjectivity.lean#L833) · [`two_site_constraint_physical`](AllSpin/EndpointInjectivity.lean#L1649)

**[Top block](../classification.tex#L930-L947)**  Left and right extension agree on the iterated commutator. Endpoint injectivity prevents vanishing. Repeated intersection reduces the leading equation to two sites.

[`deltaKBlock_ne_zero`](AllSpin/LocalChargeDescent.lean#L905) · [`deltaK_left_eq_right`](AllSpin/LocalChargeDescent.lean#L919) · [`opR_eq_opL_step_down`](AllSpin/LocalChargeDescent.lean#L856) · [`top_block_rigidity_int`](AllSpin/LocalChargeDescent.lean#L1016)

**[Next coefficient](../classification.tex#L948-L956)**  Extraction of the two highest block lengths supplies the inhomogeneous equation, with a separate calculation for a ring.

[`infComm_physInfH_blk_top`](AllSpin/LocalChargeDescent.lean#L2798) · [`infComm_physInfH_blk_sub`](AllSpin/LocalChargeDescent.lean#L2953) · [`projExactBlock_extractRing_sum_general`](AllSpin/LocalChargeDescent.lean#L2386)

**[Weighted decomposition](../classification.tex#L957-L985)**  The left and right sums satisfy the two weighted identities that lower the range.

[`F_L_add_F_R`](AllSpin/LocalChargeDescent.lean#L1204) · [`A_L_add_A_R`](AllSpin/LocalChargeDescent.lean#L1450) · [`opR_A_L_add_opL_A_R`](AllSpin/LocalChargeDescent.lean#L1479)

**[Descent](../classification.tex#L986-L994)**  Projection commutes with extension. The single-step theorem takes m + 1 to m for m ≥ 1, and iteration reaches range three without a translation hypothesis.

[`projExactBlock_opR`](AllSpin/LocalChargeDescent.lean#L1581) · [`projExactBlock_opL`](AllSpin/LocalChargeDescent.lean#L1635) · [`hokkyo_prop12_descent_step`](AllSpin/LocalChargeDescent.lean#L1647) · [`hokkyo_descent_to_range3`](AllSpin/LocalChargeDescent.lean#L1701)

**[Necessity](../classification.tex#L995-L1012)**  The generator and transpose arguments force the projected three-site term to vanish. Splitting and reversal yield the cubic condition. Descent applies separately to line and periodic coefficients.

[`su2_invariant2_symmetric`](AllSpin/EndpointInjectivity.lean#L2063) · [`reshetikhinD_split_implies_physicalRC`](AllSpin/PhysicalChain.lean#L706) · [`range3_eq_implies_inFiveFamilies`](AllSpin/LocalChargeDescent.lean#L2184) · [`ring_conserved_charge_implies_inFiveFamilies`](AllSpin/LocalChargeDescent.lean#L2541) · [`infinite_conserved_charge_implies_inFiveFamilies`](AllSpin/LocalChargeDescent.lean#L3325)

**[Boost recursion](../classification.tex#L1013-L1025)**  The formal finite-range bracket obeys Jacobi. The first boost charge commutes with the Hamiltonian and the recursion preserves translation invariance.

[`infComm_jacobi`](AllSpin/InfiniteChainBoost.lean#L2772) · [`boostOp`](AllSpin/InfiniteChainBoost.lean#L2206) · [`infBoostQ`](AllSpin/InfiniteChainBoost.lean#L3375) · [`physInfH_comm_Q1_eq_zero`](AllSpin/InfiniteChainBoost.lean#L4458) · [`isTransInv_boost_comm`](AllSpin/InfiniteChainBoost.lean#L3381)

**[Conservation and commutation](../classification.tex#L1026-L1044)**  Wrapping is injective in the range window and respects the commutator on sufficiently long rings. The double-commutator argument and induction yield the commuting hierarchy.

[`toRing_injective`](AllSpin/InfiniteChainBoost.lean#L2927) · [`toRing_infComm`](AllSpin/InfiniteChainBoost.lean#L2943) · [`infComm_double_zero_imp_zero`](AllSpin/InfiniteChainBoost.lean#L3349) · [`inf_hokkyo_theorem1`](AllSpin/InfiniteChainBoost.lean#L3422) · [`hokkyo_theorem1_physical`](AllSpin/InfiniteChainBoost.lean#L4542)

**[Exact range](../classification.tex#L1045-L1051)**  The top-block recursion and injectivity prove nonvanishing at range m + 2. The factorial formula and the optional Hermitian rescaling describe the paper’s normalization. The operator corollary requires existence and commutation of charges.

[`physBoostQ_top_block`](AllSpin/InfiniteChainBoost.lean#L4154) · [`physBoostQ_hasRange`](AllSpin/InfiniteChainBoost.lean#L3811) · [`hokkyo_theorem1_physical`](AllSpin/InfiniteChainBoost.lean#L4542) · [`corollary2_physical_infinite_operator`](AllSpin/OperatorClassification.lean#L580)

**[Periodic bounds](../classification.tex#L1052-L1056)**  The bound 2(m + 2) ≤ N suffices for exact range, conservation uses 2(m + 4) < N and mutual commutation uses 2(m + j + 4) < N. The hierarchy lemma gives nonvanishing. The operator corollary proves literal exact range by excluding a shorter decomposition.

[`hokkyo_corollary2_physical`](AllSpin/InfiniteChainBoost.lean#L4582) · [`corollary2_physical_ring_operator`](AllSpin/OperatorClassification.lean#L466)
