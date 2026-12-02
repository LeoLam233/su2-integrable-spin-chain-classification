import AllSpin.LocalChargeDescent

/-!
# AllSpin.OperatorClassification — Operator-Level Theorem 1 & Literal Exact-Range Corollary 2

Closes the remaining operator-level and literal exact-range interfaces directly matching
Theorem 1 and Corollary 2 of *All-spin classification of isotropic nearest-neighbour integrable
chains*:

1. **Operator-level Hermitian `SU(2)` spectral decomposition**:
   Every Hermitian `SU(2)`-invariant two-site operator `h : Matrix (Site2 n) (Site2 n) ℂ`
   uniquely equals `∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j` with `lam : Fin (n + 1) → ℝ`,
   and `h` is nonconstant (`¬ ∃ c : ℂ, h = c • 1`) iff `NonconstantSpec lam`.
2. **Operator-level Theorem 1 (`theorem1_physical_operator`)**:
   Quantifies directly over arbitrary `h : Matrix (Site2 n) (Site2 n) ℂ` with `hᴴ = h`,
   `IsSU2Invariant2 n h`, `¬ ∃ c : ℂ, h = c • 1`, and proves `PhysicalRC n h ↔ InFiveFamiliesOp n h`.
3. **Canonical Traceless-Endpoint Decomposition & Literal Exact-Range Equivalence on Periodic Rings**:
   Defines `HasRingRange n N r Q` (`∃ O : ZMod N → BlockOp n r, Q = ∑ j, embedRing j (O j)`) and
   `HasExactRingRange n N k Q` (`HasRingRange n N k Q ∧ ¬ HasRingRange n N (k - 1) Q`).
   Proves that every `k`-local ring operator decomposes into scalar + traceless-endpoint blocks
   of ranges `1..k`, closing both necessity (for arbitrary `k`-local ring charges without
   pre-assuming traceless endpoints) and sufficiency (with explicit exact range `m + 2`).
4. **Operator-level Corollary 2 (`corollary2_physical_ring_operator` &
   `corollary2_physical_infinite_operator`)**:
   Full operator-level necessity + exact-range sufficiency on both periodic rings and `ℤ`.
-/

namespace AllSpin

open Matrix BigOperators Finset

/-! ### Part 1: Operator-Level Spectral Bridge & Theorem 1 -/

lemma pairProj_ne_zero (n : ℕ) (j : Fin (n + 1)) : pairProj n j ≠ 0 := by
  intro h0
  let idx : CGIdx n := ⟨j, ⟨0, by omega⟩⟩
  have h1 := pairProj_mulVec_cgVec n j idx
  rw [h0, zero_mulVec] at h1
  simp only [idx, ↓reduceIte] at h1
  exact cgVec_ne_zero n idx h1.symm

lemma sum_pairProj_coeff_eq (n : ℕ) (c d : Fin (n + 1) → ℂ)
    (h : (∑ j : Fin (n + 1), c j • pairProj n j) = ∑ j : Fin (n + 1), d j • pairProj n j) :
    c = d := by
  funext j
  let idx : CGIdx n := ⟨j, ⟨0, by omega⟩⟩
  have hv := congrArg (fun M => M *ᵥ cgVec n idx) h
  simp only [sum_mulVec, Matrix.smul_mulVec, pairProj_mulVec_cgVec] at hv
  rw [Finset.sum_eq_single j, Finset.sum_eq_single j] at hv
  · simp only [idx, ↓reduceIte] at hv
    have hsub : (c j - d j) • cgVec n idx = 0 := by rw [sub_smul, hv, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (cgVec_ne_zero n idx))
  · intro k _ hkj; rw [ite_eq_right (fun h => absurd h.symm hkj), smul_zero]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem
  · intro k _ hkj; rw [ite_eq_right (fun h => absurd h.symm hkj), smul_zero]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

lemma casimir2_conjTranspose_op (n : ℕ) : (casimir2 n)ᴴ = casimir2 n := by
  unfold casimir2
  have hS2x : (S2x n)ᴴ = S2x n := by
    simp [S2x, kron_conjTranspose, SxMat_conjTranspose]
  have hS2y : (S2y n)ᴴ = S2y n := by
    simp [S2y, kron_conjTranspose, SyMat_conjTranspose]
  have hS2z : (S2z n)ᴴ = S2z n := by
    simp [S2z, kron_conjTranspose, SzMat_conjTranspose]
  simp only [sq, conjTranspose_add, conjTranspose_mul, hS2x, hS2y, hS2z]

lemma pairProj_conjTranspose_op (n : ℕ) (j : Fin (n + 1)) : (pairProj n j)ᴴ = pairProj n j := by
  let f : Fin (n + 1) → Matrix (Site2 n) (Site2 n) ℂ := fun k =>
    ((1 : ℂ) / (((j.val : ℂ) * ((j.val : ℂ) + 1)) - ((k.val : ℂ) * ((k.val : ℂ) + 1)))) •
      (casimir2 n - (((k.val : ℂ) * ((k.val : ℂ) + 1)) • (1 : Matrix (Site2 n) (Site2 n) ℂ)))
  have hterm : ∀ k : Fin (n + 1), (f k)ᴴ = f k := by
    intro k; dsimp only [f]
    rw [conjTranspose_smul, conjTranspose_sub, casimir2_conjTranspose_op, conjTranspose_smul,
      conjTranspose_one]
    congr 1 <;> simp
  have hcomm : ∀ k₁ k₂ : Fin (n + 1), f k₁ * f k₂ = f k₂ * f k₁ := by
    intro k₁ k₂; dsimp only [f]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    rw [mul_comm (1 / (((j.val : ℂ) * ((j.val : ℂ) + 1)) - ((k₁.val : ℂ) * ((k₁.val : ℂ) + 1))))]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_sub, smul_smul]
    rw [mul_comm ((k₂.val : ℂ) * ((k₂.val : ℂ) + 1))]
    abel
  have hcomm_prod : ∀ (k : Fin (n + 1)) (M : List (Fin (n + 1))),
      (M.map f).prod * f k = f k * (M.map f).prod := by
    intro k M
    induction M with
    | nil => simp
    | cons k' ms ihm =>
      simp only [List.map_cons, List.prod_cons]
      calc (f k' * (ms.map f).prod) * f k
          = f k' * ((ms.map f).prod * f k) := Matrix.mul_assoc _ _ _
        _ = f k' * (f k * (ms.map f).prod) := by rw [ihm]
        _ = (f k' * f k) * (ms.map f).prod := (Matrix.mul_assoc _ _ _).symm
        _ = (f k * f k') * (ms.map f).prod := by rw [hcomm k' k]
        _ = f k * (f k' * (ms.map f).prod) := Matrix.mul_assoc _ _ _
  have hprod : ∀ L : List (Fin (n + 1)), ((L.map f).prod)ᴴ = (L.map f).prod := by
    intro L
    induction L with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons, List.prod_cons, conjTranspose_mul, ih, hterm k]
      exact hcomm_prod k ks
  unfold pairProj
  exact hprod _

/-- Every Hermitian `SU(2)`-invariant two-site operator `h` on `V_S ⊗ V_S` has a unique real
pair-spin spectral decomposition `h = ∑ j, (lam j : ℂ) • pairProj n j`. -/
theorem su2_invariant2_hermitian_spectral_decomp (n : ℕ) (h : Matrix (Site2 n) (Site2 n) ℂ)
    (hherm : hᴴ = h) (hinv : IsSU2Invariant2 n h) :
    ∃! lam : Fin (n + 1) → ℝ, h = ∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j := by
  rcases su2_invariant2_spectral_decomp n h hinv with ⟨lamC, hlamC⟩
  have hconj : (∑ j : Fin (n + 1), star (lamC j) • pairProj n j) =
      ∑ j : Fin (n + 1), lamC j • pairProj n j := by
    calc ∑ j : Fin (n + 1), star (lamC j) • pairProj n j
        = ∑ j : Fin (n + 1), (lamC j • pairProj n j)ᴴ := by
            apply Finset.sum_congr rfl; intro j _
            rw [conjTranspose_smul, pairProj_conjTranspose_op]
      _ = hᴴ := by rw [← conjTranspose_sum, ← hlamC]
      _ = h := hherm
      _ = ∑ j : Fin (n + 1), lamC j • pairProj n j := hlamC
  have hreal : ∀ j, star (lamC j) = lamC j := congrFun (sum_pairProj_coeff_eq n _ _ hconj)
  have hofReal : ∀ j, ((lamC j).re : ℂ) = lamC j := by
    intro j
    have him : (lamC j).im = 0 := by
      have h1 := congrArg Complex.im (hreal j)
      simp only [RCLike.star_def, Complex.conj_im] at h1
      linarith
    exact Complex.ext rfl (by simp [him])
  refine ⟨fun j => (lamC j).re, ?_, ?_⟩
  · rw [hlamC]
    exact Finset.sum_congr rfl fun j _ => by rw [hofReal j]
  · intro lam' hlam'
    have hEq := sum_pairProj_coeff_eq n (fun j => (lam' j : ℂ)) (fun j => ((lamC j).re : ℂ))
      (by
        rw [← hlam', hlamC]
        exact Finset.sum_congr rfl fun j _ => by rw [hofReal j])
    funext j
    exact Complex.ofReal_injective (congrFun hEq j)

/-- A Hermitian `SU(2)`-invariant operator `h = ∑ j, lam_j P_j` is nonconstant (`¬ ∃ c, h = c • 1`)
if and only if its pair-spin spectrum satisfies `NonconstantSpec lam`. -/
theorem not_scalar_iff_nonconstantSpec (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    (¬ ∃ c : ℂ, (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j) =
      c • (1 : Matrix (Site2 n) (Site2 n) ℂ)) ↔ NonconstantSpec lam := by
  constructor
  · intro hns
    by_contra hcon
    simp only [NonconstantSpec, not_exists, not_not] at hcon
    apply hns
    refine ⟨(lam 0 : ℂ), ?_⟩
    rw [← pairProj_sum n, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [hcon j 0]
  · rintro ⟨j₁, j₂, hne⟩ ⟨c, hc⟩
    rw [← pairProj_sum n, Finset.smul_sum] at hc
    have hcoeff := sum_pairProj_coeff_eq n (fun j => (lam j : ℂ)) (fun _ => c) hc
    have h1 := congrFun hcoeff j₁
    have h2 := congrFun hcoeff j₂
    exact hne (Complex.ofReal_injective (h1.trans h2.symm))

/-- The five canonical physical two-site densities `h^I .. h^V` of eq. (2) (`AllSpin_Classification_Final.tex`). -/
noncomputable def hFamilyI (n : ℕ) : Matrix (Site2 n) (Site2 n) ℂ :=
  ∑ j : Fin (n + 1), (familyI n j : ℂ) • pairProj n j

noncomputable def hFamilyII (n : ℕ) : Matrix (Site2 n) (Site2 n) ℂ :=
  ∑ j : Fin (n + 1), (familyII n j : ℂ) • pairProj n j

noncomputable def hFamilyIII (n : ℕ) : Matrix (Site2 n) (Site2 n) ℂ :=
  ∑ j : Fin (n + 1), (familyIII n j : ℂ) • pairProj n j

noncomputable def hFamilyIV (n : ℕ) : Matrix (Site2 n) (Site2 n) ℂ :=
  ∑ j : Fin (n + 1), (familyIV n j : ℂ) • pairProj n j

noncomputable def hFamilyV : Matrix (Site2 6) (Site2 6) ℂ :=
  ∑ j : Fin 7, (familyV j : ℂ) • pairProj 6 j

/-- Operator-level real affine equivalence `h = a • h₀ + b • I` (`a, b ∈ ℝ`, `a ≠ 0`). -/
def RealAffineEquivOp {n : ℕ} (h h₀ : Matrix (Site2 n) (Site2 n) ℂ) : Prop :=
  ∃ a b : ℝ, a ≠ 0 ∧ h = (a : ℂ) • h₀ + (b : ℂ) • (1 : Matrix (Site2 n) (Site2 n) ℂ)

/-- Operator-level membership in one of the five families I–V up to real affine changes. -/
def InFiveFamiliesOp (n : ℕ) (h : Matrix (Site2 n) (Site2 n) ℂ) : Prop :=
  RealAffineEquivOp h (hFamilyI n) ∨
  RealAffineEquivOp h (hFamilyII n) ∨
  RealAffineEquivOp h (hFamilyIII n) ∨
  RealAffineEquivOp h (hFamilyIV n) ∨
  ∃ hn : n = 6, RealAffineEquivOp h (hn ▸ hFamilyV)

lemma realAffineEquivOp_iff_spec {n : ℕ} (lam mu : Fin (n + 1) → ℝ) :
    RealAffineEquivOp (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j)
      (∑ j : Fin (n + 1), (mu j : ℂ) • pairProj n j) ↔ AffineEquivSpec lam mu := by
  constructor
  · rintro ⟨a, b, ha, heq⟩
    refine ⟨a, b, ha, fun j => ?_⟩
    have hrhs : (a : ℂ) • (∑ j : Fin (n + 1), (mu j : ℂ) • pairProj n j) +
        (b : ℂ) • (1 : Matrix (Site2 n) (Site2 n) ℂ) =
        ∑ j : Fin (n + 1), ((a * mu j + b : ℝ) : ℂ) • pairProj n j := by
      conv_lhs => rw [← pairProj_sum n]
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      rw [smul_smul, ← add_smul]; congr 1; push_cast; ring
    rw [hrhs] at heq
    exact Complex.ofReal_injective (congrFun (sum_pairProj_coeff_eq n _ _ heq) j)
  · rintro ⟨a, b, ha, hspec⟩
    refine ⟨a, b, ha, ?_⟩
    conv_rhs => rw [← pairProj_sum n]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [smul_smul, ← add_smul, hspec j]; congr 1; push_cast; ring

theorem inFiveFamiliesOp_iff (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    InFiveFamiliesOp n (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j) ↔ InFiveFamilies n lam := by
  unfold InFiveFamiliesOp InFiveFamilies hFamilyI hFamilyII hFamilyIII hFamilyIV
  simp only [realAffineEquivOp_iff_spec]
  constructor
  · rintro (h | h | h | h | ⟨hn6, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · subst hn6
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (realAffineEquivOp_iff_spec lam familyV).mp h⟩)))
  · rintro (h | h | h | h | ⟨hn6, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · subst hn6
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (realAffineEquivOp_iff_spec lam familyV).mpr h⟩)))

/-- **Operator-Level Theorem 1 (`AllSpin_Classification_Final.tex`, Theorem 1)**:
For every spin `S = n/2` (`n ≥ 1`) and every nonconstant Hermitian `SU(2)`-invariant two-site
density `h` on `V_S ⊗ V_S`, `h` satisfies the full three-site Reshetikhin condition `PhysicalRC n h`
if and only if `h` is real-affinely equivalent to one of the five families `h^I .. h^V`. -/
theorem theorem1_physical_operator (n : ℕ) (hn : 1 ≤ n)
    (h : Matrix (Site2 n) (Site2 n) ℂ)
    (hherm : hᴴ = h) (hinv : IsSU2Invariant2 n h)
    (hnc : ¬ ∃ c : ℂ, h = c • (1 : Matrix (Site2 n) (Site2 n) ℂ)) :
    PhysicalRC n h ↔ InFiveFamiliesOp n h := by
  rcases (su2_invariant2_hermitian_spectral_decomp n h hherm hinv).exists with ⟨lam, rfl⟩
  have hnc_spec : NonconstantSpec lam := (not_scalar_iff_nonconstantSpec n lam).mp hnc
  rw [inFiveFamiliesOp_iff]
  exact theorem1_physical n hn lam hnc_spec

/-! ### Part 2: Canonical Traceless-Endpoint Decomposition & Literal Exact-Range on Periodic Rings -/

/-- A periodic-ring operator `Q` has range at most `r` if it is a sum of `r`-site operators
placed on consecutive intervals `[j, j + r - 1]` (with arbitrary site dependence). -/
def HasRingRange (n N : ℕ) [NeZero N] (r : ℕ) (Q : RingOp n N) : Prop :=
  ∃ O : ZMod N → BlockOp n r, Q = ∑ j : ZMod N, embedRing j (O j)

/-- Literal exact range `k` (manuscript line 55): `Q` is a sum of `k`-site terms and is NOT
a sum of `(k - 1)`-site terms. -/
def HasExactRingRange (n N : ℕ) [NeZero N] (k : ℕ) (Q : RingOp n N) : Prop :=
  HasRingRange n N k Q ∧ ¬ HasRingRange n N (k - 1) Q

lemma embedRing_zero_block_eq_smul {n N : ℕ} [NeZero N] (j : ZMod N) (M : BlockOp n 0) :
    embedRing (n := n) (N := N) j M = M Fin.elim0 Fin.elim0 • (1 : RingOp n N) := by
  ext σ τ
  simp only [embedRing, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hall : (∀ i : ZMod N, (∀ t : Fin 0, i ≠ j + (t.val : ZMod N)) → σ i = τ i) ↔ σ = τ := by
    constructor
    · intro h; funext i; exact h i (fun t => Fin.elim0 t)
    · intro h i _; rw [h]
  by_cases hst : σ = τ
  · subst hst; simp only [↓reduceIte, mul_one, implies_true]
    congr 1 <;> funext t <;> exact Fin.elim0 t
  · simp only [show ¬(∀ i : ZMod N, (∀ t : Fin 0, i ≠ j + (t.val : ZMod N)) → σ i = τ i) from fun h => hst (hall.mp h),
      hst, ↓reduceIte, mul_zero]

lemma embedRing_one_eq_one {n N : ℕ} [NeZero N] {k : ℕ} (j : ZMod N) :
    embedRing (n := n) (N := N) j (1 : BlockOp n k) = (1 : RingOp n N) := by
  ext σ τ
  simp only [embedRing, Matrix.of_apply, Matrix.one_apply]
  by_cases hst : σ = τ
  · subst hst; simp
  · rw [ite_eq_right (fun h => absurd h hst)]
    split_ifs with h1 h2
    · exfalso; apply hst; funext i
      by_cases hi : ∃ t : Fin k, i = j + (t.val : ZMod N)
      · rcases hi with ⟨t, rfl⟩; exact congrFun h2 t
      · push Not at hi; exact h1 i hi
    · rfl
    · rfl

lemma sum_const_div_smul_one {n N : ℕ} [NeZero N] (c : ℂ) :
    (∑ _j : ZMod N, (c / (N : ℂ)) • (1 : RingOp n N)) = c • (1 : RingOp n N) := by
  have hN : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, mul_div_cancel₀ _ hN]

lemma hasRingRange_zero_iff_scalar {n N : ℕ} [NeZero N] (Q : RingOp n N) :
    HasRingRange n N 0 Q ↔ ∃ c : ℂ, Q = c • (1 : RingOp n N) := by
  constructor
  · rintro ⟨O, rfl⟩
    refine ⟨∑ j : ZMod N, O j Fin.elim0 Fin.elim0, ?_⟩
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => embedRing_zero_block_eq_smul j (O j)
  · rintro ⟨c, rfl⟩
    refine ⟨fun _ => (c / (N : ℂ)) • (1 : BlockOp n 0), ?_⟩
    trans ∑ _j : ZMod N, (c / (N : ℂ)) • (1 : RingOp n N)
    · exact (sum_const_div_smul_one c).symm
    · apply Finset.sum_congr rfl; intro j _
      rw [embedRing_zero_block_eq_smul]; simp

lemma hasRingRange_of_canonical {n N k : ℕ} [NeZero N] (hk : k ≤ N)
    (c : ℂ) (q : ZMod N → (r : ℕ) → BlockOp n r) :
    HasRingRange n N k (c • (1 : RingOp n N) +
      ∑ r ∈ Finset.Icc 1 k, ∑ j : ZMod N, embedRing j (q j r)) := by
  refine ⟨fun j => (c / (N : ℂ)) • (1 : BlockOp n k) +
      ∑ r ∈ Finset.Icc 1 k, if hr : r ≤ k then liftBlock (m := k) 0 (by omega) (q j r) else 0, ?_⟩
  have hsum : ∀ j : ZMod N,
      embedRing j ((c / (N : ℂ)) • (1 : BlockOp n k) +
        ∑ r ∈ Finset.Icc 1 k, if hr : r ≤ k then liftBlock (m := k) 0 (by omega) (q j r) else 0) =
      (c / (N : ℂ)) • (1 : RingOp n N) +
      ∑ r ∈ Finset.Icc 1 k, embedRing j (q j r) := by
    intro j
    rw [embedRing_add, embedRing_smul, embedRing_one_eq_one, embedRing_sum]
    congr 1
    apply Finset.sum_congr rfl; intro r hr
    have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
    simp only [hrk, ↓reduceDIte]; rw [embedRing_liftBlock hk]; simp
  rw [Finset.sum_congr rfl (fun j _ => hsum j), Finset.sum_add_distrib, Finset.sum_comm,
    sum_const_div_smul_one]

/-- **Canonical Traceless-Endpoint Decomposition on Periodic Rings**:
Every arbitrary `r`-local ring operator `∑ j, embedRing j (O j)` (`r ≤ N`) decomposes as
`c • 1 + ∑ s ∈ Icc 1 r, ∑ j, embedRing j (q j s)` with every `q j s` endpoint-traceless. -/
theorem ring_canonical_decomp {n N : ℕ} [NeZero N] :
    ∀ (r : ℕ), r ≤ N → ∀ (O : ZMod N → BlockOp n r),
      ∃ (c : ℂ) (q : ZMod N → (s : ℕ) → BlockOp n s),
        (∀ j s, IsTracelessBlock s (q j s)) ∧
        (∑ j : ZMod N, embedRing j (O j)) =
          c • (1 : RingOp n N) +
          ∑ s ∈ Finset.Icc 1 r, ∑ j : ZMod N, embedRing j (q j s) := by
  intro r
  induction r with
  | zero =>
    intro _ O
    rcases (hasRingRange_zero_iff_scalar (∑ j : ZMod N, embedRing j (O j))).mp ⟨O, rfl⟩ with ⟨c, hc⟩
    refine ⟨c, fun _ _ => 0, fun _ _ => isTracelessBlock_zero _, ?_⟩
    simp [hc]
  | succ r' ih =>
    intro hr O
    cases r' with
    | zero =>
      let c : ℂ := ∑ j : ZMod N, (((n + 1 : ℕ) : ℂ))⁻¹ * (O j).trace
      let q : ZMod N → (s : ℕ) → BlockOp n s := fun j s =>
        if hs : s = 1 then hs ▸ projExactBlock 1 (O j) else 0
      refine ⟨c, q, ?_, ?_⟩
      · intro j s; dsimp [q]
        split_ifs with hs
        · subst hs; exact projExactBlock_isTraceless 1 (O j)
        · exact isTracelessBlock_zero s
      · have hIcc : Finset.Icc 1 1 = {1} := by decide
        rw [hIcc, Finset.sum_singleton]
        have hstep : ∀ j : ZMod N,
            embedRing j (O j) =
            ((((n + 1 : ℕ) : ℂ))⁻¹ * (O j).trace) • (1 : RingOp n N) +
            embedRing j (q j 1) := by
          intro j
          have h1 : O j = ((((n + 1 : ℕ) : ℂ))⁻¹ * (O j).trace) • (1 : BlockOp n 1) +
              projExactBlock 1 (O j) := by
            simp only [projExactBlock, smul_smul]; abel
          conv_lhs => rw [h1]
          rw [embedRing_add, embedRing_smul, embedRing_one_eq_one]
          simp [q]
        rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_add_distrib, ← Finset.sum_smul]
    | succ k =>
      let B0 : ZMod N → BlockOp n (k + 1) := fun j =>
        (((n + 1 : ℕ) : ℂ))⁻¹ • trRight (O j)
      let B1 : ZMod N → BlockOp n (k + 1) := fun j =>
        (((n + 1 : ℕ) : ℂ))⁻¹ • trLeft (stripRight (O j))
      let O' : ZMod N → BlockOp n (k + 1) := fun j => B0 j + B1 (j - 1)
      have hpeel : (∑ j : ZMod N, embedRing j (O j)) =
          (∑ j : ZMod N, embedRing j (projExactBlock (k + 2) (O j))) +
          (∑ j : ZMod N, embedRing j (O' j)) := by
        have h1 : ∀ j : ZMod N,
            embedRing j (O j) =
            embedRing j (projExactBlock (k + 2) (O j)) +
            embedRing j (B0 j) +
            embedRing (j + 1) (B1 j) := by
          intro j
          have hA : O j = projExactBlock (k + 2) (O j) +
              liftBlock (m := k + 2) 0 (by omega) (B0 j) +
              liftBlock (m := k + 2) 1 (by omega) (B1 j) := by
            simp only [projExactBlock, stripLeft, stripRight, B0, B1, liftBlock_smul]; abel
          conv_lhs => rw [hA]
          rw [embedRing_add, embedRing_add, embedRing_liftBlock hr, embedRing_liftBlock hr]
          simp
        rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, Finset.sum_add_distrib,
          add_assoc]
        congr 1
        have hshift : (∑ j : ZMod N, embedRing (j + 1) (B1 j)) =
            ∑ j : ZMod N, embedRing j (B1 (j - 1)) := by
          rw [← Equiv.sum_comp (Equiv.subRight (1 : ZMod N))]
          apply Finset.sum_congr rfl; intro j _; simp
        rw [hshift, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [← embedRing_add]
      rcases ih (by omega) O' with ⟨c, q', hq'_tr, hq'_eq⟩
      let q : ZMod N → (s : ℕ) → BlockOp n s := fun j s =>
        if hs : s = k + 2 then hs ▸ projExactBlock (k + 2) (O j) else q' j s
      refine ⟨c, q, ?_, ?_⟩
      · intro j s; dsimp [q]
        split_ifs with hs
        · subst hs; exact projExactBlock_isTraceless (k + 2) (O j)
        · exact hq'_tr j s
      · rw [hpeel, hq'_eq]
        have hsplit : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hlow : (∑ s ∈ Finset.Icc 1 (k + 1), ∑ j : ZMod N, embedRing j (q j s)) =
            ∑ s ∈ Finset.Icc 1 (k + 1), ∑ j : ZMod N, embedRing j (q' j s) := by
          apply Finset.sum_congr rfl; intro s hs
          have hne : s ≠ k + 2 := by have := (Finset.mem_Icc.mp hs).2; omega
          apply Finset.sum_congr rfl; intro j _; simp [q, hne]
        have htop : (∑ j : ZMod N, embedRing j (q j (k + 2))) =
            ∑ j : ZMod N, embedRing j (projExactBlock (k + 2) (O j)) := by
          apply Finset.sum_congr rfl; intro j _; simp [q]
        rw [hlow, htop]; abel

lemma extractRing_smul_op {n N r : ℕ} [NeZero N] (i : ZMod N) (hrN : r ≤ N)
    (c : ℂ) (M : RingOp n N) :
    extractRing (n := n) (N := N) i r hrN (c • M) =
    c • extractRing (n := n) (N := N) i r hrN M := by
  ext σ τ
  simp only [extractRing, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  split_ifs <;> ring

lemma projExactBlock_extractRing_one {n N r : ℕ} [NeZero N] (hr : 2 ≤ r) (hrN : r ≤ N) (i : ZMod N) :
    projExactBlock r (extractRing (n := n) (N := N) i r hrN (1 : RingOp n N)) = 0 := by
  have h1 : (1 : RingOp n N) = embedRing i (1 : BlockOp n r) := (embedRing_one_eq_one i).symm
  rw [h1, extractRing_embedRing_self]
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  have hlift : (1 : BlockOp n (k + 2)) = liftBlock (m := k + 2) 0 (by omega) (1 : BlockOp n (k + 1)) := by
    ext σ τ
    simp only [liftBlock, Matrix.of_apply, Matrix.one_apply, Nat.zero_add]
    by_cases hst : σ = τ
    · subst hst; simp
    · rw [ite_eq_right (fun h => absurd h hst)]
      split_ifs with h1 h2
      · exfalso; apply hst; funext t
        by_cases ht : t.val < k + 1
        · exact congrFun h2 ⟨t.val, ht⟩
        · exact h1 t (by omega)
      · rfl
      · rfl
  rw [hlift]
  exact projExactBlock_liftBlock_zero (1 : BlockOp n (k + 1))

/-- **Operator-Level & Literal Exact-Range Corollary 2 on Periodic Rings**:
For every spin `S = n/2` (`n ≥ 1`), every nonconstant Hermitian `SU(2)`-invariant two-site
density `h`, and any periodic ring size `N`:
1. **Necessity**: If ANY arbitrary operator `Q : RingOp n N` of literal exact range `k`
   (`HasExactRingRange n N k Q`, `3 ≤ k`, `2 * (k + 1) ≤ N`) commutes with `ringHam n N h`,
   then `InFiveFamiliesOp n h`.
2. **Sufficiency**: If `InFiveFamiliesOp n h`, then there exists an explicit hierarchy
   `Q : ℕ → RingOp n N` of conserved charges (`Q m` of literal exact range `m + 2` for
   `2 * (m + 2) ≤ N`, commuting with `ringHam n N h` for `2 * (m + 4) < N`, and mutually
   commuting for `2 * (m₁ + m₂ + 4) < N`). -/
theorem corollary2_physical_ring_operator (n N : ℕ) [NeZero N] (hn : 1 ≤ n)
    (h : Matrix (Site2 n) (Site2 n) ℂ)
    (hherm : hᴴ = h) (hinv : IsSU2Invariant2 n h)
    (hnc : ¬ ∃ c : ℂ, h = c • (1 : Matrix (Site2 n) (Site2 n) ℂ)) :
    ((∃ (k : ℕ) (Q : RingOp n N),
        3 ≤ k ∧ 2 * (k + 1) ≤ N ∧ HasExactRingRange n N k Q ∧
        comm (ringHam n N h) Q = 0) →
      InFiveFamiliesOp n h) ∧
    (InFiveFamiliesOp n h →
      ∃ Q : ℕ → RingOp n N,
        (∀ m, 2 * (m + 2) ≤ N → HasExactRingRange n N (m + 2) (Q m)) ∧
        (∀ m, 2 * (m + 4) < N → comm (ringHam n N h) (Q m) = 0) ∧
        (∀ m₁ m₂, 2 * (m₁ + m₂ + 4) < N → comm (Q m₁) (Q m₂) = 0)) := by
  rcases (su2_invariant2_hermitian_spectral_decomp n h hherm hinv).exists with ⟨lam, rfl⟩
  have hnc_spec : NonconstantSpec lam := (not_scalar_iff_nonconstantSpec n lam).mp hnc
  rw [inFiveFamiliesOp_iff]
  constructor
  · rintro ⟨k, Q, hk, hN, ⟨⟨O, rfl⟩, hnot_prev⟩, hcomm⟩
    rcases ring_canonical_decomp k (by omega) O with ⟨c, q, hq_tr, hQ_eq⟩
    have htop : ∃ j₀ : ZMod N, q j₀ k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hnot_prev
      have hQ_red : (∑ j : ZMod N, embedRing j (O j)) =
          c • (1 : RingOp n N) + ∑ r ∈ Finset.Icc 1 (k - 1), ∑ j : ZMod N, embedRing j (q j r) := by
        rw [hQ_eq]
        have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp; omega)]
        have hzero : (∑ j : ZMod N, embedRing j (q j k)) = 0 := by
          apply Finset.sum_eq_zero; intro j _; rw [hall j, embedRing_zero]
        rw [hzero, zero_add]
      rw [hQ_red]
      exact hasRingRange_of_canonical (by omega) c q
    have hcomm' : comm (ringHam n N (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j))
        (∑ r ∈ Finset.Icc 1 k, ∑ j : ZMod N, embedRing j (q j r)) = 0 := by
      rw [hQ_eq] at hcomm
      have hc0 : comm (ringHam n N (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j))
          (c • (1 : RingOp n N)) = 0 := by
        simp [comm]
      simpa only [comm, mul_add, add_mul, add_sub_add_comm, show _ - _ = (0 : RingOp n N) from hc0,
        zero_add] using hcomm
    exact ring_conserved_charge_implies_inFiveFamilies n N k hn hk hN lam hnc_spec q hq_tr htop hcomm'
  · intro hfam
    have hboost := hokkyo_corollary2_physical n N hn lam hnc_spec hfam
    have hinf := hokkyo_theorem1_physical n hn lam hnc_spec hfam
    refine ⟨fun m => toRing N (physBoostQ n lam m) (m + 2), ?_, hboost.2.1, hboost.2.2⟩
    intro m hmN
    dsimp only
    constructor
    · have h0 : toRing N (physBoostQ n lam m) (m + 2) =
          (0 : ℂ) • (1 : RingOp n N) +
          ∑ r ∈ Finset.Icc 1 (m + 2), ∑ j : ZMod N, embedRing j ((physBoostQ n lam m).blk 0 r) := by
        simp only [zero_smul, zero_add, toRing]
      rw [h0]
      exact hasRingRange_of_canonical (by omega) 0 (fun _ r => (physBoostQ n lam m).blk 0 r)
    · rintro ⟨O', hO'⟩
      rcases ring_canonical_decomp (m + 1) (by omega) O' with ⟨c, q', hq'_tr, hdecomp⟩
      have hEq : toRing N (physBoostQ n lam m) (m + 2) =
          c • (1 : RingOp n N) +
          ∑ r ∈ Finset.Icc 1 (m + 2), ∑ j : ZMod N,
            embedRing j (if hr : r ≤ m + 1 then q' j r else 0) := by
        rw [hO', hdecomp]
        have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have htop0 : (∑ j : ZMod N, embedRing j (if hr : m + 2 ≤ m + 1 then q' j (m + 2) else 0)) = 0 := by
          simp [embedRing_zero]
        rw [htop0, zero_add]
        congr 1
        apply Finset.sum_congr rfl; intro r hr
        have hrm : r ≤ m + 1 := (Finset.mem_Icc.mp hr).2
        apply Finset.sum_congr rfl; intro j _; simp only [hrm, ↓reduceDIte]
      have hproj := congrArg (fun M => projExactBlock (m + 2)
        (extractRing (n := n) (N := N) (0 : ZMod N) (m + 2) (by omega) M)) hEq
      have hLHS : projExactBlock (m + 2)
          (extractRing (n := n) (N := N) (0 : ZMod N) (m + 2) (by omega)
            (toRing N (physBoostQ n lam m) (m + 2))) =
          (physBoostQ n lam m).blk 0 (m + 2) := by
        unfold toRing
        rw [projExactBlock_extractRing_sum_general hmN (by omega)
          (fun _ r => (physBoostQ n lam m).blk 0 r) (0 : ZMod N)]
        exact projExactBlock_eq_self (m + 2) _ ((physBoostQ n lam m).exact 0 (m + 2))
      have hRHS : projExactBlock (m + 2)
          (extractRing (n := n) (N := N) (0 : ZMod N) (m + 2) (by omega)
            (c • (1 : RingOp n N) +
              ∑ r ∈ Finset.Icc 1 (m + 2), ∑ j : ZMod N,
                embedRing j (if hr : r ≤ m + 1 then q' j r else 0))) = 0 := by
        rw [extractRing_add, projExactBlock_add, extractRing_smul_op, projExactBlock_smul,
          projExactBlock_extractRing_one (by omega) (by omega), smul_zero, zero_add,
          projExactBlock_extractRing_sum_general hmN (by omega)]
        simp [projExactBlock_zero]
      rw [hLHS, hRHS] at hproj
      exact (hinf.2.2.1 m) hproj

/-! ### Part 3: Operator-Level Corollary 2 on the Infinite Chain `ℤ` -/

/-- Exact range `k` for an infinite-chain local operator `Q : InfOp n`. -/
def InfOp.HasExactRange {n : ℕ} (Q : InfOp n) (k : ℕ) : Prop :=
  Q.HasRange k ∧ ¬ Q.HasRange (k - 1)

/-- Infinite-chain nearest-neighbour Hamiltonian `H = ∑_{i ∈ ℤ} h_{i, i+1}` built directly from
a Hermitian `SU(2)`-invariant two-site density `h` (after subtracting its scalar trace). -/
noncomputable def infHamOfOp (n : ℕ) (h : Matrix (Site2 n) (Site2 n) ℂ)
    (hherm : hᴴ = h) (hinv : IsSU2Invariant2 n h) : InfOp n :=
  physInfH n (Classical.choose (su2_invariant2_hermitian_spectral_decomp n h hherm hinv).exists)

/-- **Operator-Level & Exact-Range Corollary 2 on the Infinite Chain `ℤ`**:
For every spin `S = n/2` (`n ≥ 1`) and every nonconstant Hermitian `SU(2)`-invariant two-site
density `h`:
1. **Necessity**: Existence of ANY finite-range `Q : InfOp n` of exact range `k ≥ 3`
   (arbitrary site dependence) commuting with `infHamOfOp n h hherm hinv` implies `InFiveFamiliesOp n h`.
2. **Sufficiency**: `InFiveFamiliesOp n h` implies an infinite hierarchy `Q : ℕ → InfOp n`
   of translation-invariant, exact-range `(m + 2)`, conserved, mutually commuting charges on `ℤ`. -/
theorem corollary2_physical_infinite_operator (n : ℕ) (hn : 1 ≤ n)
    (h : Matrix (Site2 n) (Site2 n) ℂ)
    (hherm : hᴴ = h) (hinv : IsSU2Invariant2 n h)
    (hnc : ¬ ∃ c : ℂ, h = c • (1 : Matrix (Site2 n) (Site2 n) ℂ)) :
    ((∃ (k : ℕ) (Q : InfOp n),
        3 ≤ k ∧ Q.HasExactRange k ∧ infComm (infHamOfOp n h hherm hinv) Q = 0) →
      InFiveFamiliesOp n h) ∧
    (InFiveFamiliesOp n h →
      ∃ Q : ℕ → InfOp n,
        (∀ m, IsTransInv (Q m)) ∧
        (∀ m, (Q m).HasExactRange (m + 2)) ∧
        (∀ m, infComm (infHamOfOp n h hherm hinv) (Q m) = 0) ∧
        (∀ m₁ m₂, infComm (Q m₁) (Q m₂) = 0)) := by
  set lam := Classical.choose (su2_invariant2_hermitian_spectral_decomp n h hherm hinv).exists
  have hlam : h = ∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j :=
    Classical.choose_spec (su2_invariant2_hermitian_spectral_decomp n h hherm hinv).exists
  have hnc_spec : NonconstantSpec lam := (not_scalar_iff_nonconstantSpec n lam).mp (hlam ▸ hnc)
  have hinf_eq : infHamOfOp n h hherm hinv = physInfH n lam := rfl
  rw [hinf_eq]
  constructor
  · rintro ⟨k, Q, hk, ⟨hRk, hnotprev⟩, hcomm⟩
    have htop : ∃ i₀ : ℤ, Q.blk i₀ k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hnotprev
      intro i r hr
      by_cases hrk : r = k
      · subst hrk; exact hall i
      · exact hRk i r (by omega)
    rw [hlam, inFiveFamiliesOp_iff]
    exact infinite_conserved_charge_implies_inFiveFamilies n k hn hk lam hnc_spec Q hRk htop hcomm
  · intro hfam
    rw [hlam, inFiveFamiliesOp_iff] at hfam
    have hth := hokkyo_theorem1_physical n hn lam hnc_spec hfam
    refine ⟨physBoostQ n lam, hth.1, fun m => ⟨hth.2.1 m, ?_⟩, hth.2.2.2.1, hth.2.2.2.2⟩
    intro hprev
    exact (hth.2.2.1 m) (hprev 0 (m + 2) (by omega))

end AllSpin
