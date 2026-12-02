import AllSpin.Basic
import AllSpin.Racah
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic

/-!
# AllSpin.BlockAlgebra

Sections 2.2, 3.1, and 3.2 of *All-spin classification of isotropic nearest-neighbour integrable chains*
(lines 80-87, 109-187):

- Block Reshetikhin equation `BlockRC F a e` (`𝒟(A, B) = F L F - L` for `A = diag a`, `B = F A F`, `L = diag e`).
- Outer-product algebra (`outer u v`) and linear independence of outer products (line 131).
- Section 2.2: Auxiliary uniqueness `aux_unique` (lines 109-114).
- Section 3.1: Lemma 1 (`first_nonzero_channel_impossible`, lines 119-149) and rank-one identity `e_k = -2 x^3 t^2`.
- Section 3.2: Lemma 2 (`reflection_identity`, lines 154-175), 3x3 reflection characterization,
  initial bifurcation (`a_2 = 0` or `a_2 = (2n-1)/(n-1)`, lines 177-187), and the `n = 4, J = 1`
  reflection obstruction (line 327).
-/

noncomputable section

namespace AllSpin

open Matrix

/-- A real symmetric involution matrix: `Fᵀ = F` and `F * F = 1`. -/
structure SymmInvolution (d : ℕ) where
  mat : Matrix (Fin d) (Fin d) ℝ
  symm : matᵀ = mat
  sq : mat * mat = 1

/-- Adjoint property for real matrices: `⟨M x, y⟩ = ⟨x, Mᵀ y⟩`. -/
theorem dotProduct_mulVec_left {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) :
    dotProduct (M *ᵥ x) y = dotProduct x (Mᵀ *ᵥ y) := by
  simp only [dotProduct, mulVec, transpose_apply]
  calc
    ∑ i : Fin d, (∑ j : Fin d, M i j * x j) * y i
        = ∑ i : Fin d, ∑ j : Fin d, M i j * x j * y i := by
            apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]
    _ = ∑ j : Fin d, ∑ i : Fin d, M i j * x j * y i := Finset.sum_comm
    _ = ∑ j : Fin d, x j * ∑ i : Fin d, M i j * y i := by
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring

theorem SymmInvolution.dot_mulVec_left {d : ℕ} (F : SymmInvolution d) (x y : Fin d → ℝ) :
    dotProduct (F.mat *ᵥ x) y = dotProduct x (F.mat *ᵥ y) := by
  rw [dotProduct_mulVec_left, F.symm]

theorem SymmInvolution.dot_mulVec_both {d : ℕ} (F : SymmInvolution d) (x y : Fin d → ℝ) :
    dotProduct (F.mat *ᵥ x) (F.mat *ᵥ y) = dotProduct x y := by
  rw [F.dot_mulVec_left, mulVec_mulVec, F.sq, one_mulVec]

/-- The block Reshetikhin equation (eq. (3), line 82):
`𝒟(A, B) = F L F - L`, where `A = diagonal a`, `B = F A F`, `L = diagonal e`. -/
def BlockRC {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (a e : Fin d → ℝ) : Prop :=
  let A := diagonal a
  let B := F * A * F
  let L := diagonal e
  reshetikhinD A B = F * L * F - L

/-- Outer product `|u⟩⟨v|` as a `d × d` real matrix. -/
def outer {d : ℕ} (u v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => u i * v j

@[simp] theorem outer_apply {d : ℕ} (u v : Fin d → ℝ) (i j : Fin d) :
    outer u v i j = u i * v j := rfl

theorem outer_mul_outer {d : ℕ} (u v w z : Fin d → ℝ) :
    outer u v * outer w z = (dotProduct v w) • outer u z := by
  ext i j
  simp only [mul_apply, outer_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  calc
    ∑ k : Fin d, (u i * v k) * (w k * z j)
        = ∑ k : Fin d, (v k * w k) * (u i * z j) := by
            apply Finset.sum_congr rfl; intro k _; ring
    _ = (∑ k : Fin d, v k * w k) * (u i * z j) := (Finset.sum_mul _ _ _).symm

theorem mul_outer {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    M * outer u v = outer (M *ᵥ u) v := by
  ext i j
  simp only [mul_apply, outer_apply, mulVec, dotProduct]
  calc
    ∑ k : Fin d, M i k * (u k * v j)
        = ∑ k : Fin d, (M i k * u k) * v j := by
            apply Finset.sum_congr rfl; intro k _; ring
    _ = (∑ k : Fin d, M i k * u k) * v j := (Finset.sum_mul _ _ _).symm

theorem outer_mul {d : ℕ} (u v : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    outer u v * M = outer u (Mᵀ *ᵥ v) := by
  ext i j
  simp only [mul_apply, outer_apply, mulVec, dotProduct, transpose_apply]
  calc
    ∑ k : Fin d, (u i * v k) * M k j
        = ∑ k : Fin d, u i * (M k j * v k) := by
            apply Finset.sum_congr rfl; intro k _; ring
    _ = u i * ∑ k : Fin d, M k j * v k := (Finset.mul_sum _ _ _).symm

theorem outer_mulVec {d : ℕ} (u v x : Fin d → ℝ) :
    outer u v *ᵥ x = (dotProduct v x) • u := by
  ext i
  simp only [mulVec, outer_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ j : Fin d, u i * v j * x j = ∑ j : Fin d, u i * (v j * x j) := by
      apply Finset.sum_congr rfl; intro j _; ring
    _ = u i * ∑ j : Fin d, v j * x j := (Finset.mul_sum _ _ _).symm
    _ = (∑ j : Fin d, v j * x j) * u i := mul_comm _ _

theorem outer_transpose {d : ℕ} (u v : Fin d → ℝ) : (outer u v)ᵀ = outer v u := by
  ext i j; simp [outer_apply, mul_comm]

theorem outer_add_left {d : ℕ} (u₁ u₂ v : Fin d → ℝ) :
    outer (u₁ + u₂) v = outer u₁ v + outer u₂ v := by
  ext i j; simp [outer_apply, add_mul]

theorem outer_add_right {d : ℕ} (u v₁ v₂ : Fin d → ℝ) :
    outer u (v₁ + v₂) = outer u v₁ + outer u v₂ := by
  ext i j; simp [outer_apply, mul_add]

theorem outer_smul_left {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    outer (c • u) v = c • outer u v := by
  ext i j; simp [outer_apply]; ring

theorem outer_smul_right {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    outer u (c • v) = c • outer u v := by
  ext i j; simp [outer_apply]; ring

/-- Standard basis vector `e_k` in `Fin d → ℝ`. -/
def stdBasis {d : ℕ} (k : Fin d) : Fin d → ℝ := Pi.single k 1

@[simp] theorem stdBasis_apply {d : ℕ} (k i : Fin d) :
    stdBasis k i = if i = k then 1 else 0 := by
  simp [stdBasis, Pi.single_apply]

theorem dotProduct_stdBasis_left {d : ℕ} (k : Fin d) (v : Fin d → ℝ) :
    dotProduct (stdBasis k) v = v k := by
  simp [dotProduct, stdBasis, Pi.single_apply]

theorem dotProduct_stdBasis_right {d : ℕ} (v : Fin d → ℝ) (k : Fin d) :
    dotProduct v (stdBasis k) = v k := by
  simp [dotProduct, stdBasis, Pi.single_apply]

theorem diagonal_eq_sum_outer {d : ℕ} (a : Fin d → ℝ) :
    diagonal a = ∑ i : Fin d, a i • outer (stdBasis i) (stdBasis i) := by
  ext r c
  rw [Matrix.sum_apply, diagonal_apply]
  by_cases h : r = c
  · subst h
    simp only [↓reduceIte, Matrix.smul_apply, outer_apply, stdBasis_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hb
      have : ¬(r = b) := hb.symm
      simp [this]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  · simp only [h, ↓reduceIte, Matrix.smul_apply, outer_apply, stdBasis_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero]
    intro b _
    by_cases hrb : r = b
    · subst hrb; simp [Ne.symm h]
    · simp [hrb]

/-- Conjugating `outer u u` by a symmetric matrix `F` gives `outer (F *ᵥ u) (F *ᵥ u)`. -/
theorem symm_conj_outer {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (hF : Fᵀ = F) (u : Fin d → ℝ) :
    F * outer u u * F = outer (F *ᵥ u) (F *ᵥ u) := by
  rw [mul_outer, outer_mul, hF]

/-- Bilinear evaluation `xᵀ M y = dotProduct x (M *ᵥ y)` on an outer product. -/
theorem dotProduct_outer_mulVec {d : ℕ} (x u v y : Fin d → ℝ) :
    dotProduct x (outer u v *ᵥ y) = dotProduct x u * dotProduct v y := by
  rw [outer_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]

/-- Linear independence of outer products (line 131):
if `f : Fin l → (Fin d → ℝ)` is linearly independent, then a linear combination
`∑ p, ∑ q, M p q • outer (f p) (f q) = 0` forces `M p q = 0` for all `p, q`. -/
theorem outer_linear_indep {d l : ℕ} (f : Fin l → (Fin d → ℝ))
    (hf : LinearIndependent ℝ f) (M : Matrix (Fin l) (Fin l) ℝ)
    (hsum : ∑ p : Fin l, ∑ q : Fin l, M p q • outer (f p) (f q) = 0) :
    ∀ p q, M p q = 0 := by
  have hcol : ∀ p : Fin l, ∀ j : Fin d, ∑ q : Fin l, M p q * f q j = 0 := by
    intro p j
    have hvec : ∑ p' : Fin l, (∑ q : Fin l, M p' q * f q j) • f p' = 0 := by
      ext i
      have hij := congrFun (congrFun hsum i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, outer_apply, smul_eq_mul,
        Matrix.zero_apply] at hij
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      calc
        ∑ p' : Fin l, (∑ q : Fin l, M p' q * f q j) * f p' i
            = ∑ p' : Fin l, ∑ q : Fin l, M p' q * (f p' i * f q j) := by
                apply Finset.sum_congr rfl; intro p' _
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl; intro q _; ring
        _ = 0 := hij
    exact Fintype.linearIndependent_iff.mp hf (fun p' => ∑ q : Fin l, M p' q * f q j) hvec p
  intro p q
  have hrow : ∑ q' : Fin l, M p q' • f q' = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hcol p j
  exact Fintype.linearIndependent_iff.mp hf (fun q' => M p q') hrow q

/-! ## Section 2.2: Auxiliary uniqueness (lines 109-114) -/

/-- If `|F_{kk}| < 1` and `F` is a symmetric involution, then `outer (F *ᵥ u) (F *ᵥ u) ≠ outer u u`
for `u = stdBasis k`. -/
theorem outer_conj_ne_self_of_abs_diag_lt_one {d : ℕ} (F : SymmInvolution d) (k : Fin d)
    (hdiag : |F.mat k k| < 1) :
    outer (F.mat *ᵥ stdBasis k) (F.mat *ᵥ stdBasis k) ≠ outer (stdBasis k) (stdBasis k) := by
  intro heq
  have hkk := congrFun (congrFun heq k) k
  simp only [outer_apply, mulVec, dotProduct_stdBasis_right, stdBasis_apply, ↓reduceIte,
    mul_one] at hkk
  have h1 : (F.mat k k) ^ 2 = 1 := by nlinarith
  have h2 : |F.mat k k| = 1 := by
    have : |F.mat k k| ^ 2 = 1 := by rw [sq_abs]; exact h1
    nlinarith [abs_nonneg (F.mat k k)]
  linarith

/-- Section 2.2 (lines 109-114): Given `a` and `e₀, ..., e_{k-1}` on block `k` (`k ≥ 1`),
at most one value of `e_k` satisfies `BlockRC F a e`, provided `|F_{kk}| < 1`. -/
theorem aux_unique {k : ℕ} (F : SymmInvolution (k + 1))
    (hdiag : |F.mat ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩| < 1)
    (a e e' : Fin (k + 1) → ℝ)
    (hrc : BlockRC F.mat a e) (hrc' : BlockRC F.mat a e')
    (hpref : ∀ i : Fin (k + 1), i.val < k → e i = e' i) :
    e ⟨k, Nat.lt_succ_self k⟩ = e' ⟨k, Nat.lt_succ_self k⟩ := by
  unfold BlockRC at hrc hrc'
  dsimp only at hrc hrc'
  have hdiff : F.mat * (diagonal e - diagonal e') * F.mat - (diagonal e - diagonal e') = 0 := by
    have h1 : F.mat * diagonal e * F.mat - diagonal e = F.mat * diagonal e' * F.mat - diagonal e' :=
      hrc.symm.trans hrc'
    calc
      F.mat * (diagonal e - diagonal e') * F.mat - (diagonal e - diagonal e')
          = (F.mat * diagonal e * F.mat - diagonal e) -
            (F.mat * diagonal e' * F.mat - diagonal e') := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr h1
  set uk := stdBasis (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))
  set Δ := e ⟨k, Nat.lt_succ_self k⟩ - e' ⟨k, Nat.lt_succ_self k⟩
  have hdiag_diff : diagonal e - diagonal e' = Δ • outer uk uk := by
    ext r c
    simp only [Matrix.sub_apply, diagonal_apply, Matrix.smul_apply, outer_apply, uk,
      stdBasis_apply, smul_eq_mul]
    by_cases hrc_eq : r = c
    · subst hrc_eq
      simp only [↓reduceIte]
      by_cases hrk : r = ⟨k, Nat.lt_succ_self k⟩
      · subst hrk; simp [Δ]
      · have hlt : r.val < k := by
          have := r.isLt
          have hne : r.val ≠ k := fun h => hrk (Fin.ext h)
          omega
        simp [hrk, hpref r hlt]
    · simp only [hrc_eq, ↓reduceIte, sub_self]
      by_cases hrk : r = ⟨k, Nat.lt_succ_self k⟩
      · subst hrk; simp [Ne.symm hrc_eq]
      · simp [hrk]
  rw [hdiag_diff, mul_smul_comm, smul_mul_assoc, symm_conj_outer F.mat F.symm uk, ← smul_sub] at hdiff
  have hne := outer_conj_ne_self_of_abs_diag_lt_one F ⟨k, Nat.lt_succ_self k⟩ hdiag
  have hsub_ne : outer (F.mat *ᵥ uk) (F.mat *ᵥ uk) - outer uk uk ≠ 0 := sub_ne_zero.mpr hne
  have hΔ : Δ = 0 := by
    by_contra hΔ0
    rcases smul_eq_zero.mp hdiff with h | h
    · exact hΔ0 h
    · exact hsub_ne h
  linarith

/-! ## Section 3.1: First nonzero channel (Lemma 1, lines 119-149) -/

/-- Rank-one computation (lines 123-126):
For `A = x • outer u u`, `B = x • outer v v` with `‖u‖ = ‖v‖ = 1` and `⟨u, v⟩ = t`,
`𝒟(A, B) = (2 * x^3 * t^2) • (outer u u - outer v v)`. -/
theorem reshetikhinD_rank_one {d : ℕ} (u v : Fin d → ℝ) (x t : ℝ)
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) (huv : dotProduct u v = t) :
    reshetikhinD (x • outer u u) (x • outer v v) =
      (2 * x ^ 3 * t ^ 2) • (outer u u - outer v v) := by
  have hvu : dotProduct v u = t := by rw [dotProduct_comm, huv]
  rw [reshetikhinD_expand]
  have hA2 : (x • outer u u) ^ 2 = (x ^ 2) • outer u u := by
    rw [sq, smul_mul_smul_comm, outer_mul_outer, hu, one_smul, sq]
  have hB2 : (x • outer v v) ^ 2 = (x ^ 2) • outer v v := by
    rw [sq, smul_mul_smul_comm, outer_mul_outer, hv, one_smul, sq]
  have hAB : (x • outer u u) * (x • outer v v) = (x ^ 2 * t) • outer u v := by
    rw [smul_mul_smul_comm, outer_mul_outer, huv, smul_smul]; ring_nf
  have hBA : (x • outer v v) * (x • outer u u) = (x ^ 2 * t) • outer v u := by
    rw [smul_mul_smul_comm, outer_mul_outer, hvu, smul_smul]; ring_nf
  have hABA : (x • outer u u) * (x • outer v v) * (x • outer u u) = (x ^ 3 * t ^ 2) • outer u u := by
    rw [hAB, smul_mul_smul_comm, outer_mul_outer, hvu, smul_smul]; ring_nf
  have hBAB : (x • outer v v) * (x • outer u u) * (x • outer v v) = (x ^ 3 * t ^ 2) • outer v v := by
    rw [hBA, smul_mul_smul_comm, outer_mul_outer, huv, smul_smul]; ring_nf
  have hBA2 : (x • outer v v) * (x • outer u u) ^ 2 = (x ^ 3 * t) • outer v u := by
    rw [hA2, smul_mul_smul_comm, outer_mul_outer, hvu, smul_smul]; ring_nf
  have hA2B : (x • outer u u) ^ 2 * (x • outer v v) = (x ^ 3 * t) • outer u v := by
    rw [hA2, smul_mul_smul_comm, outer_mul_outer, huv, smul_smul]; ring_nf
  have hAB2 : (x • outer u u) * (x • outer v v) ^ 2 = (x ^ 3 * t) • outer u v := by
    rw [hB2, smul_mul_smul_comm, outer_mul_outer, huv, smul_smul]; ring_nf
  have hB2A : (x • outer v v) ^ 2 * (x • outer u u) = (x ^ 3 * t) • outer v u := by
    rw [hB2, smul_mul_smul_comm, outer_mul_outer, hvu, smul_smul]; ring_nf
  rw [hABA, hBAB, hBA2, hA2B, hAB2, hB2A]
  ext i j
  simp only [two_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Rank-one `e_k` determination (line 125):
In block `k ≥ 1`, if `a_i = 0` and `e_i = 0` for `i < k`, and `|F_{kk}| < 1`, then
`BlockRC F a e` implies `e_k = -2 * a_k^3 * F_{kk}^2`. -/
theorem rank_one_ek {k : ℕ} (F : SymmInvolution (k + 1))
    (hdiag : |F.mat ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩| < 1)
    (a e : Fin (k + 1) → ℝ)
    (ha : ∀ i : Fin (k + 1), i.val < k → a i = 0)
    (he : ∀ i : Fin (k + 1), i.val < k → e i = 0)
    (hrc : BlockRC F.mat a e) :
    e ⟨k, Nat.lt_succ_self k⟩ =
      -2 * (a ⟨k, Nat.lt_succ_self k⟩) ^ 3 *
        (F.mat ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩) ^ 2 := by
  set uk := stdBasis (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))
  set vk := F.mat *ᵥ uk
  set x := a ⟨k, Nat.lt_succ_self k⟩
  set t := F.mat ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩
  have hu : dotProduct uk uk = 1 := by simp [uk, dotProduct_stdBasis_left]
  have hv : dotProduct vk vk = 1 := by rw [F.dot_mulVec_both, hu]
  have huv : dotProduct uk vk = t := by
    simp [uk, vk, t, dotProduct_stdBasis_left, mulVec, dotProduct_stdBasis_right]
  have hA : diagonal a = x • outer uk uk := by
    rw [diagonal_eq_sum_outer]
    rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_self k⟩]
    · intro b _ hb
      have hlt : b.val < k := by
        have := b.isLt; have : b.val ≠ k := fun h => hb (Fin.ext h); omega
      rw [ha b hlt, zero_smul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hL : diagonal e = (e ⟨k, Nat.lt_succ_self k⟩) • outer uk uk := by
    rw [diagonal_eq_sum_outer]
    rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_self k⟩]
    · intro b _ hb
      have hlt : b.val < k := by
        have := b.isLt; have : b.val ≠ k := fun h => hb (Fin.ext h); omega
      rw [he b hlt, zero_smul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  unfold BlockRC at hrc
  dsimp only at hrc
  simp only [hA, hL, mul_smul_comm, smul_mul_assoc, symm_conj_outer F.mat F.symm uk] at hrc
  rw [reshetikhinD_rank_one uk vk x t hu hv huv] at hrc
  have hdiff : (e ⟨k, Nat.lt_succ_self k⟩ + 2 * x ^ 3 * t ^ 2) • (outer vk vk - outer uk uk) = 0 := by
    ext i j
    have hij := congrFun (congrFun hrc i) j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
    linarith
  have hne : outer vk vk - outer uk uk ≠ 0 :=
    sub_ne_zero.mpr (outer_conj_ne_self_of_abs_diag_lt_one F ⟨k, Nat.lt_succ_self k⟩ hdiag)
  rcases smul_eq_zero.mp hdiff with h | h
  · linarith
  · exact (hne h).elim

/-- Two-projector expansion in block `k + 1` (lines 129-147):
Given `u, w` orthonormal unit vectors, `v = F *ᵥ u`, `z = F *ᵥ w` with `u, w, v, z` linearly independent,
and `A = x |u⟩⟨u| + y |w⟩⟨w|`, `B = x |v⟩⟨v| + y |z⟩⟨z|`, `L = e_k |u⟩⟨u| + e_{k+1} |w⟩⟨w|`,
if `x ≠ 0`, `C_{12} = ⟨u, z⟩ ≠ 0`, `q = ⟨u, v⟩`, `r = ⟨w, z⟩`, `q^2 ≠ t^2`, `q + r ≠ 0`,
and `e_k = -2 * x^3 * t^2`, then `𝒟(A, B) = F L F - L` is impossible. -/
theorem two_projector_contradiction {d : ℕ} (F : SymmInvolution d)
    (u w : Fin d → ℝ)
    (hu : dotProduct u u = 1) (hw : dotProduct w w = 1) (huw : dotProduct u w = 0)
    (x y t ek ek1 : ℝ) (hx : x ≠ 0)
    (hek : ek = -2 * x ^ 3 * t ^ 2)
    (hind : LinearIndependent ℝ ![u, w, F.mat *ᵥ u, F.mat *ᵥ w])
    (hC12 : dotProduct u (F.mat *ᵥ w) ≠ 0)
    (hqt : (dotProduct u (F.mat *ᵥ u)) ^ 2 ≠ t ^ 2)
    (hqr : dotProduct u (F.mat *ᵥ u) + dotProduct w (F.mat *ᵥ w) ≠ 0)
    (hrc : reshetikhinD (x • outer u u + y • outer w w)
            (x • outer (F.mat *ᵥ u) (F.mat *ᵥ u) + y • outer (F.mat *ᵥ w) (F.mat *ᵥ w)) =
          (ek • outer (F.mat *ᵥ u) (F.mat *ᵥ u) + ek1 • outer (F.mat *ᵥ w) (F.mat *ᵥ w)) -
            (ek • outer u u + ek1 • outer w w)) :
    False := by
  set v := F.mat *ᵥ u
  set z := F.mat *ᵥ w
  set q := dotProduct u v
  set r := dotProduct w z
  set c := dotProduct u z
  have hwu : dotProduct w u = 0 := by rw [dotProduct_comm, huw]
  have huv : dotProduct u v = q := rfl
  have hvu : dotProduct v u = q := by rw [dotProduct_comm]
  have hwz : dotProduct w z = r := rfl
  have hzw : dotProduct z w = r := by rw [dotProduct_comm]
  have huz : dotProduct u z = c := rfl
  have hzu : dotProduct z u = c := by rw [dotProduct_comm]
  have hwv : dotProduct w v = c := by
    change dotProduct w (F.mat *ᵥ u) = dotProduct u (F.mat *ᵥ w)
    rw [dotProduct_comm, F.dot_mulVec_left, dotProduct_comm]
  have hvw : dotProduct v w = c := by rw [dotProduct_comm, hwv]
  have hvv : dotProduct v v = 1 := by rw [F.dot_mulVec_both, hu]
  have hzz : dotProduct z z = 1 := by rw [F.dot_mulVec_both, hw]
  have hvz : dotProduct v z = 0 := by rw [F.dot_mulVec_both, huw]
  have hzv : dotProduct z v = 0 := by rw [dotProduct_comm, hvz]
  set f : Fin 4 → (Fin d → ℝ) := ![u, w, v, z]
  set A := x • outer u u + y • outer w w
  set B := x • outer v v + y • outer z z
  have hA2 : A ^ 2 = (x ^ 2) • outer u u + (y ^ 2) • outer w w := by
    rw [sq]
    simp only [A, add_mul, mul_add, smul_mul_smul_comm, outer_mul_outer, hu, hw, huw, hwu,
      one_smul, zero_smul, smul_zero, add_zero, zero_add, sq]
  have hB2 : B ^ 2 = (x ^ 2) • outer v v + (y ^ 2) • outer z z := by
    rw [sq]
    simp only [B, add_mul, mul_add, smul_mul_smul_comm, outer_mul_outer, hvv, hzz, hvz, hzv,
      one_smul, zero_smul, smul_zero, add_zero, zero_add, sq]
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
    ![2 * x ^ 3 * q ^ 2 + 2 * x ^ 2 * y * c ^ 2 + ek,
      2 * x ^ 2 * y * c * q + 2 * x * y ^ 2 * c * r,
      0,
      x * y * (y - x) * c],
    ![2 * x ^ 2 * y * c * q + 2 * x * y ^ 2 * c * r,
      2 * x * y ^ 2 * c ^ 2 + 2 * y ^ 3 * r ^ 2 + ek1,
      x * y * (x - y) * c,
      0],
    ![0,
      x * y * (x - y) * c,
      -(2 * x ^ 3 * q ^ 2 + 2 * x ^ 2 * y * c ^ 2 + ek),
      -(2 * x ^ 2 * y * c * q + 2 * x * y ^ 2 * c * r)],
    ![x * y * (y - x) * c,
      0,
      -(2 * x ^ 2 * y * c * q + 2 * x * y ^ 2 * c * r),
      -(2 * x * y ^ 2 * c ^ 2 + 2 * y ^ 3 * r ^ 2 + ek1)]
  ]
  have hMsum : ∑ p : Fin 4, ∑ q' : Fin 4, M p q' • outer (f p) (f q') = 0 := by
    have hD : reshetikhinD A B -
        ((ek • outer v v + ek1 • outer z z) - (ek • outer u u + ek1 • outer w w)) = 0 :=
      sub_eq_zero.mpr hrc
    rw [← hD, reshetikhinD_expand, hA2, hB2]
    have hAB : A * B = (x ^ 2 * q) • outer u v + (x * y * c) • outer u z +
        (x * y * c) • outer w v + (y ^ 2 * r) • outer w z := by
      simp only [A, B, add_mul, mul_add, smul_mul_smul_comm, outer_mul_outer, huv, hwv, huz, hwz]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, outer_apply, smul_eq_mul]; ring
    have hBA : B * A = (x ^ 2 * q) • outer v u + (x * y * c) • outer v w +
        (x * y * c) • outer z u + (y ^ 2 * r) • outer z w := by
      simp only [A, B, add_mul, mul_add, smul_mul_smul_comm, outer_mul_outer, hvu, hvw, hzu, hzw]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, outer_apply, smul_eq_mul]; ring
    have hABA : A * B * A =
        (x ^ 3 * q ^ 2 + x ^ 2 * y * c ^ 2) • outer u u +
        (x ^ 2 * y * c * q + x * y ^ 2 * c * r) • outer u w +
        (x ^ 2 * y * c * q + x * y ^ 2 * c * r) • outer w u +
        (x * y ^ 2 * c ^ 2 + y ^ 3 * r ^ 2) • outer w w := by
      rw [hAB]
      simp only [A, add_mul, mul_add, smul_mul_smul_comm, outer_mul_outer, hvu, hvw, hzu, hzw]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, outer_apply, smul_eq_mul]; ring
    have hBAB : B * A * B =
        (x ^ 3 * q ^ 2 + x ^ 2 * y * c ^ 2) • outer v v +
        (x ^ 2 * y * c * q + x * y ^ 2 * c * r) • outer v z +
        (x ^ 2 * y * c * q + x * y ^ 2 * c * r) • outer z v +
        (x * y ^ 2 * c ^ 2 + y ^ 3 * r ^ 2) • outer z z := by
      rw [hBA]
      simp only [B, add_mul, mul_add, smul_mul_smul_comm, outer_mul_outer, huv, hwv, huz, hwz]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, outer_apply, smul_eq_mul]; ring
    have hBA2 : B * ((x ^ 2) • outer u u + (y ^ 2) • outer w w) =
        (x ^ 3 * q) • outer v u + (x * y ^ 2 * c) • outer v w +
        (x ^ 2 * y * c) • outer z u + (y ^ 3 * r) • outer z w := by
      simp only [B, add_mul, mul_add, smul_mul_smul_comm, outer_mul_outer, hvu, hvw, hzu, hzw]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, outer_apply, smul_eq_mul]; ring
    have hA2B : ((x ^ 2) • outer u u + (y ^ 2) • outer w w) * B =
        (x ^ 3 * q) • outer u v + (x ^ 2 * y * c) • outer u z +
        (x * y ^ 2 * c) • outer w v + (y ^ 3 * r) • outer w z := by
      simp only [B, add_mul, mul_add, smul_mul_smul_comm, outer_mul_outer, huv, hwv, huz, hwz]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, outer_apply, smul_eq_mul]; ring
    have hAB2 : A * ((x ^ 2) • outer v v + (y ^ 2) • outer z z) =
        (x ^ 3 * q) • outer u v + (x * y ^ 2 * c) • outer u z +
        (x ^ 2 * y * c) • outer w v + (y ^ 3 * r) • outer w z := by
      simp only [A, add_mul, mul_add, smul_mul_smul_comm, outer_mul_outer, huv, hwv, huz, hwz]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, outer_apply, smul_eq_mul]; ring
    have hB2A : ((x ^ 2) • outer v v + (y ^ 2) • outer z z) * A =
        (x ^ 3 * q) • outer v u + (x ^ 2 * y * c) • outer v w +
        (x * y ^ 2 * c) • outer z u + (y ^ 3 * r) • outer z w := by
      simp only [A, add_mul, mul_add, smul_mul_smul_comm, outer_mul_outer, hvu, hvw, hzu, hzw]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, outer_apply, smul_eq_mul]; ring
    rw [hABA, hBAB, hBA2, hA2B, hAB2, hB2A]
    ext i j
    simp only [Fin.sum_univ_four, M, f, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, two_mul, outer_apply, smul_eq_mul]
    ring
  have hM0 := outer_linear_indep f hind M hMsum
  have h03 : x * y * (y - x) * c = 0 := hM0 0 3
  have hy_cases : y = 0 ∨ y = x := by
    have h1 : x * y * (y - x) = 0 := (mul_eq_zero.mp h03).resolve_right hC12
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl ((mul_eq_zero.mp h2).resolve_left hx)
    · exact Or.inr (sub_eq_zero.mp h2)
  rcases hy_cases with hy0 | hyx
  · have h00 : 2 * x ^ 3 * q ^ 2 + 2 * x ^ 2 * y * c ^ 2 + ek = 0 := hM0 0 0
    rw [hy0, hek] at h00
    have hdiff : 2 * x ^ 3 * (q ^ 2 - t ^ 2) = 0 := by linarith
    have hx3 : 2 * x ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hx)
    exact hqt (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hx3))
  · have h01 : 2 * x ^ 2 * y * c * q + 2 * x * y ^ 2 * c * r = 0 := hM0 0 1
    rw [hyx] at h01
    have hprod : (2 * x ^ 3 * c) * (q + r) = 0 := by linarith
    have hne : 2 * x ^ 3 * c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hx)) hC12
    exact hqr ((mul_eq_zero.mp hprod).resolve_left hne)

/-- Linear independence of `u, w, F' u, F' w` in block `k + 1` for `2 ≤ k < n` (line 129),
proved directly from `recouplingF_next_two_row_det_ne_zero` on rows `0` and `1`. -/
theorem next_block_four_vecs_indep (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k < n) :
    let F' : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := Matrix.of (recouplingF n (k + 1))
    let u := stdBasis (⟨k, by omega⟩ : Fin (k + 2))
    let w := stdBasis (⟨k + 1, Nat.lt_succ_self _⟩ : Fin (k + 2))
    LinearIndependent ℝ ![u, w, F' *ᵥ u, F' *ᵥ w] := by
  intro F' u w
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hrow0 := congrFun hg ⟨0, by omega⟩
  have hrow1 := congrFun hg ⟨1, by omega⟩
  simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, u, w, stdBasis_apply, smul_eq_mul, mulVec,
    dotProduct_stdBasis_right, F', Matrix.of_apply] at hrow0 hrow1
  have hu0 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨k, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hw0 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨k + 1, Nat.lt_succ_self _⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hu1 : (⟨1, by omega⟩ : Fin (k + 2)) ≠ ⟨k, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hw1 : (⟨1, by omega⟩ : Fin (k + 2)) ≠ ⟨k + 1, Nat.lt_succ_self _⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  simp only [hu0, hw0, hu1, hw1, ↓reduceIte, mul_zero, zero_add] at hrow0 hrow1
  have hdet := recouplingF_next_two_row_det_ne_zero n k hkn ⟨0, by omega⟩ ⟨1, by omega⟩
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  dsimp only at hdet
  have hg2 : g 2 = 0 := by
    have hcomb : (recouplingF n (k + 1) ⟨0, by omega⟩ ⟨k, by omega⟩ *
        recouplingF n (k + 1) ⟨1, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩ -
      recouplingF n (k + 1) ⟨1, by omega⟩ ⟨k, by omega⟩ *
        recouplingF n (k + 1) ⟨0, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩) * g 2 = 0 := by
      calc _ = (g 2 * recouplingF n (k + 1) ⟨0, by omega⟩ ⟨k, by omega⟩ +
                g 3 * recouplingF n (k + 1) ⟨0, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩) *
                  recouplingF n (k + 1) ⟨1, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩ -
               (g 2 * recouplingF n (k + 1) ⟨1, by omega⟩ ⟨k, by omega⟩ +
                g 3 * recouplingF n (k + 1) ⟨1, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩) *
                  recouplingF n (k + 1) ⟨0, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩ := by ring
        _ = 0 := by rw [hrow0, hrow1]; ring
    exact (mul_eq_zero.mp hcomb).resolve_left hdet
  have hg3 : g 3 = 0 := by
    have hcomb : (recouplingF n (k + 1) ⟨0, by omega⟩ ⟨k, by omega⟩ *
        recouplingF n (k + 1) ⟨1, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩ -
      recouplingF n (k + 1) ⟨1, by omega⟩ ⟨k, by omega⟩ *
        recouplingF n (k + 1) ⟨0, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩) * g 3 = 0 := by
      calc _ = (g 2 * recouplingF n (k + 1) ⟨1, by omega⟩ ⟨k, by omega⟩ +
                g 3 * recouplingF n (k + 1) ⟨1, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩) *
                  recouplingF n (k + 1) ⟨0, by omega⟩ ⟨k, by omega⟩ -
               (g 2 * recouplingF n (k + 1) ⟨0, by omega⟩ ⟨k, by omega⟩ +
                g 3 * recouplingF n (k + 1) ⟨0, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩) *
                  recouplingF n (k + 1) ⟨1, by omega⟩ ⟨k, by omega⟩ := by ring
        _ = 0 := by rw [hrow0, hrow1]; ring
    exact (mul_eq_zero.mp hcomb).resolve_left hdet
  have hrowk := congrFun hg ⟨k, by omega⟩
  have hrowk1 := congrFun hg ⟨k + 1, Nat.lt_succ_self _⟩
  simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, hg2, hg3, zero_mul, add_zero, u, w, stdBasis_apply,
    smul_eq_mul] at hrowk hrowk1
  have hneq : (⟨k, by omega⟩ : Fin (k + 2)) ≠ ⟨k + 1, Nat.lt_succ_self _⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  simp only [↓reduceIte, hneq, hneq.symm, mul_one, mul_zero, add_zero, zero_add] at hrowk hrowk1
  intro i
  fin_cases i
  · exact hrowk
  · exact hrowk1
  · exact hg2
  · exact hg3

/-- **Lemma 1 (First nonzero channel, lines 119-147)**:
If `a_0 = 0`, `a_i = 0` for `i < k`, `a_k ≠ 0`, and `BlockRC` holds on blocks `k` and `k+1`
(with `e_i = 0` for `i < k`), then `k` cannot satisfy `2 ≤ k < n`. Thus `k = 1` or `k = n`. -/
theorem first_nonzero_channel_impossible (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k < n)
    (Fk : SymmInvolution (k + 1)) (Fk1 : SymmInvolution (k + 2))
    (hFk_eq : Fk.mat = Matrix.of (recouplingF n k))
    (hFk1_eq : Fk1.mat = Matrix.of (recouplingF n (k + 1)))
    (a e : Fin (n + 1) → ℝ)
    (ha_zero : ∀ i : Fin (n + 1), i.val < k → a i = 0)
    (ha_k : a ⟨k, by omega⟩ ≠ 0)
    (he_zero : ∀ i : Fin (n + 1), i.val < k → e i = 0)
    (hrc_k : BlockRC Fk.mat (fun i : Fin (k + 1) => a ⟨i.val, by omega⟩)
                            (fun i : Fin (k + 1) => e ⟨i.val, by omega⟩))
    (hrc_k1 : BlockRC Fk1.mat (fun i : Fin (k + 2) => a ⟨i.val, by omega⟩)
                              (fun i : Fin (k + 2) => e ⟨i.val, by omega⟩)) :
    False := by
  have ht_diag : Fk.mat ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩ = tVal n k := by
    rw [hFk_eq, Matrix.of_apply, recouplingF_kk n k (by omega)]
  have hdiag_lt : |Fk.mat ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩| < 1 := by
    rw [ht_diag]; exact abs_tVal_lt_one n k (by omega) (by omega)
  have hek : e ⟨k, by omega⟩ = -2 * (a ⟨k, by omega⟩) ^ 3 * (tVal n k) ^ 2 := by
    have h := rank_one_ek Fk hdiag_lt
      (fun i : Fin (k + 1) => a ⟨i.val, by omega⟩)
      (fun i : Fin (k + 1) => e ⟨i.val, by omega⟩)
      (fun i hi => ha_zero ⟨i.val, by omega⟩ hi)
      (fun i hi => he_zero ⟨i.val, by omega⟩ hi)
      hrc_k
    simpa only [ht_diag] using h
  set u := stdBasis (⟨k, by omega⟩ : Fin (k + 2))
  set w := stdBasis (⟨k + 1, Nat.lt_succ_self _⟩ : Fin (k + 2))
  have hu : dotProduct u u = 1 := by simp [u, dotProduct_stdBasis_left]
  have hw : dotProduct w w = 1 := by simp [w, dotProduct_stdBasis_left]
  have hneq_kw : (⟨k, by omega⟩ : Fin (k + 2)) ≠ ⟨k + 1, Nat.lt_succ_self _⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have huw : dotProduct u w = 0 := by
    simp [u, w, dotProduct_stdBasis_left, stdBasis_apply, hneq_kw]
  have hind : LinearIndependent ℝ ![u, w, Fk1.mat *ᵥ u, Fk1.mat *ᵥ w] := by
    rw [hFk1_eq]; exact next_block_four_vecs_indep n k hk2 hkn
  have hC12 : dotProduct u (Fk1.mat *ᵥ w) ≠ 0 := by
    rw [hFk1_eq]
    simp only [u, w, dotProduct_stdBasis_left, mulVec, dotProduct_stdBasis_right, Matrix.of_apply]
    exact recouplingF_last_col_ne_zero n (k + 1) (by omega) ⟨k, by omega⟩
  have hq_eq : dotProduct u (Fk1.mat *ᵥ u) = qVal n k := by
    rw [hFk1_eq]
    simp only [u, dotProduct_stdBasis_left, mulVec, dotProduct_stdBasis_right, Matrix.of_apply]
    exact recouplingF_next_kk n k hkn
  have hr_eq : dotProduct w (Fk1.mat *ᵥ w) = rVal n k := by
    rw [hFk1_eq]
    simp only [w, dotProduct_stdBasis_left, mulVec, dotProduct_stdBasis_right, Matrix.of_apply]
    exact recouplingF_next_k1k1 n k hkn
  have hqt : (dotProduct u (Fk1.mat *ᵥ u)) ^ 2 ≠ (tVal n k) ^ 2 := by
    rw [hq_eq]
    have hlt := q_div_t_lt_neg_one n k hk2 hkn
    have ht0 := tVal_ne_zero n k
    intro hsq
    have hrat_sq : (qVal n k / tVal n k) ^ 2 = 1 := by
      rw [div_pow, hsq, div_self (pow_ne_zero 2 ht0)]
    nlinarith
  have hqr : dotProduct u (Fk1.mat *ᵥ u) + dotProduct w (Fk1.mat *ᵥ w) ≠ 0 := by
    rw [hq_eq, hr_eq]; exact q_add_r_ne_zero n k hk2 hkn
  have hsplit : ∀ f : Fin (k + 2) → Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ,
      (∀ i : Fin (k + 2), i.val < k → f i = 0) →
      ∑ i : Fin (k + 2), f i = f ⟨k, by omega⟩ + f ⟨k + 1, Nat.lt_succ_self _⟩ := by
    intro f hf
    rw [← Finset.sum_subset (s₁ := {⟨k, by omega⟩, ⟨k + 1, Nat.lt_succ_self _⟩})
      (Finset.subset_univ _)]
    · rw [Finset.sum_pair hneq_kw]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      apply hf i
      have h1 : i.val ≠ k := fun h => hi.1 (Fin.ext h)
      have h2 : i.val ≠ k + 1 := fun h => hi.2 (Fin.ext h)
      have hlt := i.isLt
      omega
  have hA1 : diagonal (fun i : Fin (k + 2) => a ⟨i.val, by omega⟩) =
      a ⟨k, by omega⟩ • outer u u + a ⟨k + 1, by omega⟩ • outer w w := by
    rw [diagonal_eq_sum_outer]
    exact hsplit _ (fun i hi => by rw [ha_zero ⟨i.val, by omega⟩ hi, zero_smul])
  have hL1 : diagonal (fun i : Fin (k + 2) => e ⟨i.val, by omega⟩) =
      e ⟨k, by omega⟩ • outer u u + e ⟨k + 1, by omega⟩ • outer w w := by
    rw [diagonal_eq_sum_outer]
    exact hsplit _ (fun i hi => by rw [he_zero ⟨i.val, by omega⟩ hi, zero_smul])
  unfold BlockRC at hrc_k1
  dsimp only at hrc_k1
  rw [hA1, hL1] at hrc_k1
  have hconjA : Fk1.mat * (a ⟨k, by omega⟩ • outer u u + a ⟨k + 1, by omega⟩ • outer w w) * Fk1.mat =
      a ⟨k, by omega⟩ • outer (Fk1.mat *ᵥ u) (Fk1.mat *ᵥ u) +
      a ⟨k + 1, by omega⟩ • outer (Fk1.mat *ᵥ w) (Fk1.mat *ᵥ w) := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      symm_conj_outer Fk1.mat Fk1.symm u, symm_conj_outer Fk1.mat Fk1.symm w]
  have hconjL : Fk1.mat * (e ⟨k, by omega⟩ • outer u u + e ⟨k + 1, by omega⟩ • outer w w) * Fk1.mat =
      e ⟨k, by omega⟩ • outer (Fk1.mat *ᵥ u) (Fk1.mat *ᵥ u) +
      e ⟨k + 1, by omega⟩ • outer (Fk1.mat *ᵥ w) (Fk1.mat *ᵥ w) := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      symm_conj_outer Fk1.mat Fk1.symm u, symm_conj_outer Fk1.mat Fk1.symm w]
  rw [hconjA, hconjL] at hrc_k1
  exact two_projector_contradiction Fk1 u w hu hw huw
    (a ⟨k, by omega⟩) (a ⟨k + 1, by omega⟩) (tVal n k)
    (e ⟨k, by omega⟩) (e ⟨k + 1, by omega⟩) ha_k hek hind hC12 hqt hqr hrc_k1

/-! ## Section 3.2: Reflection identity & initial bifurcation (Lemma 2, lines 154-187) -/

/-- **Lemma 2 (Reflection identity, lines 154-175)**:
Suppose `F = 1 - 2 |w⟩⟨w|` for a real unit vector `w` with all coordinates nonzero,
and `BlockRC F a e` holds. Then with `p_i = w_i^2`, `μ = ∑ p_i a_i`, `v = ∑ p_i (a_i - μ)^2`,
`e_i - e_j = -2 * ((a_i - μ)^3 - (a_j - μ)^3 - v * (a_i - a_j))`. -/
theorem reflection_identity {d : ℕ} (w : Fin d → ℝ)
    (hw_unit : dotProduct w w = 1) (hw_nz : ∀ i, w i ≠ 0)
    (a e : Fin d → ℝ)
    (hrc : BlockRC (1 - (2 : ℝ) • outer w w) a e) :
    let p : Fin d → ℝ := fun i => (w i) ^ 2
    let μ : ℝ := ∑ i : Fin d, p i * a i
    let v : ℝ := ∑ i : Fin d, p i * (a i - μ) ^ 2
    ∀ i j : Fin d, e i - e j = -2 * ((a i - μ) ^ 3 - (a j - μ) ^ 3 - v * (a i - a j)) := by
  intro p μ v
  set F : Matrix (Fin d) (Fin d) ℝ := 1 - (2 : ℝ) • outer w w
  set T : Matrix (Fin d) (Fin d) ℝ := 1 - outer w w
  set A := diagonal a
  set B := F * A * F
  set L := diagonal e
  set M := diagonal (fun i => a i - μ)
  have hF_vec : ∀ x : Fin d → ℝ, F *ᵥ x = x - (2 * dotProduct w x) • w := by
    intro x
    simp only [F, sub_mulVec, one_mulVec, smul_mulVec, outer_mulVec, smul_smul]
  have hT_vec : ∀ x : Fin d → ℝ, T *ᵥ x = x - (dotProduct w x) • w := by
    intro x
    simp only [T, sub_mulVec, one_mulVec, outer_mulVec]
  have hF_w : F *ᵥ w = -w := by
    rw [hF_vec, hw_unit]; ext i; simp; ring
  have hT_w : T *ᵥ w = 0 := by
    rw [hT_vec, hw_unit]; ext i; simp
  have hww2 : outer w w * outer w w = outer w w := by
    rw [outer_mul_outer, hw_unit, one_smul]
  have hT_F : T * F = T := by
    simp only [T, F, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, hww2]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hF2 : F * F = 1 := by
    simp only [F, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hww2]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hM_eq : diagonal a = M + algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) μ := by
    ext i j
    simp only [M, Matrix.add_apply, diagonal_apply, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_apply, one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hFMF : F * diagonal a * F = F * M * F + algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) μ := by
    simp only [hM_eq, mul_add, add_mul, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
      smul_mul_assoc, mul_one, hF2]
  have hrcM : reshetikhinD M (F * M * F) = F * L * F - L := by
    unfold BlockRC at hrc
    dsimp only at hrc
    rw [hFMF, hM_eq, reshetikhinD_add_scalar] at hrc
    exact hrc
  have hwMw : dotProduct w (M *ᵥ w) = 0 := by
    simp only [dotProduct, M, mulVec_diagonal]
    have h1 : ∑ i : Fin d, w i * ((a i - μ) * w i) = (∑ i : Fin d, p i * a i) - μ * dotProduct w w := by
      simp only [p, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, hw_unit]; ring
  have hwM2w : dotProduct w ((M * M) *ᵥ w) = v := by
    simp only [dotProduct, M, diagonal_mul_diagonal, mulVec_diagonal, v, p]
    apply Finset.sum_congr rfl; intro i _; ring
  have hFMw : F *ᵥ (M *ᵥ w) = M *ᵥ w := by
    rw [hF_vec, hwMw, mul_zero, zero_smul, sub_zero]
  have hFMFw : (F * M * F) *ᵥ w = -(M *ᵥ w) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hF_w, mulVec_neg, mulVec_neg, hFMw]
  have hRHS : T *ᵥ ((F * L * F - L) *ᵥ w) = (-2 : ℝ) • (T *ᵥ (L *ᵥ w)) := by
    rw [sub_mulVec (F * L * F) L w, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec, hF_w,
      mulVec_neg, mulVec_neg, mulVec_neg, mulVec_mulVec _ T F, hT_F]
    ext i; simp; ring
  set N := F * M * F
  have hN_Mw : N *ᵥ (M *ᵥ w) = (M * M) *ᵥ w - (2 * v) • w := by
    simp only [N]
    rw [← mulVec_mulVec, ← mulVec_mulVec, hFMw, mulVec_mulVec w M M, hF_vec, hwM2w]
  have hM_Nw : M *ᵥ (N *ᵥ w) = -((M * M) *ᵥ w) := by
    rw [hFMFw, mulVec_neg, mulVec_mulVec]
  have hN_sq : N ^ 2 = F * (M * M) * F := by
    simp only [N, sq]
    calc F * M * F * (F * M * F) = F * M * (F * F) * M * F := by noncomm_ring
      _ = F * (M * M) * F := by rw [hF2]; noncomm_ring
  have hM_sq : M ^ 2 = M * M := sq M
  have hT_FM : ∀ x : Fin d → ℝ, T *ᵥ (F *ᵥ x) = T *ᵥ x := fun x => by
    rw [mulVec_mulVec, hT_F]
  have ht1 : T *ᵥ ((M * N * M) *ᵥ w) = T *ᵥ ((M * M * M) *ᵥ w) - (2 * v) • (T *ᵥ (M *ᵥ w)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hN_Mw, mulVec_sub, mulVec_smul, mulVec_sub, mulVec_smul,
      mulVec_mulVec w M (M * M), show M * (M * M) = M * M * M by noncomm_ring]
  have ht2 : T *ᵥ ((N * M * N) *ᵥ w) = -T *ᵥ ((M * M * M) *ᵥ w) + (2 * v) • (T *ᵥ (M *ᵥ w)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hM_Nw]
    simp only [N, mulVec_neg]
    rw [← mulVec_mulVec, ← mulVec_mulVec, hT_FM, hF_vec, hwM2w, mulVec_sub, mulVec_smul,
      mulVec_sub, mulVec_smul, mulVec_mulVec w M (M * M), show M * (M * M) = M * M * M by noncomm_ring]
    ext i; simp [Pi.neg_apply, neg_mulVec]; ring
  have ht3 : T *ᵥ ((N * M ^ 2) *ᵥ w) = T *ᵥ ((M * M * M) *ᵥ w) - (2 * v) • (T *ᵥ (M *ᵥ w)) := by
    rw [hM_sq, ← mulVec_mulVec]
    simp only [N]
    rw [← mulVec_mulVec, ← mulVec_mulVec, hT_FM, hF_vec, hwM2w, mulVec_sub, mulVec_smul,
      mulVec_sub, mulVec_smul, mulVec_mulVec w M (M * M), show M * (M * M) = M * M * M by noncomm_ring]
  have ht4 : T *ᵥ ((M ^ 2 * N) *ᵥ w) = -T *ᵥ ((M * M * M) *ᵥ w) := by
    rw [hM_sq, ← mulVec_mulVec, hFMFw, mulVec_neg, mulVec_neg, mulVec_mulVec w (M * M) M]
    ext i; simp [Pi.neg_apply, neg_mulVec]
  have ht5 : T *ᵥ ((M * N ^ 2) *ᵥ w) = -T *ᵥ ((M * M * M) *ᵥ w) + (2 * v) • (T *ᵥ (M *ᵥ w)) := by
    rw [hN_sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hF_w, mulVec_neg, mulVec_neg,
      mulVec_neg, mulVec_neg, hF_vec, hwM2w, mulVec_sub, mulVec_smul, mulVec_sub, mulVec_smul,
      mulVec_mulVec w M (M * M), show M * (M * M) = M * M * M by noncomm_ring]
    ext i; simp [Pi.neg_apply, neg_mulVec]; ring
  have ht6 : T *ᵥ ((N ^ 2 * M) *ᵥ w) = T *ᵥ ((M * M * M) *ᵥ w) := by
    rw [hN_sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hFMw, hT_FM, mulVec_mulVec w (M * M) M]
  have hLHS : T *ᵥ ((reshetikhinD M N) *ᵥ w) =
      (4 : ℝ) • (T *ᵥ ((M * M * M) *ᵥ w) - v • (T *ᵥ (M *ᵥ w))) := by
    rw [reshetikhinD_expand]
    simp only [sub_mulVec, add_mulVec, mulVec_sub, mulVec_add, two_mul, ht1, ht2, ht3, ht4, ht5, ht6]
    ext i; simp [Pi.neg_apply, neg_mulVec]; ring
  have heq : (-2 : ℝ) • (T *ᵥ (L *ᵥ w)) =
      (4 : ℝ) • (T *ᵥ ((M * M * M) *ᵥ w) - v • (T *ᵥ (M *ᵥ w))) := by
    rw [← hRHS, ← hLHS, hrcM]
  set qvec : Fin d → ℝ := L *ᵥ w + (2 : ℝ) • ((M * M * M) *ᵥ w - v • (M *ᵥ w))
  have hTq : T *ᵥ qvec = 0 := by
    have h1 : T *ᵥ qvec = T *ᵥ (L *ᵥ w) + (2 : ℝ) • (T *ᵥ ((M * M * M) *ᵥ w) - v • (T *ᵥ (M *ᵥ w))) := by
      simp only [qvec, mulVec_add, mulVec_smul, mulVec_sub]
    rw [h1]
    ext i
    have hi := congrFun heq i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  set c := dotProduct w qvec
  have hq_prop : ∀ i : Fin d, qvec i = c * w i := by
    intro i
    have hi := congrFun hTq i
    rw [hT_vec] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    linarith
  have hcoord : ∀ i : Fin d, e i + 2 * ((a i - μ) ^ 3 - v * (a i - μ)) = c := by
    intro i
    have hi := hq_prop i
    simp only [qvec, L, M, diagonal_mul_diagonal, mulVec_diagonal, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul] at hi
    have hwi := hw_nz i
    have hfac : (e i + 2 * ((a i - μ) ^ 3 - v * (a i - μ)) - c) * w i = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hwi)
  intro i j
  have hi := hcoord i
  have hj := hcoord j
  linarith

/-- Any 3×3 real symmetric involution `F` with `Tr(F) = 1` is a rank-one reflection
`F = 1 - 2 |w⟩⟨w|` with `‖w‖ = 1` and `w_i^2 = (1 - F_{ii}) / 2` (line 177). -/
theorem symmInvolution_three_reflection (F : SymmInvolution 3)
    (htr : F.mat.trace = 1) :
    ∃ w : Fin 3 → ℝ, dotProduct w w = 1 ∧
      F.mat = 1 - (2 : ℝ) • outer w w ∧
      ∀ i : Fin 3, (w i) ^ 2 = (1 - F.mat i i) / 2 := by
  set P : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • (1 - F.mat)
  have hP_symm : Pᵀ = P := by simp [P, transpose_sub, F.symm]
  have hP_sq : P * P = P := by
    simp only [P, smul_mul_smul_comm, mul_sub, sub_mul, mul_one, one_mul, F.sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, one_apply, smul_eq_mul]; ring
  have hP_tr : P.trace = 1 := by
    simp only [P, trace_smul, trace_sub, trace_one, Fintype.card_fin, htr, smul_eq_mul]
    norm_num
  have hPsym : ∀ i j, P i j = P j i := fun i j => by
    have := congrFun (congrFun hP_symm j) i; simpa [transpose_apply] using this
  have hPdot : ∀ i j, ∑ k : Fin 3, P i k * P j k = P i j := by
    intro i j
    have h := congrFun (congrFun hP_sq i) j
    rw [mul_apply] at h
    rw [← h]
    apply Finset.sum_congr rfl; intro k _; rw [hPsym j k]
  have hP_diag_nonneg : ∀ i : Fin 3, 0 ≤ P i i := by
    intro i
    rw [← hPdot i i]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg (P i k)
  have htr_sum : P 0 0 + P 1 1 + P 2 2 = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three, add_assoc] using hP_tr
  have hminor_sum : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      (P i k * P j l - P i l * P j k) ^ 2 = 0 := by
    have hlagrange : ∀ i j : Fin 3,
        ∑ k : Fin 3, ∑ l : Fin 3, (P i k * P j l - P i l * P j k) ^ 2 =
          2 * (P i i * P j j - (P i j) ^ 2) := by
      intro i j
      have h1 : ∑ k : Fin 3, ∑ l : Fin 3, (P i k * P j l - P i l * P j k) ^ 2 =
          (∑ k : Fin 3, P i k * P i k) * (∑ l : Fin 3, P j l * P j l) +
          (∑ l : Fin 3, P i l * P i l) * (∑ k : Fin 3, P j k * P j k) -
          2 * (∑ k : Fin 3, P i k * P j k) * (∑ l : Fin 3, P i l * P j l) := by
        simp only [Fin.sum_univ_three]; ring
      rw [h1, hPdot i i, hPdot j j, hPdot i j]; ring
    simp_rw [hlagrange]
    have hsum_ij : ∑ i : Fin 3, ∑ j : Fin 3, 2 * (P i i * P j j - (P i j) ^ 2) =
        2 * ((∑ i : Fin 3, P i i) ^ 2 - ∑ i : Fin 3, ∑ j : Fin 3, P i j * P i j) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hsum_ij]
    have htr2 : ∑ i : Fin 3, ∑ j : Fin 3, P i j * P i j = 1 := by
      have : ∀ i : Fin 3, ∑ j : Fin 3, P i j * P i j = P i i := fun i => hPdot i i
      simp_rw [this]
      simpa [Matrix.trace, Matrix.diag] using hP_tr
    have htr1 : ∑ i : Fin 3, P i i = 1 := by simpa [Matrix.trace, Matrix.diag] using hP_tr
    rw [htr1, htr2]; ring
  have hrank1 : ∀ i j k l : Fin 3, P i k * P j l = P i l * P j k := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun l _ => sq_nonneg _)).mp hminor_sum
    intro i j k l
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
      Finset.sum_nonneg fun k' _ => Finset.sum_nonneg fun l' _ => sq_nonneg _)).mp
      (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ =>
      Finset.sum_nonneg fun l' _ => sq_nonneg _)).mp h2 k (Finset.mem_univ k)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun l' _ => sq_nonneg _)).mp h3 l (Finset.mem_univ l)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h4)
  have hex : ∃ r : Fin 3, 0 < P r r := by
    by_contra hall
    push Not at hall
    have h0 := le_antisymm (hall 0) (hP_diag_nonneg 0)
    have h1 := le_antisymm (hall 1) (hP_diag_nonneg 1)
    have h2 := le_antisymm (hall 2) (hP_diag_nonneg 2)
    linarith
  rcases hex with ⟨r, hr⟩
  set w : Fin 3 → ℝ := fun i => P i r / Real.sqrt (P r r)
  have hP_outer : P = outer w w := by
    ext i j
    simp only [outer_apply, w]
    have hsq : Real.sqrt (P r r) * Real.sqrt (P r r) = P r r := Real.mul_self_sqrt (le_of_lt hr)
    have hne : P r r ≠ 0 := ne_of_gt hr
    have hdet := hrank1 i r r j
    rw [hPsym r j] at hdet
    calc
      P i j = (P i j * P r r) / P r r := by field_simp
      _ = (P i r * P j r) / P r r := by rw [← hdet]
      _ = (P i r / Real.sqrt (P r r)) * (P j r / Real.sqrt (P r r)) := by
            rw [div_mul_div_comm, hsq]
  refine ⟨w, ?_, ?_, ?_⟩
  · have htr_w : ∑ i : Fin 3, w i * w i = P.trace := by
      rw [hP_outer]; simp [Matrix.trace, Matrix.diag, outer_apply]
    simpa [dotProduct, hP_tr] using htr_w
  · rw [← hP_outer]
    ext i j; simp only [P, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; ring
  · intro i
    have hii := congrFun (congrFun hP_outer i) i
    simp only [P, Matrix.smul_apply, Matrix.sub_apply, one_apply, ↓reduceIte, outer_apply,
      smul_eq_mul] at hii
    linarith

/-- Every 3×3 real symmetric involution has trace in `{3, 1, -1, -3}` (line 177),
proved cleanly via 3×3 Cayley-Hamilton. -/
theorem symmInvolution_three_trace_values (F : SymmInvolution 3) :
    F.mat.trace = 3 ∨ F.mat.trace = 1 ∨ F.mat.trace = -1 ∨ F.mat.trace = -3 := by
  set M := F.mat
  set t := M.trace
  have hdet_sq : M.det ^ 2 = 1 := by
    rw [sq, ← Matrix.det_mul, F.sq, Matrix.det_one]
  have hCH : M * M * M - t • (M * M) + ((t ^ 2 - (M * M).trace) / 2) • M -
      M.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, mul_apply, one_apply,
      Matrix.zero_apply, smul_eq_mul, t, Matrix.trace, Matrix.diag, Matrix.det_fin_three,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [F.sq, one_mul, Matrix.trace_one, Fintype.card_fin] at hCH
  have hlin : ((t ^ 2 - 1) / 2) • M = (t + M.det) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    have hij := congrFun (congrFun hCH i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, one_apply,
      Matrix.zero_apply, smul_eq_mul] at hij ⊢
    linarith
  by_cases ht1 : t ^ 2 - 1 = 0
  · have : (t - 1) * (t + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · right; left; linarith
    · right; right; left; linarith
  · set c := (t + M.det) / ((t ^ 2 - 1) / 2)
    have hM_diag : M = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      have hne : (t ^ 2 - 1) / 2 ≠ 0 := by intro h; apply ht1; linarith
      ext i j
      have hij := congrFun (congrFun hlin i) j
      simp only [Matrix.smul_apply, one_apply, smul_eq_mul] at hij ⊢
      calc M i j = (((t ^ 2 - 1) / 2) * M i j) / ((t ^ 2 - 1) / 2) := by field_simp
        _ = ((t + M.det) * if i = j then 1 else 0) / ((t ^ 2 - 1) / 2) := by rw [hij]
        _ = c * if i = j then 1 else 0 := by split_ifs <;> simp [c]
    have hc2 : c ^ 2 = 1 := by
      have h00 : (M * M) 0 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 := congrFun (congrFun F.sq 0) 0
      rw [hM_diag, smul_mul_smul_comm, mul_one] at h00
      simp only [Matrix.smul_apply, one_apply, ↓reduceIte, smul_eq_mul] at h00
      linarith
    have ht3c : t = 3 * c := by
      simp only [t, hM_diag, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]; ring
    have : (c - 1) * (c + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; right; right; linarith

/-- Trace of a 3×3 symmetric involution with `0 < F_{11} + F_{22} < 2` is `1` (line 177). -/
theorem symmInvolution_three_trace_eq_one (F : SymmInvolution 3)
    (h11 : 0 < F.mat 1 1 + F.mat 2 2) (h12 : F.mat 1 1 + F.mat 2 2 < 2) :
    F.mat.trace = 1 := by
  have h00_le : |F.mat 0 0| ≤ 1 := by
    have hsq := congrFun (congrFun F.sq 0) 0
    rw [mul_apply, one_apply] at hsq
    simp only [↓reduceIte] at hsq
    have hsym : ∀ k, F.mat k 0 = F.mat 0 k := fun k => by
      have := congrFun (congrFun F.symm k) 0; simpa [transpose_apply] using this.symm
    simp only [Fin.sum_univ_three, hsym] at hsq
    have hle : (F.mat 0 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (F.mat 0 1), sq_nonneg (F.mat 0 2)]
    rw [abs_le]; constructor <;> nlinarith
  have htr_eq : F.mat.trace = F.mat 0 0 + F.mat 1 1 + F.mat 2 2 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, add_assoc]
  rw [abs_le] at h00_le
  rcases symmInvolution_three_trace_values F with h | h | h | h <;> linarith

/-- **Initial bifurcation (lines 177-187)**:
For `n ≥ 2`, if block 2 has `F^{(2)}` as a symmetric involution with `a_0 = 0, a_1 = 1, e_0 = 0, e_1 = -1/2`,
then `a_2 = 0` or `a_2 = (2n - 1) / (n - 1)`. -/
theorem initial_bifurcation (n : ℕ) (hn : 2 ≤ n)
    (F2 : SymmInvolution 3)
    (hF2_eq : F2.mat = Matrix.of (recouplingF n 2))
    (a e : Fin 3 → ℝ)
    (ha0 : a 0 = 0) (ha1 : a 1 = 1) (he0 : e 0 = 0) (he1 : e 1 = -1 / 2)
    (hrc : BlockRC F2.mat a e) :
    a 2 = 0 ∨ a 2 = (2 * (n : ℝ) - 1) / ((n : ℝ) - 1) := by
  have h11 : F2.mat 1 1 = 1 / 2 := by
    rw [hF2_eq, Matrix.of_apply]; exact recouplingF_2_1 n hn
  have h22 : F2.mat 2 2 = (n : ℝ) / (2 * (2 * (n : ℝ) - 1)) := by
    rw [hF2_eq, Matrix.of_apply]; exact recouplingF_2_2 n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 2 * (2 * (n : ℝ) - 1) > 0 := by linarith
  have hsum_pos : 0 < F2.mat 1 1 + F2.mat 2 2 := by rw [h11, h22]; positivity
  have hsum_lt2 : F2.mat 1 1 + F2.mat 2 2 < 2 := by
    rw [h11, h22]
    have : (n : ℝ) / (2 * (2 * (n : ℝ) - 1)) < 1 := by rw [div_lt_one hden]; linarith
    linarith
  have htr : F2.mat.trace = 1 := symmInvolution_three_trace_eq_one F2 hsum_pos hsum_lt2
  rcases symmInvolution_three_reflection F2 htr with ⟨w, hw_unit, hF_refl, hw_sq⟩
  have hp1 : (w 1) ^ 2 = 1 / 4 := by rw [hw_sq 1, h11]; ring
  have hne2n : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hne2 : 2 * (2 * (n : ℝ) - 1) ≠ 0 := by linarith
  have hne4 : 4 * (2 * (n : ℝ) - 1) ≠ 0 := by linarith
  have hp2 : (w 2) ^ 2 = (3 * (n : ℝ) - 2) / (4 * (2 * (n : ℝ) - 1)) := by
    rw [hw_sq 2, h22]
    rw [div_eq_div_iff (by norm_num) hne4]
    have : (1 - (n : ℝ) / (2 * (2 * (n : ℝ) - 1))) * (4 * (2 * (n : ℝ) - 1)) =
        4 * (2 * (n : ℝ) - 1) - 2 * (n : ℝ) := by
      rw [sub_mul, one_mul, div_mul_eq_mul_div,
        show (n : ℝ) * (4 * (2 * (n : ℝ) - 1)) / (2 * (2 * (n : ℝ) - 1)) = 2 * (n : ℝ) by
          rw [div_eq_iff hne2]; ring]
    linarith
  have hp0 : (w 0) ^ 2 = (3 * (n : ℝ) - 1) / (4 * (2 * (n : ℝ) - 1)) := by
    have hsum_w : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq, add_assoc] using hw_unit
    rw [hp1, hp2] at hsum_w
    have hadd : (3 * (n : ℝ) - 1) / (4 * (2 * (n : ℝ) - 1)) + 1 / 4 +
        (3 * (n : ℝ) - 2) / (4 * (2 * (n : ℝ) - 1)) = 1 := by
      rw [show (1 : ℝ) / 4 = (2 * (n : ℝ) - 1) / (4 * (2 * (n : ℝ) - 1)) by
        rw [div_eq_div_iff (by norm_num) hne4]; ring]
      rw [← add_div, ← add_div, div_eq_one_iff_eq hne4]; ring
    linarith
  have hp0_pos : 0 < (3 * (n : ℝ) - 1) / (4 * (2 * (n : ℝ) - 1)) :=
    div_pos (by linarith) (by linarith)
  have hp2_pos : 0 < (3 * (n : ℝ) - 2) / (4 * (2 * (n : ℝ) - 1)) :=
    div_pos (by linarith) (by linarith)
  have hw_nz : ∀ i : Fin 3, w i ≠ 0 := by
    intro i hi
    fin_cases i <;> dsimp at hi
    · rw [hi] at hp0; norm_num at hp0; linarith
    · rw [hi] at hp1; norm_num at hp1
    · rw [hi] at hp2; norm_num at hp2; linarith
  rw [hF_refl] at hrc
  have hrefl := reflection_identity w hw_unit hw_nz a e hrc 1 0
  dsimp only at hrefl
  simp only [Fin.sum_univ_three, ha0, ha1, he0, he1, hp0, hp1, hp2] at hrefl
  set x := a 2
  set p := (3 * (n : ℝ) - 2) / (4 * (2 * (n : ℝ) - 1))
  have h1 : (3 * (n : ℝ) - 1) / (4 * (2 * (n : ℝ) - 1)) + 1 / 4 + p = 1 := by
    simp only [p]
    rw [show (1 : ℝ) / 4 = (2 * (n : ℝ) - 1) / (4 * (2 * (n : ℝ) - 1)) by
      rw [div_eq_div_iff (by norm_num) hne4]; ring]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hne4]; ring
  have hquad : p * x * ((4 * p - 1) * x - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hquad with hpx | hlin
  · left; exact (mul_eq_zero.mp hpx).resolve_left (ne_of_gt hp2_pos)
  · right
    have h4p : 4 * p - 1 = ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) := by
      simp only [p]
      rw [eq_div_iff hne2n, sub_mul, one_mul, mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc,
        show 4 * ((3 * (n : ℝ) - 2) * (2 * (n : ℝ) - 1)) / (4 * (2 * (n : ℝ) - 1)) =
          3 * (n : ℝ) - 2 by
          rw [div_eq_iff hne4]; ring]
      ring
    rw [h4p] at hlin
    have hne1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hmul : ((n : ℝ) - 1) * x = 2 * (n : ℝ) - 1 := by
      have : ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) * x = 1 := by linarith
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq hne2n] at this
      exact this
    rw [eq_div_iff hne1]; linarith

/-- Section 5.3 (line 327): The `n = 4, J = 1` lower-block reflection obstruction.
For `F` a 3×3 symmetric involution with diagonal `(1/5, 1/2, 3/10)` (from `Racah.recouplingF_n4_J1_diag_*`),
`a = (1, 0, 2/7)` gives `e_0 - e_1 = -1/7 ≠ -1/2`. -/
theorem n4_J1_reflection_contradiction (F : SymmInvolution 3)
    (h00 : F.mat 0 0 = 1 / 5) (h11 : F.mat 1 1 = 1 / 2) (h22 : F.mat 2 2 = 3 / 10)
    (a e : Fin 3 → ℝ)
    (ha0 : a 0 = 1) (ha1 : a 1 = 0) (ha2 : a 2 = 2 / 7)
    (he0 : e 0 = -1 / 2) (he1 : e 1 = 0)
    (hrc : BlockRC F.mat a e) :
    False := by
  have htr : F.mat.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h00, h11, h22]
    norm_num
  rcases symmInvolution_three_reflection F htr with ⟨w, hw_unit, hF_refl, hw_sq⟩
  have hp0 : (w 0) ^ 2 = 2 / 5 := by rw [hw_sq 0, h00]; norm_num
  have hp1 : (w 1) ^ 2 = 1 / 4 := by rw [hw_sq 1, h11]; norm_num
  have hp2 : (w 2) ^ 2 = 7 / 20 := by rw [hw_sq 2, h22]; norm_num
  have hw_nz : ∀ i : Fin 3, w i ≠ 0 := by
    intro i hi
    fin_cases i <;> dsimp at hi
    · rw [hi] at hp0; norm_num at hp0
    · rw [hi] at hp1; norm_num at hp1
    · rw [hi] at hp2; norm_num at hp2
  rw [hF_refl] at hrc
  have hrefl := reflection_identity w hw_unit hw_nz a e hrc 0 1
  dsimp only at hrefl
  simp only [Fin.sum_univ_three, ha0, ha1, ha2, he0, he1, hp0, hp1, hp2] at hrefl
  norm_num at hrefl

end AllSpin
