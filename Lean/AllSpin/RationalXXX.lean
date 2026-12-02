import AllSpin.BlockAlgebra
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-!
# Section 4: Rigidity of the Rational XXX Prefix (`AllSpin_Classification_Final.tex`, lines 189–229)

This module formalizes Lemma 3 (`xxx_rigidity`):
- **Compression identity**: Compressing `reshetikhinD (A₀ + δ|u⟩⟨u|) (B₀ + δ|v⟩⟨v|) - reshetikhinD A₀ B₀`
  onto `span(u, v)⊥` eliminates all quadratic, cubic, and auxiliary terms, leaving
  `2 δ (|T A₀ v⟩⟨T A₀ v| - |T B₀ u⟩⟨T B₀ u|) = 0`, hence `(B₀ u)_i / v_i = ± b_i + const` (eq. (6)).
- **Rational XXX braided R-matrix**: `rhoXXX n j z = ∏_{r=j+1}^n (r + z) / (r - z)`, its derivative
  at `z = 0` (`R_A'(0) = (2/n) A₀`), and the simple-pole residue identity at `s + z = m + 1`
  yielding `T_i = (B₀ u)_i / v_i = (n / (2 L F_{kk})) * rhoXXX n (n - i) (m + 1)` (eq. (7)).
- **Difference-quotient contradiction**: `(T₂ - T₁) / (T₁ - T₀) = (2n - k + 1) / (k - 2) > n / (n - 1) = (b₂ - b₁) / (b₁ - b₀)`
  for all `3 ≤ k ≤ n`, forcing `δ = 0` and proving Lemma 3 by induction.
-/

namespace AllSpin

open Matrix BigOperators Finset Filter Topology

/-! ### Part 1: Outer-Product Sign Rigidity and Compression onto `span(u, v)⊥` -/

/-- If two real vectors have the same rank-one outer product, they agree up to sign. -/
lemma outer_self_eq_iff {d : ℕ} (x y : Fin d → ℝ) :
    outer x x = outer y y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    by_cases hx : x = 0
    · left
      rw [hx] at h ⊢
      funext i
      have hi := congrFun (congrFun h i) i
      simp only [outer, Matrix.of_apply, Pi.zero_apply, zero_mul] at hi
      exact (mul_self_eq_zero.mp hi.symm).symm
    · have hex : ∃ i₀, x i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      have hsq : x i₀ ^ 2 = y i₀ ^ 2 := by
        have := congrFun (congrFun h i₀) i₀
        simpa [outer, Matrix.of_apply, sq] using this
      have hsign : x i₀ = y i₀ ∨ x i₀ = -y i₀ := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      rcases hsign with hpos | hneg
      · left
        funext j
        have hij := congrFun (congrFun h i₀) j
        simp only [outer, Matrix.of_apply] at hij
        rw [← hpos] at hij
        exact mul_left_cancel₀ hi₀ hij
      · right
        funext j
        have hij := congrFun (congrFun h i₀) j
        simp only [outer, Matrix.of_apply, Pi.neg_apply] at hij ⊢
        rw [hneg] at hij
        have hy0 : y i₀ ≠ 0 := by intro hy; rw [hy, neg_zero] at hneg; exact hi₀ hneg
        have : -y i₀ * x j = y i₀ * y j := hij
        have : y i₀ * (x j + y j) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left hy0
        linarith
  · rintro (rfl | rfl)
    · rfl
    · ext i j; simp [outer]

/-- Explicit orthogonal projection `T` onto `span(u, v)⊥` for unit vectors `u, v` with `|u · v| < 1`. -/
noncomputable def orthoProj2 {d : ℕ} (u v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let t := u ⬝ᵥ v
  let w := v - t • u
  (1 : Matrix (Fin d) (Fin d) ℝ) - outer u u - (1 / (1 - t ^ 2)) • outer w w

lemma orthoProj2_symm {d : ℕ} (u v : Fin d → ℝ) :
    (orthoProj2 u v)ᵀ = orthoProj2 u v := by
  simp only [orthoProj2, transpose_sub, transpose_one, transpose_smul, outer_transpose]

lemma orthoProj2_mulVec_left {d : ℕ} (u v : Fin d → ℝ)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (ht : (u ⬝ᵥ v) ^ 2 ≠ 1) :
    orthoProj2 u v *ᵥ u = 0 ∧ orthoProj2 u v *ᵥ v = 0 := by
  set t := u ⬝ᵥ v
  set w := v - t • u
  have h1t : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr ht.symm
  have huw : w ⬝ᵥ u = 0 := by
    simp only [w, sub_dotProduct, smul_dotProduct, smul_eq_mul, hu, mul_one, dotProduct_comm v u]
    ring
  have hvw : w ⬝ᵥ v = 1 - t ^ 2 := by
    simp only [w, sub_dotProduct, smul_dotProduct, smul_eq_mul, hv]
    ring
  constructor
  · change ((1 : Matrix (Fin d) (Fin d) ℝ) - outer u u - (1 / (1 - t ^ 2)) • outer w w) *ᵥ u = 0
    simp only [sub_mulVec, one_mulVec, smul_mulVec, outer_mulVec, hu, one_smul, sub_self, huw,
      zero_smul, smul_zero]
  · change ((1 : Matrix (Fin d) (Fin d) ℝ) - outer u u - (1 / (1 - t ^ 2)) • outer w w) *ᵥ v = 0
    simp only [sub_mulVec, one_mulVec, smul_mulVec, outer_mulVec, hvw, smul_smul]
    rw [show 1 / (1 - t ^ 2) * (1 - t ^ 2) = 1 by field_simp [h1t], one_smul]
    change w - w = 0
    exact sub_self w

lemma orthoProj2_ker_span {d : ℕ} (u v x : Fin d → ℝ)
    (hx : orthoProj2 u v *ᵥ x = 0) :
    ∃ α β : ℝ, x = α • u + β • v := by
  set t := u ⬝ᵥ v
  set w := v - t • u
  have h0 : x - (u ⬝ᵥ x) • u - ((1 / (1 - t ^ 2)) * (w ⬝ᵥ x)) • w = 0 := by
    change ((1 : Matrix (Fin d) (Fin d) ℝ) - outer u u - (1 / (1 - t ^ 2)) • outer w w) *ᵥ x = 0 at hx
    simpa only [sub_mulVec, one_mulVec, smul_mulVec, outer_mulVec, smul_smul] using hx
  refine ⟨u ⬝ᵥ x - (1 / (1 - t ^ 2)) * (w ⬝ᵥ x) * t, (1 / (1 - t ^ 2)) * (w ⬝ᵥ x), ?_⟩
  ext i
  have hi := congrFun h0 i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, w] at hi ⊢
  linarith

lemma mul_outer_mul_transpose {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    M * outer v v * Mᵀ = outer (M *ᵥ v) (M *ᵥ v) := by
  ext i j
  simp only [mul_apply, transpose_apply, outer, Matrix.of_apply, mulVec, dotProduct]
  calc ∑ x, (∑ y, M i y * (v y * v x)) * M j x
      = ∑ x, ((∑ y, M i y * v y) * v x) * M j x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
    _ = (∑ y, M i y * v y) * ∑ x, M j x * v x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring

/-- **Compression identity (lines 195–199)**:
Compressing `reshetikhinD (A₀ + δ|u⟩⟨u|) (B₀ + δ|v⟩⟨v|) - reshetikhinD A₀ B₀` by `T` with
`Tᵀ = T`, `T u = 0`, `T v = 0`, where `A₀ u = b_k u`, `B₀ v = b_k v`, `A₀ᵀ = A₀`, `B₀ᵀ = B₀`,
eliminates all quadratic and cubic terms in `δ` and yields
`T * (reshetikhinD A B - reshetikhinD A₀ B₀) * T = (2 δ) • (outer (T A₀ v) (T A₀ v) - outer (T B₀ u) (T B₀ u))`. -/
theorem xxx_compression_identity {d : ℕ} (A₀ B₀ T : Matrix (Fin d) (Fin d) ℝ)
    (u v : Fin d → ℝ) (bk δ : ℝ)
    (hA₀_symm : A₀ᵀ = A₀) (hB₀_symm : B₀ᵀ = B₀) (hT_symm : Tᵀ = T)
    (hu_unit : u ⬝ᵥ u = 1) (hv_unit : v ⬝ᵥ v = 1)
    (hA₀u : A₀ *ᵥ u = bk • u) (hB₀v : B₀ *ᵥ v = bk • v)
    (hTu : T *ᵥ u = 0) (hTv : T *ᵥ v = 0) :
    let U := δ • outer u u
    let V := δ • outer v v
    T * (reshetikhinD (A₀ + U) (B₀ + V) - reshetikhinD A₀ B₀) * T =
      (2 * δ) • (outer (T *ᵥ (A₀ *ᵥ v)) (T *ᵥ (A₀ *ᵥ v)) -
                 outer (T *ᵥ (B₀ *ᵥ u)) (T *ᵥ (B₀ *ᵥ u))) := by
  intro U V
  have hT_ou : T * outer u u = 0 := by
    ext i j; simp only [Matrix.mul_apply, outer, Matrix.of_apply, Matrix.zero_apply]
    have hi : ∑ k, T i k * u k = 0 := by simpa [mulVec, dotProduct] using congrFun hTu i
    rw [show ∑ k, T i k * (u k * u j) = (∑ k, T i k * u k) * u j by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring, hi, zero_mul]
  have hou_T : outer u u * T = 0 := by
    have h := congrArg Matrix.transpose hT_ou
    rw [transpose_mul, hT_symm, outer_transpose, transpose_zero] at h; exact h
  have hT_ov : T * outer v v = 0 := by
    ext i j; simp only [Matrix.mul_apply, outer, Matrix.of_apply, Matrix.zero_apply]
    have hi : ∑ k, T i k * v k = 0 := by simpa [mulVec, dotProduct] using congrFun hTv i
    rw [show ∑ k, T i k * (v k * v j) = (∑ k, T i k * v k) * v j by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring, hi, zero_mul]
  have hov_T : outer v v * T = 0 := by
    have h := congrArg Matrix.transpose hT_ov
    rw [transpose_mul, hT_symm, outer_transpose, transpose_zero] at h; exact h
  have hTU : T * U = 0 := by rw [show U = δ • outer u u from rfl, Matrix.mul_smul, hT_ou, smul_zero]
  have hUT : U * T = 0 := by rw [show U = δ • outer u u from rfl, Matrix.smul_mul, hou_T, smul_zero]
  have hTV : T * V = 0 := by rw [show V = δ • outer v v from rfl, Matrix.mul_smul, hT_ov, smul_zero]
  have hVT : V * T = 0 := by rw [show V = δ • outer v v from rfl, Matrix.smul_mul, hov_T, smul_zero]
  have hA₀_ou : A₀ * outer u u = bk • outer u u := by
    ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, outer, Matrix.of_apply, smul_eq_mul]
    have hi : ∑ k, A₀ i k * u k = bk * u i := by
      simpa [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hA₀u i
    rw [show ∑ k, A₀ i k * (u k * u j) = (∑ k, A₀ i k * u k) * u j by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring, hi]; ring
  have hA₀U : A₀ * U = (bk * δ) • outer u u := by
    rw [show U = δ • outer u u from rfl, Matrix.mul_smul, hA₀_ou, smul_smul]; ring_nf
  have hUA₀ : U * A₀ = (bk * δ) • outer u u := by
    have h := congrArg Matrix.transpose hA₀U
    simpa only [U, transpose_mul, hA₀_symm, transpose_smul, outer_transpose] using h
  have hU2 : U * U = (δ ^ 2) • outer u u := by
    simp only [U, Matrix.smul_mul, Matrix.mul_smul, outer_mul_outer, hu_unit, one_smul, smul_smul, sq]
  have hB₀_ov : B₀ * outer v v = bk • outer v v := by
    ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, outer, Matrix.of_apply, smul_eq_mul]
    have hi : ∑ k, B₀ i k * v k = bk * v i := by
      simpa [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hB₀v i
    rw [show ∑ k, B₀ i k * (v k * v j) = (∑ k, B₀ i k * v k) * v j by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring, hi]; ring
  have hB₀V : B₀ * V = (bk * δ) • outer v v := by
    rw [show V = δ • outer v v from rfl, Matrix.mul_smul, hB₀_ov, smul_smul]; ring_nf
  have hVB₀ : V * B₀ = (bk * δ) • outer v v := by
    have h := congrArg Matrix.transpose hB₀V
    simpa only [V, transpose_mul, hB₀_symm, transpose_smul, outer_transpose] using h
  have hV2 : V * V = (δ ^ 2) • outer v v := by
    simp only [V, Matrix.smul_mul, Matrix.mul_smul, outer_mul_outer, hv_unit, one_smul, smul_smul, sq]
  have hT_dA2 : T * ((A₀ + U) ^ 2 - A₀ ^ 2) = 0 := by
    have hsq : (A₀ + U) ^ 2 - A₀ ^ 2 = (2 * bk * δ + δ ^ 2) • outer u u := by
      rw [sq, sq, add_mul, mul_add, mul_add, hA₀U, hUA₀, hU2]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsq, Matrix.mul_smul, hT_ou, smul_zero]
  have hdA2_T : ((A₀ + U) ^ 2 - A₀ ^ 2) * T = 0 := by
    have hsq : (A₀ + U) ^ 2 - A₀ ^ 2 = (2 * bk * δ + δ ^ 2) • outer u u := by
      rw [sq, sq, add_mul, mul_add, mul_add, hA₀U, hUA₀, hU2]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsq, Matrix.smul_mul, hou_T, smul_zero]
  have hT_dB2 : T * ((B₀ + V) ^ 2 - B₀ ^ 2) = 0 := by
    have hsq : (B₀ + V) ^ 2 - B₀ ^ 2 = (2 * bk * δ + δ ^ 2) • outer v v := by
      rw [sq, sq, add_mul, mul_add, mul_add, hB₀V, hVB₀, hV2]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsq, Matrix.mul_smul, hT_ov, smul_zero]
  have hdB2_T : ((B₀ + V) ^ 2 - B₀ ^ 2) * T = 0 := by
    have hsq : (B₀ + V) ^ 2 - B₀ ^ 2 = (2 * bk * δ + δ ^ 2) • outer v v := by
      rw [sq, sq, add_mul, mul_add, mul_add, hB₀V, hVB₀, hV2]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsq, Matrix.smul_mul, hov_T, smul_zero]
  have hc1 : T * ((A₀ + U) * (B₀ + V) * (A₀ + U) - A₀ * B₀ * A₀) * T =
      δ • outer (T *ᵥ (A₀ *ᵥ v)) (T *ᵥ (A₀ *ᵥ v)) := by
    have h1 : T * (A₀ + U) = T * A₀ := by rw [mul_add, hTU, add_zero]
    have h2 : (A₀ + U) * T = A₀ * T := by rw [add_mul, hUT, add_zero]
    have hTA_symm : A₀ * T = (T * A₀)ᵀ := by rw [transpose_mul, hA₀_symm, hT_symm]
    calc T * ((A₀ + U) * (B₀ + V) * (A₀ + U) - A₀ * B₀ * A₀) * T
        = (T * (A₀ + U)) * (B₀ + V) * ((A₀ + U) * T) - (T * A₀) * B₀ * (A₀ * T) := by
          simp only [mul_sub, sub_mul, Matrix.mul_assoc]
      _ = (T * A₀) * (B₀ + V) * (A₀ * T) - (T * A₀) * B₀ * (A₀ * T) := by rw [h1, h2]
      _ = (T * A₀) * V * (A₀ * T) := by simp only [mul_add, add_mul, add_sub_cancel_left]
      _ = δ • ((T * A₀) * outer v v * (T * A₀)ᵀ) := by
          rw [show V = δ • outer v v from rfl, hTA_symm, Matrix.mul_smul, Matrix.smul_mul]
      _ = δ • outer (T *ᵥ (A₀ *ᵥ v)) (T *ᵥ (A₀ *ᵥ v)) := by
          rw [mul_outer_mul_transpose, mulVec_mulVec]
  have hc2 : T * ((B₀ + V) * (A₀ + U) * (B₀ + V) - B₀ * A₀ * B₀) * T =
      δ • outer (T *ᵥ (B₀ *ᵥ u)) (T *ᵥ (B₀ *ᵥ u)) := by
    have h1 : T * (B₀ + V) = T * B₀ := by rw [mul_add, hTV, add_zero]
    have h2 : (B₀ + V) * T = B₀ * T := by rw [add_mul, hVT, add_zero]
    have hTB_symm : B₀ * T = (T * B₀)ᵀ := by rw [transpose_mul, hB₀_symm, hT_symm]
    calc T * ((B₀ + V) * (A₀ + U) * (B₀ + V) - B₀ * A₀ * B₀) * T
        = (T * (B₀ + V)) * (A₀ + U) * ((B₀ + V) * T) - (T * B₀) * A₀ * (B₀ * T) := by
          simp only [mul_sub, sub_mul, Matrix.mul_assoc]
      _ = (T * B₀) * (A₀ + U) * (B₀ * T) - (T * B₀) * A₀ * (B₀ * T) := by rw [h1, h2]
      _ = (T * B₀) * U * (B₀ * T) := by simp only [mul_add, add_mul, add_sub_cancel_left]
      _ = δ • ((T * B₀) * outer u u * (T * B₀)ᵀ) := by
          rw [show U = δ • outer u u from rfl, hTB_symm, Matrix.mul_smul, Matrix.smul_mul]
      _ = δ • outer (T *ᵥ (B₀ *ᵥ u)) (T *ᵥ (B₀ *ᵥ u)) := by
          rw [mul_outer_mul_transpose, mulVec_mulVec]
  have hc3 : T * ((B₀ + V) * (A₀ + U) ^ 2 - B₀ * A₀ ^ 2) * T = 0 := by
    have h1 : T * (B₀ + V) = T * B₀ := by rw [mul_add, hTV, add_zero]
    calc T * ((B₀ + V) * (A₀ + U) ^ 2 - B₀ * A₀ ^ 2) * T
        = (T * (B₀ + V)) * ((A₀ + U) ^ 2 * T) - (T * B₀) * (A₀ ^ 2 * T) := by
          simp only [mul_sub, sub_mul, Matrix.mul_assoc]
      _ = (T * B₀) * (((A₀ + U) ^ 2 - A₀ ^ 2) * T) := by rw [h1, sub_mul, mul_sub]
      _ = 0 := by rw [hdA2_T, mul_zero]
  have hc4 : T * ((A₀ + U) ^ 2 * (B₀ + V) - A₀ ^ 2 * B₀) * T = 0 := by
    have h2 : (B₀ + V) * T = B₀ * T := by rw [add_mul, hVT, add_zero]
    calc T * ((A₀ + U) ^ 2 * (B₀ + V) - A₀ ^ 2 * B₀) * T
        = (T * (A₀ + U) ^ 2) * ((B₀ + V) * T) - (T * A₀ ^ 2) * (B₀ * T) := by
          simp only [mul_sub, sub_mul, Matrix.mul_assoc]
      _ = (T * ((A₀ + U) ^ 2 - A₀ ^ 2)) * (B₀ * T) := by rw [h2, mul_sub, sub_mul]
      _ = 0 := by rw [hT_dA2, zero_mul]
  have hc5 : T * ((A₀ + U) * (B₀ + V) ^ 2 - A₀ * B₀ ^ 2) * T = 0 := by
    have h1 : T * (A₀ + U) = T * A₀ := by rw [mul_add, hTU, add_zero]
    calc T * ((A₀ + U) * (B₀ + V) ^ 2 - A₀ * B₀ ^ 2) * T
        = (T * (A₀ + U)) * ((B₀ + V) ^ 2 * T) - (T * A₀) * (B₀ ^ 2 * T) := by
          simp only [mul_sub, sub_mul, Matrix.mul_assoc]
      _ = (T * A₀) * (((B₀ + V) ^ 2 - B₀ ^ 2) * T) := by rw [h1, sub_mul, mul_sub]
      _ = 0 := by rw [hdB2_T, mul_zero]
  have hc6 : T * ((B₀ + V) ^ 2 * (A₀ + U) - B₀ ^ 2 * A₀) * T = 0 := by
    have h2 : (A₀ + U) * T = A₀ * T := by rw [add_mul, hUT, add_zero]
    calc T * ((B₀ + V) ^ 2 * (A₀ + U) - B₀ ^ 2 * A₀) * T
        = (T * (B₀ + V) ^ 2) * ((A₀ + U) * T) - (T * B₀ ^ 2) * (A₀ * T) := by
          simp only [mul_sub, sub_mul, Matrix.mul_assoc]
      _ = (T * ((B₀ + V) ^ 2 - B₀ ^ 2)) * (A₀ * T) := by rw [h2, mul_sub, sub_mul]
      _ = 0 := by rw [hT_dB2, zero_mul]
  have hcomb : reshetikhinD (A₀ + U) (B₀ + V) - reshetikhinD A₀ B₀ =
      (2 : ℝ) • ((A₀ + U) * (B₀ + V) * (A₀ + U) - A₀ * B₀ * A₀)
      - (2 : ℝ) • ((B₀ + V) * (A₀ + U) * (B₀ + V) - B₀ * A₀ * B₀)
      - ((B₀ + V) * (A₀ + U) ^ 2 - B₀ * A₀ ^ 2)
      - ((A₀ + U) ^ 2 * (B₀ + V) - A₀ ^ 2 * B₀)
      + ((A₀ + U) * (B₀ + V) ^ 2 - A₀ * B₀ ^ 2)
      + ((B₀ + V) ^ 2 * (A₀ + U) - B₀ ^ 2 * A₀) := by
    rw [reshetikhinD_expand, reshetikhinD_expand]
    ext i j; simp only [two_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hdist : ∀ X1 X2 X3 X4 X5 X6 : Matrix (Fin d) (Fin d) ℝ,
      T * ((2 : ℝ) • X1 - (2 : ℝ) • X2 - X3 - X4 + X5 + X6) * T =
      (2 : ℝ) • (T * X1 * T) - (2 : ℝ) • (T * X2 * T) - T * X3 * T - T * X4 * T + T * X5 * T + T * X6 * T := by
    intro X1 X2 X3 X4 X5 X6
    simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hcomb, hdist, hc1, hc2, hc3, hc4, hc5, hc6]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

/-- **Affine component ratio condition (eq. (6))**:
If `δ ≠ 0` and both `b` and `b + δ e_k` satisfy `BlockRC` on block `k` with `e` differing only at `k`,
then there exist `sgn ∈ {1, -1}` and `c_v : ℝ` such that for all `i < k`,
`(B₀ *ᵥ u) i / v i = sgn * b i + c_v`. -/
theorem xxx_affine_ratio {k : ℕ} (F : SymmInvolution (k + 1))
    (b e₀ : Fin (k + 1) → ℝ) (δ η : ℝ) (hδ : δ ≠ 0)
    (ht : |F.mat ⟨k, by omega⟩ ⟨k, by omega⟩| < 1)
    (hvnz : ∀ i : Fin (k + 1), F.mat i ⟨k, by omega⟩ ≠ 0)
    (hrc0 : BlockRC F.mat b e₀)
    (hrc1 : BlockRC F.mat (fun i => b i + if i.val = k then δ else 0)
                          (fun i => e₀ i + if i.val = k then η else 0)) :
    let u : Fin (k + 1) → ℝ := fun i => if i.val = k then 1 else 0
    let v : Fin (k + 1) → ℝ := F.mat *ᵥ u
    let B₀ := F.mat * diagonal b * F.mat
    ∃ (sgn cv : ℝ), (sgn = 1 ∨ sgn = -1) ∧
      ∀ i : Fin (k + 1), i.val < k → (B₀ *ᵥ u) i / v i = sgn * b i + cv := by
  intro u v B₀
  set A₀ := diagonal b
  have hu_unit : u ⬝ᵥ u = 1 := by
    simp only [dotProduct, u, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨k, by omega⟩]
    · simp
    · intro j _ hj; have : j.val ≠ k := fun h => hj (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv_eq : ∀ i, v i = F.mat i ⟨k, by omega⟩ := by
    intro i
    simp only [v, mulVec, dotProduct, u, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨k, by omega⟩]
    · simp
    · intro j _ hj; have : j.val ≠ k := fun h => hj (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv_unit : v ⬝ᵥ v = 1 := by
    have hF2 : (F.mat * F.mat) ⟨k, by omega⟩ ⟨k, by omega⟩ = 1 := by
      rw [F.sq, one_apply_eq]
    have hsym : ∀ j, F.mat ⟨k, by omega⟩ j = F.mat j ⟨k, by omega⟩ := fun j => by
      have := congrFun (congrFun F.symm ⟨k, by omega⟩) j; simpa [transpose_apply] using this.symm
    simp only [dotProduct, hv_eq]
    simpa only [mul_apply, hsym] using hF2
  have huv : u ⬝ᵥ v = F.mat ⟨k, by omega⟩ ⟨k, by omega⟩ := by
    simp only [dotProduct, u, hv_eq, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single ⟨k, by omega⟩]
    · simp
    · intro j _ hj; have : j.val ≠ k := fun h => hj (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hht2 : (u ⬝ᵥ v) ^ 2 ≠ 1 := by
    rw [huv]
    have : (F.mat ⟨k, by omega⟩ ⟨k, by omega⟩) ^ 2 < 1 := by
      have h1 : |F.mat ⟨k, by omega⟩ ⟨k, by omega⟩| < |1| := by rw [abs_one]; exact ht
      simpa using sq_lt_sq.mpr h1
    linarith
  set T := orthoProj2 u v
  have ⟨hTu, hTv⟩ := orthoProj2_mulVec_left u v hu_unit hv_unit hht2
  have hT_symm : Tᵀ = T := orthoProj2_symm u v
  have hA₀u : A₀ *ᵥ u = b ⟨k, by omega⟩ • u := by
    ext i
    simp only [A₀, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, u]
    by_cases hi : i.val = k
    · have heq : i = ⟨k, by omega⟩ := Fin.ext hi
      simp [heq]
    · simp [hi]
  have hB₀v : B₀ *ᵥ v = b ⟨k, by omega⟩ • v := by
    have hFv : F.mat *ᵥ v = u := by
      simp only [v, mulVec_mulVec, F.sq, one_mulVec]
    simp only [B₀, ← mulVec_mulVec, hFv]
    change F.mat *ᵥ (A₀ *ᵥ u) = _
    rw [hA₀u, mulVec_smul]
  have hA1 : diagonal (fun i : Fin (k + 1) => b i + if i.val = k then δ else 0) =
      A₀ + δ • outer u u := by
    ext i j
    simp only [A₀, Matrix.add_apply, Matrix.smul_apply, diagonal_apply, outer, Matrix.of_apply,
      u, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; by_cases hi : i.val = k <;> simp [hi]
    · simp only [hij, ↓reduceIte, zero_add]
      by_cases hi : i.val = k <;> by_cases hj : j.val = k
      · exact absurd (Fin.ext (hi.trans hj.symm)) hij
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
  have hB1 : F.mat * diagonal (fun i : Fin (k + 1) => b i + if i.val = k then δ else 0) * F.mat =
      B₀ + δ • outer v v := by
    rw [hA1, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    simpa only [F.symm] using mul_outer_mul_transpose F.mat u
  have hE1 : diagonal (fun i : Fin (k + 1) => e₀ i + if i.val = k then η else 0) =
      diagonal e₀ + η • outer u u := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply, outer, Matrix.of_apply,
      u, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; by_cases hi : i.val = k <;> simp [hi]
    · simp only [hij, ↓reduceIte, zero_add]
      by_cases hi : i.val = k <;> by_cases hj : j.val = k
      · exact absurd (Fin.ext (hi.trans hj.symm)) hij
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
  have hFE1 : F.mat * diagonal (fun i : Fin (k + 1) => e₀ i + if i.val = k then η else 0) * F.mat =
      F.mat * diagonal e₀ * F.mat + η • outer v v := by
    rw [hE1, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    simpa only [F.symm] using mul_outer_mul_transpose F.mat u
  have hdiff : reshetikhinD (A₀ + δ • outer u u) (B₀ + δ • outer v v) - reshetikhinD A₀ B₀ =
      η • (outer v v - outer u u) := by
    have h1 := hrc1
    unfold BlockRC at h1 hrc0; dsimp only at h1 hrc0
    rw [hB1, hFE1, hA1, hE1] at h1
    rw [h1, hrc0]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcomp := xxx_compression_identity A₀ B₀ T u v (b ⟨k, by omega⟩) δ
    (diagonal_transpose b) (by simp only [B₀, transpose_mul, F.symm, diagonal_transpose, Matrix.mul_assoc])
    hT_symm hu_unit hv_unit hA₀u hB₀v hTu hTv
  dsimp only at hcomp
  rw [hdiff] at hcomp
  have hT_ou : T * outer u u = 0 := by
    ext i j; simp only [Matrix.mul_apply, outer, Matrix.of_apply, Matrix.zero_apply]
    have hi : ∑ r, T i r * u r = 0 := by simpa [mulVec, dotProduct] using congrFun hTu i
    rw [show ∑ r, T i r * (u r * u j) = (∑ r, T i r * u r) * u j by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring, hi, zero_mul]
  have hT_ov : T * outer v v = 0 := by
    ext i j; simp only [Matrix.mul_apply, outer, Matrix.of_apply, Matrix.zero_apply]
    have hi : ∑ r, T i r * v r = 0 := by simpa [mulVec, dotProduct] using congrFun hTv i
    rw [show ∑ r, T i r * (v r * v j) = (∑ r, T i r * v r) * v j by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring, hi, zero_mul]
  have hLHS0 : T * (η • (outer v v - outer u u)) * T = 0 := by
    rw [Matrix.mul_smul, mul_sub, hT_ov, hT_ou, sub_self, smul_zero, zero_mul]
  rw [hLHS0] at hcomp
  have houter_eq : outer (T *ᵥ (A₀ *ᵥ v)) (T *ᵥ (A₀ *ᵥ v)) =
      outer (T *ᵥ (B₀ *ᵥ u)) (T *ᵥ (B₀ *ᵥ u)) :=
    sub_eq_zero.mp ((smul_eq_zero.mp hcomp.symm).resolve_left (mul_ne_zero (by norm_num) hδ))
  rcases (outer_self_eq_iff _ _).mp houter_eq with hpos | hneg
  · have hker : T *ᵥ (B₀ *ᵥ u - A₀ *ᵥ v) = 0 := by rw [mulVec_sub, ← hpos, sub_self]
    rcases orthoProj2_ker_span u v (B₀ *ᵥ u - A₀ *ᵥ v) hker with ⟨cu, cv, hlin⟩
    refine ⟨1, cv, Or.inl rfl, ?_⟩
    intro i hi
    have hci := congrFun hlin i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, A₀, mulVec_diagonal,
      u, show i.val ≠ k by omega, ↓reduceIte, mul_zero, zero_add] at hci
    have hvi : v i ≠ 0 := by rw [hv_eq]; exact hvnz i
    rw [div_eq_iff hvi]; linarith
  · have hker : T *ᵥ (B₀ *ᵥ u + A₀ *ᵥ v) = 0 := by
      rw [mulVec_add, hneg]; simp
    rcases orthoProj2_ker_span u v (B₀ *ᵥ u + A₀ *ᵥ v) hker with ⟨cu, cv, hlin⟩
    refine ⟨-1, cv, Or.inr rfl, ?_⟩
    intro i hi
    have hci := congrFun hlin i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, A₀, mulVec_diagonal,
      u, show i.val ≠ k by omega, ↓reduceIte, mul_zero, zero_add] at hci
    have hvi : v i ≠ 0 := by rw [hv_eq]; exact hvnz i
    rw [div_eq_iff hvi]; linarith

/-! ### Part 2: Rational XXX Braided R-Matrix, Residue Ratios, and Difference-Quotient Bound -/

/-- The rational XXX braided R-matrix eigenvalue on pair spin `j` (line 205):
`ρ_j(z) = ∏_{r = j + 1}^n (r + z) / (r - z)`. -/
noncomputable def rhoXXX (n j : ℕ) (z : ℝ) : ℝ :=
  ∏ r ∈ Finset.Ico (j + 1) (n + 1), ((r : ℝ) + z) / ((r : ℝ) - z)

@[simp] lemma rhoXXX_zero (n j : ℕ) : rhoXXX n j 0 = 1 := by
  simp only [rhoXXX, add_zero, sub_zero]
  refine Finset.prod_eq_one fun r hr => ?_
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have : 1 ≤ r := by have := (Finset.mem_Ico.mp hr).1; omega
    exact_mod_cast (show 0 < r by omega)
  exact div_self (ne_of_gt hr_pos)

/-- Step ratio of `rhoXXX` in the spin index `j`:
`rhoXXX n (j - 1) z = ((j + z) / (j - z)) * rhoXXX n j z`. -/
lemma rhoXXX_step (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) (z : ℝ) :
    rhoXXX n (j - 1) z = (((j : ℝ) + z) / ((j : ℝ) - z)) * rhoXXX n j z := by
  simp only [rhoXXX]
  have hsub : j - 1 + 1 = j := by omega
  rw [hsub]
  have hcons : Finset.Ico j (n + 1) = insert j (Finset.Ico (j + 1) (n + 1)) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hcons, Finset.prod_insert (by simp)]

/-- Exact positivity and nonvanishing of `rhoXXX n (n - i) (n - k + 1)` for `i < k ≤ n`. -/
lemma rhoXXX_at_pole_pos (n k i : ℕ) (hk : k ≤ n) (hi : i < k) :
    0 < rhoXXX n (n - i) ((n - k + 1 : ℕ) : ℝ) := by
  simp only [rhoXXX]
  refine Finset.prod_pos fun r hr => ?_
  have hr1 : n - i + 1 ≤ r := (Finset.mem_Ico.mp hr).1
  have hr_gt : n - k + 1 < r := by omega
  have hr_gt_r : ((n - k + 1 : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast hr_gt
  have hpos1 : (0 : ℝ) < (r : ℝ) + ((n - k + 1 : ℕ) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < (r : ℝ) - ((n - k + 1 : ℕ) : ℝ) := by linarith
  exact div_pos hpos1 hpos2

/-- Derivative of `rhoXXX n j` at `z = 0` equals `2 * (H_n - H_j)` (line 216). -/
theorem hasDerivAt_rhoXXX_zero (n j : ℕ) (hjn : j ≤ n) :
    HasDerivAt (rhoXXX n j) (2 * (harmonic n - harmonic j)) 0 := by
  -- Use logarithmic derivative of finite product (via induction on n - j)
  have hfactor : ∀ r : ℕ, 1 ≤ r →
      HasDerivAt (fun z : ℝ => ((r : ℝ) + z) / ((r : ℝ) - z)) (2 / (r : ℝ)) 0 := by
    intro r hr
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have h1 : HasDerivAt (fun z : ℝ => (r : ℝ) + z) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (r : ℝ)
    have h2 : HasDerivAt (fun z : ℝ => (r : ℝ) - z) (-1) 0 := by
      simpa only [id_eq, zero_sub] using (hasDerivAt_const (0 : ℝ) (r : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
    have hq := h1.div h2 (by simpa using hr_ne)
    convert hq using 1
    field_simp [hr_ne]; ring
  -- Induction on d = n - j
  suffices ∀ d : ℕ, j + d ≤ n →
      HasDerivAt (fun z : ℝ => ∏ r ∈ Finset.Ico (j + 1) (j + d + 1), ((r : ℝ) + z) / ((r : ℝ) - z))
        (2 * (harmonic (j + d) - harmonic j)) 0 by
    have h := this (n - j) (by omega)
    have hadd : j + (n - j) = n := by omega
    rw [hadd] at h
    exact h
  intro d hd
  induction d with
  | zero =>
    simp only [add_zero, Finset.Ico_self, Finset.prod_empty, sub_self, mul_zero]
    exact hasDerivAt_const 0 1
  | succ d ih =>
    have hIco : Finset.Ico (j + 1) (j + (d + 1) + 1) =
        insert (j + d + 1) (Finset.Ico (j + 1) (j + d + 1)) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hfun : (fun z : ℝ => ∏ r ∈ Finset.Ico (j + 1) (j + (d + 1) + 1), ((r : ℝ) + z) / ((r : ℝ) - z)) =
        (fun z : ℝ => (((j + d + 1 : ℕ) : ℝ) + z) / (((j + d + 1 : ℕ) : ℝ) - z) *
          ∏ r ∈ Finset.Ico (j + 1) (j + d + 1), ((r : ℝ) + z) / ((r : ℝ) - z)) := by
      funext z; rw [hIco, Finset.prod_insert (by simp)]
    rw [hfun]
    have hprod_val : (∏ r ∈ Finset.Ico (j + 1) (j + d + 1), ((r : ℝ) + 0) / ((r : ℝ) - 0)) = 1 := by
      refine Finset.prod_eq_one fun r hr => ?_
      have hr_ne : (r : ℝ) ≠ 0 := by
        have := (Finset.mem_Ico.mp hr).1; exact_mod_cast (show r ≠ 0 by omega)
      simp [div_self hr_ne]
    have hf_val : (((j + d + 1 : ℕ) : ℝ) + 0) / (((j + d + 1 : ℕ) : ℝ) - 0) = 1 := by
      rw [add_zero, sub_zero, div_self (by positivity)]
    have hmul := (hfactor (j + d + 1) (by omega)).mul (ih (by omega))
    rw [hprod_val, hf_val, mul_one, one_mul] at hmul
    convert hmul using 1
    rw [show j + (d + 1) = (j + d) + 1 by omega, harmonic_succ]; ring


/-- **Residue-limit formula for `(B₀ u)_i / v_i` (eq. (7), lines 211–221)**:
Given the pole-residue equation at `s + z = m + 1` (valid for small `ε ≠ 0`),
`R_A(m + 1 - ε) * outer v v * R_A(ε) = R_B(ε) * outer u u * R_B(m + 1 - ε)`,
taking `ε → 0` yields `(B₀ u)_i / v_i = C * rhoXXX n (n - i) (m + 1)` with `C ≠ 0`
independent of `i < k`. -/
theorem xxx_residue_ratio_from_ybe {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (F : SymmInvolution (k + 1))
    (hFkk : F.mat ⟨k, by omega⟩ ⟨k, by omega⟩ ≠ 0)
    (hvnz : ∀ i : Fin (k + 1), F.mat i ⟨k, by omega⟩ ≠ 0)
    (hres : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      let m := n - k
      let RA : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
        fun z => diagonal (fun i : Fin (k + 1) => rhoXXX n (n - i.val) z)
      let RB : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun z => F.mat * RA z * F.mat
      let u : Fin (k + 1) → ℝ := fun i => if i.val = k then 1 else 0
      let v : Fin (k + 1) → ℝ := F.mat *ᵥ u
      RA ((m + 1 : ℕ) - ε) * outer v v * RA ε = RB ε * outer u u * RB ((m + 1 : ℕ) - ε)) :
    let b : Fin (k + 1) → ℝ := fun i => (n : ℝ) * (harmonic n - harmonic (n - i.val))
    let u : Fin (k + 1) → ℝ := fun i => if i.val = k then 1 else 0
    let v : Fin (k + 1) → ℝ := F.mat *ᵥ u
    let B₀ := F.mat * diagonal b * F.mat
    ∃ C : ℝ, C ≠ 0 ∧ ∀ i : Fin (k + 1), i.val < k →
      (B₀ *ᵥ u) i / v i = C * rhoXXX n (n - i.val) ((n - k + 1 : ℕ) : ℝ) := by
  intro b u v B₀
  set m := n - k
  let RA : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun z => diagonal (fun i : Fin (k + 1) => rhoXXX n (n - i.val) z)
  let RB : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun z => F.mat * RA z * F.mat
  have hv_eq : ∀ i, v i = F.mat i ⟨k, by omega⟩ := by
    intro i; simp only [v, mulVec, dotProduct, u, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨k, by omega⟩]
    · simp
    · intro j _ hj; have : j.val ≠ k := fun h => hj (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Residue constant L = 2 (m + 1) * rhoXXX n (m + 1) (m + 1) > 0
  set L : ℝ := 2 * ((m + 1 : ℕ) : ℝ) * rhoXXX n (m + 1) ((m + 1 : ℕ) : ℝ)
  have hL_pos : 0 < L := by
    have h1 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
    have h2 : 0 < rhoXXX n (m + 1) ((m + 1 : ℕ) : ℝ) := by
      convert rhoXXX_at_pole_pos n k (k - 1) hkn (by omega) using 2 <;> omega
    exact mul_pos h1 h2
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hC_ne : (n : ℝ) / (2 * L * F.mat ⟨k, by omega⟩ ⟨k, by omega⟩) ≠ 0 := by
    exact div_ne_zero (ne_of_gt hn_pos) (mul_ne_zero (mul_ne_zero (by norm_num) hL_ne) hFkk)
  refine ⟨(n : ℝ) / (2 * L * F.mat ⟨k, by omega⟩ ⟨k, by omega⟩), hC_ne, ?_⟩
  intro i hi
  -- From hres at (i, k) and (k, k), extract the exact ratio identity for all 0 < ε < 1/2:
  -- For any 0 < ε < 1/2, evaluating entry (i, k) and (k, k) of hres ε gives:
  -- (RA(m+1-ε) * v)_i * (v_k * rhoXXX n m ε) = (RB(ε) * u)_i * (RB(m+1-ε) * u)_k
  -- (RA(m+1-ε) * v)_k * (v_k * rhoXXX n m ε) = (RB(ε) * u)_k * (RB(m+1-ε) * u)_k
  -- Cross-multiplying cancels (v_k * rhoXXX n m ε) and (RB(m+1-ε) * u)_k!
  -- Actually, simply take the ratio:
  -- (RB(ε) * u)_i * ((RA(m+1-ε) * v)_k) = (RB(ε) * u)_k * ((RA(m+1-ε) * v)_i)!
  have hcross : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ((RB ε *ᵥ u) i / ε) * (ε * rhoXXX n m ((m + 1 : ℕ) - ε) * v ⟨k, by omega⟩) =
      (RB ε *ᵥ u) ⟨k, by omega⟩ * (rhoXXX n (n - i.val) ((m + 1 : ℕ) - ε) * v i) := by
    intro ε hε0 hε1
    have heq := hres ε hε0 hε1
    have heq_ik := congrFun (congrFun heq i) ⟨k, by omega⟩
    have heq_kk := congrFun (congrFun heq ⟨k, by omega⟩) ⟨k, by omega⟩
    -- Compute (M * outer a b * N) p q = (M *ᵥ a) p * (Nᵀ *ᵥ b) q
    have hmul_outer : ∀ (M N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (a b : Fin (k + 1) → ℝ)
        (p q : Fin (k + 1)),
        (M * outer a b * N) p q = (M *ᵥ a) p * (Nᵀ *ᵥ b) q := by
      intro M N a b p q
      simp only [mul_apply, outer, Matrix.of_apply, mulVec, dotProduct, transpose_apply]
      calc ∑ x, (∑ y, M p y * (a y * b x)) * N x q
          = ∑ x, ((∑ y, M p y * a y) * b x) * N x q := by
            refine Finset.sum_congr rfl fun x _ => ?_
            congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
        _ = (∑ y, M p y * a y) * ∑ x, N x q * b x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hmul_outer, hmul_outer] at heq_ik heq_kk
    have hRAsym : ∀ z, (RA z)ᵀ = RA z := fun z => diagonal_transpose _
    have hRBsym : ∀ z, (RB z)ᵀ = RB z := fun z => by
      simp only [RB, transpose_mul, F.symm, hRAsym, Matrix.mul_assoc]
    rw [hRAsym, hRBsym] at heq_ik heq_kk
    -- Note (RA(ε) *ᵥ v) k = rhoXXX n m ε * v k ≠ 0!
    have hrho_m_pos : 0 < rhoXXX n m ε := by
      simp only [rhoXXX]
      refine Finset.prod_pos fun r hr => ?_
      have hr1 : 1 ≤ r := by have := (Finset.mem_Ico.mp hr).1; omega
      have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      exact div_pos (by linarith) (by linarith)
    have hRAv_k_ne : (RA ε *ᵥ v) ⟨k, by omega⟩ ≠ 0 := by
      simp only [RA, mulVec_diagonal]
      exact mul_ne_zero (ne_of_gt hrho_m_pos) (by rw [hv_eq]; exact hFkk)
    have hRBu_k_ne : (RB ((m + 1 : ℕ) - ε) *ᵥ u) ⟨k, by omega⟩ ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at heq_kk
      have hrho_pole_ne : rhoXXX n m ((m + 1 : ℕ) - ε) ≠ 0 := by
        simp only [rhoXXX]
        refine Finset.prod_ne_zero_iff.mpr fun r hr => ?_
        have hr1 : m + 1 ≤ r := (Finset.mem_Ico.mp hr).1
        have hr_ge : ((m + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have hm_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
        exact div_ne_zero (by linarith) (by linarith)
      have hLHS_ne : (RA ((m + 1 : ℕ) - ε) *ᵥ v) ⟨k, by omega⟩ * (RA ε *ᵥ v) ⟨k, by omega⟩ ≠ 0 := by
        apply mul_ne_zero _ hRAv_k_ne
        simp only [RA, mulVec_diagonal]
        exact mul_ne_zero hrho_pole_ne (by rw [hv_eq]; exact hFkk)
      exact hLHS_ne heq_kk
    have hprod_eq : (RB ε *ᵥ u) i * (RA ((m + 1 : ℕ) - ε) *ᵥ v) ⟨k, by omega⟩ =
        (RB ε *ᵥ u) ⟨k, by omega⟩ * (RA ((m + 1 : ℕ) - ε) *ᵥ v) i := by
      apply mul_right_cancel₀ hRBu_k_ne
      apply mul_right_cancel₀ hRAv_k_ne
      calc (RB ε *ᵥ u) i * (RA ((m + 1 : ℕ) - ε) *ᵥ v) ⟨k, by omega⟩ *
              (RB ((m + 1 : ℕ) - ε) *ᵥ u) ⟨k, by omega⟩ * (RA ε *ᵥ v) ⟨k, by omega⟩
          = ((RB ε *ᵥ u) i * (RB ((m + 1 : ℕ) - ε) *ᵥ u) ⟨k, by omega⟩) *
              ((RA ((m + 1 : ℕ) - ε) *ᵥ v) ⟨k, by omega⟩ * (RA ε *ᵥ v) ⟨k, by omega⟩) := by ring
        _ = ((RA ((m + 1 : ℕ) - ε) *ᵥ v) i * (RA ε *ᵥ v) ⟨k, by omega⟩) *
              ((RB ε *ᵥ u) ⟨k, by omega⟩ * (RB ((m + 1 : ℕ) - ε) *ᵥ u) ⟨k, by omega⟩) := by
            rw [← heq_ik, heq_kk]
        _ = (RB ε *ᵥ u) ⟨k, by omega⟩ * (RA ((m + 1 : ℕ) - ε) *ᵥ v) i *
              (RB ((m + 1 : ℕ) - ε) *ᵥ u) ⟨k, by omega⟩ * (RA ε *ᵥ v) ⟨k, by omega⟩ := by ring
    simp only [RA, mulVec_diagonal] at hprod_eq
    have hε_ne : ε ≠ 0 := ne_of_gt hε0
    have hsub : n - k = m := rfl
    rw [show ((RB ε *ᵥ u) i / ε) * (ε * rhoXXX n m ((m + 1 : ℕ) - ε) * v ⟨k, by omega⟩) =
        (RB ε *ᵥ u) i * (rhoXXX n m ((m + 1 : ℕ) - ε) * v ⟨k, by omega⟩) by field_simp [hε_ne]]
    exact hprod_eq
  -- Now take the limit as ε → 0⁺ of both sides of hcross!
  -- 1. Limit of (RB(ε) *ᵥ u) i / ε as ε → 0⁺ is (2/n) * (B₀ *ᵥ u) i
  have hRB_deriv : ∀ p : Fin (k + 1),
      HasDerivAt (fun ε => (RB ε *ᵥ u) p) ((2 / (n : ℝ)) * (B₀ *ᵥ u) p) 0 := by
    intro p
    have hexp : ∀ ε, (RB ε *ᵥ u) p =
        ∑ r : Fin (k + 1), (F.mat p r * F.mat r ⟨k, by omega⟩) * rhoXXX n (n - r.val) ε := by
      intro ε
      have h1 : (RB ε *ᵥ u) p = (F.mat *ᵥ (RA ε *ᵥ v)) p := by
        simp only [RB, ← mulVec_mulVec]; rfl
      rw [h1]; dsimp only [RA]; simp only [mulVec, dotProduct, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hv_eq]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hexp]
    have hsum : HasDerivAt (fun ε => ∑ r : Fin (k + 1), (F.mat p r * F.mat r ⟨k, by omega⟩) * rhoXXX n (n - r.val) ε)
        (∑ r : Fin (k + 1), (F.mat p r * F.mat r ⟨k, by omega⟩) * (2 * (harmonic n - harmonic (n - r.val)))) 0 := by
      exact HasDerivAt.fun_sum fun r _ => (hasDerivAt_rhoXXX_zero n (n - r.val) (by omega)).const_mul _
    convert hsum using 1
    have h1 : (B₀ *ᵥ u) p = (F.mat *ᵥ (diagonal b *ᵥ v)) p := by
      simp only [B₀, ← mulVec_mulVec]; rfl
    rw [h1]; simp only [mulVec, dotProduct, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hv_eq, b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hn_ne]
  have hRB0_i : (RB 0 *ᵥ u) i = 0 := by
    have hRA0 : RA 0 = 1 := by ext a b; simp [RA, diagonal_apply, one_apply]
    have hRB0 : RB 0 = 1 := by simp [RB, hRA0, F.sq]
    rw [hRB0, one_mulVec]
    simp [u, show i.val ≠ k by omega]
  have hRB0_k : (RB 0 *ᵥ u) ⟨k, by omega⟩ = 1 := by
    have hRA0 : RA 0 = 1 := by ext a b; simp [RA, diagonal_apply, one_apply]
    have hRB0 : RB 0 = 1 := by simp [RB, hRA0, F.sq]
    rw [hRB0, one_mulVec]
    simp [u]
  have hlim_RB_i : Tendsto (fun ε => (RB ε *ᵥ u) i / ε) (𝓝[>] 0) (𝓝 ((2 / (n : ℝ)) * (B₀ *ᵥ u) i)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp (hRB_deriv i)).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hx))
    convert h using 1; funext ε; simp [slope_def_field, hRB0_i]
  have hlim_RB_k : Tendsto (fun ε => (RB ε *ᵥ u) ⟨k, by omega⟩) (𝓝[>] 0) (𝓝 1) := by
    have h := (hRB_deriv ⟨k, by omega⟩).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [hRB0_k] using h
  -- 2. Limit of ε * rhoXXX n m (m + 1 - ε) as ε → 0⁺ is L = 2 (m + 1) * rhoXXX n (m + 1) (m + 1)
  have hcont_rho : ∀ j : ℕ, m + 1 ≤ j → j ≤ n →
      ContinuousAt (fun ε : ℝ => rhoXXX n j ((m + 1 : ℕ) - ε)) 0 := by
    intro j hj1 hjn
    simp only [rhoXXX]
    refine tendsto_finsetProd _ fun r hr => ?_
    have hr1 : j + 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hr_gt : ((m + 1 : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast (show m + 1 < r by omega)
    have hden_ne : (r : ℝ) - (((m + 1 : ℕ) : ℝ) - 0) ≠ 0 := by linarith
    exact (continuousAt_const.add (continuousAt_const.sub continuousAt_id)).div
      (continuousAt_const.sub (continuousAt_const.sub continuousAt_id)) hden_ne
  have hlim_pole : Tendsto (fun ε : ℝ => ε * rhoXXX n m ((m + 1 : ℕ) - ε) * v ⟨k, by omega⟩)
      (𝓝[>] 0) (𝓝 (L * v ⟨k, by omega⟩)) := by
    have heq_fn : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ε * rhoXXX n m ((m + 1 : ℕ) - ε) * v ⟨k, by omega⟩ =
        (2 * ((m + 1 : ℕ) : ℝ) - ε) * rhoXXX n (m + 1) ((m + 1 : ℕ) - ε) * v ⟨k, by omega⟩ := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hstep := rhoXXX_step n (m + 1) (by omega) (by omega) ((m + 1 : ℕ) - ε)
      simp only [Nat.add_sub_cancel] at hstep
      rw [hstep]
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      have hsimp : (((m + 1 : ℕ) : ℝ) - (((m + 1 : ℕ) : ℝ) - ε)) = ε := by ring
      rw [hsimp]
      field_simp [hε_ne]
      ring
    refine Tendsto.congr' (EventuallyEq.symm heq_fn) ?_
    have h1 : Tendsto (fun ε : ℝ => 2 * ((m + 1 : ℕ) : ℝ) - ε) (𝓝[>] (0 : ℝ)) (𝓝 (2 * ((m + 1 : ℕ) : ℝ))) := by
      have hsub := (tendsto_const_nhds (x := 2 * ((m + 1 : ℕ) : ℝ)) (f := 𝓝[>] (0 : ℝ))).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
      simpa only [id_eq, sub_zero] using hsub
    have h2 : Tendsto (fun ε : ℝ => rhoXXX n (m + 1) ((m + 1 : ℕ) - ε)) (𝓝[>] 0)
        (𝓝 (rhoXXX n (m + 1) ((m + 1 : ℕ) : ℝ))) := by
      simpa using (hcont_rho (m + 1) le_rfl (by omega)).tendsto.mono_left nhdsWithin_le_nhds
    exact (h1.mul h2).mul tendsto_const_nhds
  have hlim_rho_i : Tendsto (fun ε : ℝ => rhoXXX n (n - i.val) ((m + 1 : ℕ) - ε) * v i)
      (𝓝[>] 0) (𝓝 (rhoXXX n (n - i.val) ((m + 1 : ℕ) : ℝ) * v i)) := by
    have h := (hcont_rho (n - i.val) (by omega) (by omega)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h.mul tendsto_const_nhds
  -- Combine limits via tendsto_nhds_unique!
  have hLHS_lim := hlim_RB_i.mul hlim_pole
  have hRHS_lim := hlim_RB_k.mul hlim_rho_i
  have hev : (fun ε => ((RB ε *ᵥ u) i / ε) * (ε * rhoXXX n m ((m + 1 : ℕ) - ε) * v ⟨k, by omega⟩)) =ᶠ[𝓝[>] 0]
      (fun ε => (RB ε *ᵥ u) ⟨k, by omega⟩ * (rhoXXX n (n - i.val) ((m + 1 : ℕ) - ε) * v i)) := by
    have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with ε hε
    exact hcross ε hε.1 hε.2
  have hlim_eq : ((2 / (n : ℝ)) * (B₀ *ᵥ u) i) * (L * v ⟨k, by omega⟩) =
      1 * (rhoXXX n (n - i.val) ((m + 1 : ℕ) : ℝ) * v i) :=
    tendsto_nhds_unique (hLHS_lim.congr' hev) hRHS_lim
  rw [hv_eq ⟨k, by omega⟩] at hlim_eq
  have hvi_ne : v i ≠ 0 := by rw [hv_eq]; exact hvnz i
  rw [div_eq_iff hvi_ne]
  have h2L : 2 * L * F.mat ⟨k, by omega⟩ ⟨k, by omega⟩ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hL_ne) hFkk
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  apply mul_left_cancel₀ h2L
  apply mul_left_cancel₀ (show (2 / (n : ℝ)) ≠ 0 by exact div_ne_zero (by norm_num) hn_ne)
  calc (2 / (n : ℝ)) * (2 * L * F.mat ⟨k, by omega⟩ ⟨k, by omega⟩ * (B₀ *ᵥ u) i)
      = 2 * ((2 / (n : ℝ)) * (B₀ *ᵥ u) i * (L * F.mat ⟨k, by omega⟩ ⟨k, by omega⟩)) := by ring
    _ = 2 * (1 * (rhoXXX n (n - i.val) ((m + 1 : ℕ) : ℝ) * v i)) := by rw [hlim_eq]
    _ = (2 / (n : ℝ)) * (2 * L * F.mat ⟨k, by omega⟩ ⟨k, by omega⟩ *
          ((n : ℝ) / (2 * L * F.mat ⟨k, by omega⟩ ⟨k, by omega⟩) *
            rhoXXX n (n - i.val) ((m + 1 : ℕ) : ℝ) * v i)) := by
        field_simp [h2L, hn_ne]

/-! ### Part 3: Strict Difference-Quotient Inequality and Lemma 3 (`xxx_rigidity`) -/

/-- Exact ratio `(T₂ - T₁) / (T₁ - T₀) = (2n - k + 1) / (k - 2) > n / (n - 1) = (b₂ - b₁) / (b₁ - b₀)`
for all `3 ≤ k ≤ n` (lines 222–228). -/
theorem xxx_diff_quotient_contradiction (n k : ℕ) (hk : 3 ≤ k) (hkn : k ≤ n)
    (C sgn cv : ℝ) (hC : C ≠ 0) (_hsgn : sgn = 1 ∨ sgn = -1)
    (h0 : C * rhoXXX n n ((n - k + 1 : ℕ) : ℝ) = sgn * ((n : ℝ) * (harmonic n - harmonic n)) + cv)
    (h1 : C * rhoXXX n (n - 1) ((n - k + 1 : ℕ) : ℝ) =
      sgn * ((n : ℝ) * (harmonic n - harmonic (n - 1))) + cv)
    (h2 : C * rhoXXX n (n - 2) ((n - k + 1 : ℕ) : ℝ) =
      sgn * ((n : ℝ) * (harmonic n - harmonic (n - 2))) + cv) :
    False := by
  set z : ℝ := ((n - k + 1 : ℕ) : ℝ)
  have hT0 : rhoXXX n n z = 1 := by simp [rhoXXX]
  have hT1 : rhoXXX n (n - 1) z = ((n : ℝ) + z) / ((n : ℝ) - z) := by
    have := rhoXXX_step n n (by omega) le_rfl z
    rw [hT0, mul_one] at this; exact this
  have hT2 : rhoXXX n (n - 2) z =
      (((n - 1 : ℕ) : ℝ) + z) / (((n - 1 : ℕ) : ℝ) - z) * (((n : ℝ) + z) / ((n : ℝ) - z)) := by
    have := rhoXXX_step n (n - 1) (by omega) (by omega) z
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub, hT1] at this; exact this
  have hb0 : (n : ℝ) * (harmonic n - harmonic n) = 0 := by ring
  have hb1 : (n : ℝ) * (harmonic n - harmonic (n - 1)) = 1 := by
    have hhn : harmonic n = harmonic (n - 1) + 1 / (n : ℝ) := by
      have := harmonic_succ (n - 1)
      rw [show n - 1 + 1 = n by omega] at this
      exact this
    rw [hhn]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hn_ne]; ring
  have hb2 : (n : ℝ) * (harmonic n - harmonic (n - 2)) = (2 * (n : ℝ) - 1) / ((n : ℝ) - 1) := by
    have hhn1 : harmonic n = harmonic (n - 1) + 1 / (n : ℝ) := by
      have := harmonic_succ (n - 1); rw [show n - 1 + 1 = n by omega] at this; exact this
    have hhn2 : harmonic (n - 1) = harmonic (n - 2) + 1 / ((n - 1 : ℕ) : ℝ) := by
      have := harmonic_succ (n - 2); rw [show n - 2 + 1 = n - 1 by omega] at this; exact this
    rw [hhn1, hhn2]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
      linarith
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    field_simp [hn_ne, hn1_ne]; ring
  rw [hT0, hb0] at h0
  rw [hT1, hb1] at h1
  rw [hT2, hb2] at h2
  -- From h0, h1, h2: (T2 - T1) = (b2 - b1) * (T1 - T0), since b1 - b0 = 1!
  have hrel : C * (rhoXXX n (n - 2) z - rhoXXX n (n - 1) z) =
      ((2 * (n : ℝ) - 1) / ((n : ℝ) - 1) - 1) * (C * (rhoXXX n (n - 1) z - 1)) := by
    rw [hT2, hT1]
    have hdiff1 : C * (((n : ℝ) + z) / ((n : ℝ) - z) - 1) = sgn := by linarith
    have hdiff2 : C * ((((n - 1 : ℕ) : ℝ) + z) / (((n - 1 : ℕ) : ℝ) - z) *
        (((n : ℝ) + z) / ((n : ℝ) - z)) - ((n : ℝ) + z) / ((n : ℝ) - z)) =
        sgn * ((2 * (n : ℝ) - 1) / ((n : ℝ) - 1) - 1) := by linarith
    rw [hdiff1, hdiff2]; ring
  have hrel' : (((n - 1 : ℕ) : ℝ) + z) / (((n - 1 : ℕ) : ℝ) - z) * (((n : ℝ) + z) / ((n : ℝ) - z)) -
      ((n : ℝ) + z) / ((n : ℝ) - z) =
      ((2 * (n : ℝ) - 1) / ((n : ℝ) - 1) - 1) * (((n : ℝ) + z) / ((n : ℝ) - z) - 1) := by
    rw [hT2, hT1] at hrel
    apply mul_left_cancel₀ hC
    linarith
  -- Clear denominators using z = n - k + 1
  have hz_eq : z = (n : ℝ) - (k : ℝ) + 1 := by
    simp only [z]
    rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]
  have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk2_ne : (k : ℝ) - 2 ≠ 0 := by linarith
  rw [hcast1, hz_eq] at hrel'
  have hnz1 : (n : ℝ) - ((n : ℝ) - (k : ℝ) + 1) = (k : ℝ) - 1 := by ring
  have hnz2 : (n : ℝ) - 1 - ((n : ℝ) - (k : ℝ) + 1) = (k : ℝ) - 2 := by ring
  rw [hnz1, hnz2] at hrel'
  -- Multiply by (k - 1) * (k - 2) * (n - 1)
  have hclear : (k : ℝ) - 1 ≠ 0 ∧ (k : ℝ) - 2 ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 := ⟨hk1_ne, hk2_ne, hn1_ne⟩
  have hpoly : ((n : ℝ) - 1) * (2 * (n : ℝ) - (k : ℝ) + 1) * (2 * ((n : ℝ) - (k : ℝ) + 1)) =
      (n : ℝ) * ((k : ℝ) - 2) * (2 * ((n : ℝ) - (k : ℝ) + 1)) := by
    have hD : ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((n : ℝ) - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hk1_ne hk2_ne) hn1_ne
    have hmul := congrArg (fun x => ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((n : ℝ) - 1) * x) hrel'
    have hlhs : ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((n : ℝ) - 1) *
        (((n : ℝ) - 1 + ((n : ℝ) - (k : ℝ) + 1)) / ((k : ℝ) - 2) *
          (((n : ℝ) + ((n : ℝ) - (k : ℝ) + 1)) / ((k : ℝ) - 1)) -
          ((n : ℝ) + ((n : ℝ) - (k : ℝ) + 1)) / ((k : ℝ) - 1)) =
        ((n : ℝ) - 1) * (2 * (n : ℝ) - (k : ℝ) + 1) * (2 * ((n : ℝ) - (k : ℝ) + 1)) := by
      field_simp [hk1_ne, hk2_ne, hn1_ne]; ring
    have hrhs : ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((n : ℝ) - 1) *
        (((2 * (n : ℝ) - 1) / ((n : ℝ) - 1) - 1) *
          (((n : ℝ) + ((n : ℝ) - (k : ℝ) + 1)) / ((k : ℝ) - 1) - 1)) =
        (n : ℝ) * ((k : ℝ) - 2) * (2 * ((n : ℝ) - (k : ℝ) + 1)) := by
      field_simp [hk1_ne, hk2_ne, hn1_ne]; ring
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hpos_fac : 2 * ((n : ℝ) - (k : ℝ) + 1) > 0 := by linarith
  have heq_main : ((n : ℝ) - 1) * (2 * (n : ℝ) - (k : ℝ) + 1) = (n : ℝ) * ((k : ℝ) - 2) :=
    mul_right_cancel₀ (ne_of_gt hpos_fac) hpoly
  -- Strict inequality: (n - 1)(2n - k + 1) - n(k - 2) = 2n(n - k) + n + k - 1 > 0!
  nlinarith

/-- **Single induction step of Lemma 3 (lines 195–229)**:
For `3 ≤ k ≤ n`, if the deficit spectrum agrees with `a_i^{XXX} = n (H_n - H_{n-i})` for `i < k`,
and block `k` satisfies `BlockRC` (with the rational XXX braided R-matrix satisfying the pole-residue
identity at `s + z = n - k + 1`), then `a_k = n (H_n - H_{n-k})`. -/
theorem xxx_rigidity_step {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (F : SymmInvolution (k + 1))
    (hFkk_lt : |F.mat ⟨k, by omega⟩ ⟨k, by omega⟩| < 1)
    (hFkk_ne : F.mat ⟨k, by omega⟩ ⟨k, by omega⟩ ≠ 0)
    (hvnz : ∀ i : Fin (k + 1), F.mat i ⟨k, by omega⟩ ≠ 0)
    (a e e₀ : Fin (k + 1) → ℝ)
    (hprev_a : ∀ i : Fin (k + 1), i.val < k → a i = (n : ℝ) * (harmonic n - harmonic (n - i.val)))
    (hprev_e : ∀ i : Fin (k + 1), i.val < k → e i = e₀ i)
    (hrc0 : BlockRC F.mat (fun i : Fin (k + 1) => (n : ℝ) * (harmonic n - harmonic (n - i.val))) e₀)
    (hrc1 : BlockRC F.mat a e)
    (hres : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      let m := n - k
      let RA : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
        fun z => diagonal (fun i : Fin (k + 1) => rhoXXX n (n - i.val) z)
      let RB : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun z => F.mat * RA z * F.mat
      let u : Fin (k + 1) → ℝ := fun i => if i.val = k then 1 else 0
      let v : Fin (k + 1) → ℝ := F.mat *ᵥ u
      RA ((m + 1 : ℕ) - ε) * outer v v * RA ε = RB ε * outer u u * RB ((m + 1 : ℕ) - ε)) :
    a ⟨k, by omega⟩ = (n : ℝ) * (harmonic n - harmonic (n - k)) := by
  by_contra hne
  set b : Fin (k + 1) → ℝ := fun i => (n : ℝ) * (harmonic n - harmonic (n - i.val))
  set δ : ℝ := a ⟨k, by omega⟩ - b ⟨k, by omega⟩
  set η : ℝ := e ⟨k, by omega⟩ - e₀ ⟨k, by omega⟩
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
  have ha_eq : a = fun i => b i + if i.val = k then δ else 0 := by
    funext i
    by_cases hi : i.val = k
    · have : i = ⟨k, by omega⟩ := Fin.ext hi
      rw [this]; simp [δ]
    · simp only [hi, ↓reduceIte, add_zero]
      exact hprev_a i (by omega)
  have he_eq : e = fun i => e₀ i + if i.val = k then η else 0 := by
    funext i
    by_cases hi : i.val = k
    · have : i = ⟨k, by omega⟩ := Fin.ext hi
      rw [this]; simp [η]
    · simp only [hi, ↓reduceIte, add_zero]
      exact hprev_e i (by omega)
  rw [ha_eq, he_eq] at hrc1
  rcases xxx_affine_ratio F b e₀ δ η hδ hFkk_lt hvnz hrc0 hrc1 with ⟨sgn, cv, hsgn, haff⟩
  rcases xxx_residue_ratio_from_ybe hk hkn F hFkk_ne hvnz hres with ⟨C, hC, hrat⟩
  have h0 := (hrat ⟨0, by omega⟩ (by dsimp; omega)).symm.trans (haff ⟨0, by omega⟩ (by dsimp; omega))
  have h1 := (hrat ⟨1, by omega⟩ (by dsimp; omega)).symm.trans (haff ⟨1, by omega⟩ (by dsimp; omega))
  have h2 := (hrat ⟨2, by omega⟩ (by dsimp; omega)).symm.trans (haff ⟨2, by omega⟩ (by dsimp; omega))
  exact xxx_diff_quotient_contradiction n k hk hkn C sgn cv hC hsgn h0 h1 h2

end AllSpin
