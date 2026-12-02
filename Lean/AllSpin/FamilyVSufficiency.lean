import AllSpin.BlockAlgebra
import AllSpin.Racah
import Mathlib.Tactic

/-!
# AllSpin.FamilyVSufficiency

Exact integer-scaled factorization bridge for Wigner `6j` recoupling matrices `F = D M D`
(where `D = diag(√(wZ / Dw))` with `wZ_i > 0`, `Dw > 0`, and `M` is an integer symmetric matrix):
1. Proves `F^2 = 1` and `BlockRC F a e` over `ℝ` directly from pure `ℤ` matrix equalities
   (checked by Lean's kernel `decide` over `ℤ` in milliseconds — pure kernel `decide` only,
   zero custom axioms).
2. Proves the exact `n = 4, J = 1` lower-sector `SymmInvolution 3` with diagonal `(1/5, 1/2, 3/10)`
   (closing `SpinRecouplingData.F_n4_J1`).
3. Proves full-sector sufficiency of **Family V** (`n = 6`, spin-3 `G₂` model) across
   ALL 10 total-spin sectors `J ∈ {0, 1, …, 9}` of `V_3^{\otimes 3}`,
   closing `E01-V` unconditionally!
-/

open Matrix BigOperators Finset

namespace AllSpin

/-! ## 1. Pure Integer-Scaled Factorization Bridge (`F = D M D`) -/

/-- Sum over `0..m-1` in `ℤ` (pure structural recursion, kernel-reducible in milliseconds). -/
def sumZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => sumZ f k + f k

lemma sumZ_eq_finset {m : ℕ} (f : Fin m → ℤ) :
    sumZ (fun k => if hk : k < m then f ⟨k, hk⟩ else 0) m = ∑ k : Fin m, f k := by
  have h1 : ∀ n (g : ℕ → ℤ), sumZ g n = ∑ k ∈ Finset.range n, g k := by
    intro n g
    induction n with
    | zero => simp [sumZ]
    | succ n ih => simp [sumZ, Finset.sum_range_succ, ih]
  rw [h1, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _; simp [k.isLt]

/-- Real recoupling matrix `F = diag(√(wZ / Dw)) * M * diag(√(wZ / Dw))`. -/
noncomputable def intFactorMat {m : ℕ} (Dw : ℤ) (wZ : Fin m → ℤ) (MZ : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin m) (Fin m) ℝ :=
  diagonal (fun i => Real.sqrt ((wZ i : ℝ) / (Dw : ℝ))) *
    MZ.map (Int.cast : ℤ → ℝ) *
    diagonal (fun i => Real.sqrt ((wZ i : ℝ) / (Dw : ℝ)))

lemma intFactorMat_symm {m : ℕ} (Dw : ℤ) (wZ : Fin m → ℤ) (MZ : Matrix (Fin m) (Fin m) ℤ)
    (hM : MZᵀ = MZ) : (intFactorMat Dw wZ MZ)ᵀ = intFactorMat Dw wZ MZ := by
  unfold intFactorMat
  rw [transpose_mul, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  have hMt : (MZ.map (Int.cast : ℤ → ℝ))ᵀ = MZ.map (Int.cast : ℤ → ℝ) := by
    ext i j; simp only [transpose_apply, map_apply]; congr 1
    exact congrFun (congrFun hM i) j
  rw [hMt]

lemma intFactorMat_sq {m : ℕ} (Dw : ℤ) (wZ : Fin m → ℤ) (MZ : Matrix (Fin m) (Fin m) ℤ)
    (hDw : 0 < Dw) (hw : ∀ i, 0 < wZ i)
    (hinv : ∀ i j : Fin m,
      sumZ (fun k => if hk : k < m then MZ i ⟨k, hk⟩ * wZ ⟨k, hk⟩ * MZ ⟨k, hk⟩ j else 0) m * wZ i =
      if i = j then Dw ^ 2 else 0) :
    intFactorMat Dw wZ MZ * intFactorMat Dw wZ MZ = 1 := by
  have hDwR : (0 : ℝ) < (Dw : ℝ) := Int.cast_pos.mpr hDw
  have hwR : ∀ i, (0 : ℝ) < (wZ i : ℝ) := fun i => Int.cast_pos.mpr (hw i)
  ext i j
  rw [mul_apply, one_apply]
  have hF : ∀ x y, intFactorMat Dw wZ MZ x y =
      Real.sqrt ((wZ x : ℝ) / (Dw : ℝ)) * (MZ x y : ℝ) * Real.sqrt ((wZ y : ℝ) / (Dw : ℝ)) := by
    intro x y; simp [intFactorMat, diagonal_mul, mul_diagonal]
  simp_rw [hF]
  have hsum :
      (∑ k : Fin m,
        (Real.sqrt ((wZ i : ℝ) / (Dw : ℝ)) * (MZ i k : ℝ) * Real.sqrt ((wZ k : ℝ) / (Dw : ℝ))) *
        (Real.sqrt ((wZ k : ℝ) / (Dw : ℝ)) * (MZ k j : ℝ) * Real.sqrt ((wZ j : ℝ) / (Dw : ℝ)))) =
      Real.sqrt ((wZ i : ℝ) / (Dw : ℝ)) *
        (((∑ k : Fin m, (MZ i k : ℝ) * (wZ k : ℝ) * (MZ k j : ℝ)) / (Dw : ℝ)) *
          Real.sqrt ((wZ j : ℝ) / (Dw : ℝ))) := by
    rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    have hsq : Real.sqrt ((wZ k : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ k : ℝ) / (Dw : ℝ)) =
        (wZ k : ℝ) / (Dw : ℝ) := Real.mul_self_sqrt (div_nonneg (le_of_lt (hwR k)) (le_of_lt hDwR))
    calc (Real.sqrt ((wZ i : ℝ) / (Dw : ℝ)) * (MZ i k : ℝ) * Real.sqrt ((wZ k : ℝ) / (Dw : ℝ))) *
          (Real.sqrt ((wZ k : ℝ) / (Dw : ℝ)) * (MZ k j : ℝ) * Real.sqrt ((wZ j : ℝ) / (Dw : ℝ)))
        = Real.sqrt ((wZ i : ℝ) / (Dw : ℝ)) * (MZ i k : ℝ) *
          (Real.sqrt ((wZ k : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ k : ℝ) / (Dw : ℝ))) *
          (MZ k j : ℝ) * Real.sqrt ((wZ j : ℝ) / (Dw : ℝ)) := by ring
      _ = Real.sqrt ((wZ i : ℝ) / (Dw : ℝ)) * (MZ i k : ℝ) * ((wZ k : ℝ) / (Dw : ℝ)) *
          (MZ k j : ℝ) * Real.sqrt ((wZ j : ℝ) / (Dw : ℝ)) := by rw [hsq]
      _ = Real.sqrt ((wZ i : ℝ) / (Dw : ℝ)) *
          ((MZ i k : ℝ) * (wZ k : ℝ) * (MZ k j : ℝ) / (Dw : ℝ) *
            Real.sqrt ((wZ j : ℝ) / (Dw : ℝ))) := by ring
  rw [hsum]
  have hcast := congrArg (Int.cast : ℤ → ℝ) (hinv i j)
  rw [sumZ_eq_finset (f := fun k : Fin m => MZ i k * wZ k * MZ k j)] at hcast
  push_cast at hcast
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl] at hcast ⊢
    have hsum_val : (∑ k : Fin m, (MZ i k : ℝ) * (wZ k : ℝ) * (MZ k i : ℝ)) =
        (Dw : ℝ) ^ 2 / (wZ i : ℝ) := by
      rw [eq_div_iff (ne_of_gt (hwR i))]; exact hcast
    rw [hsum_val]
    have hsq : Real.sqrt ((wZ i : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ i : ℝ) / (Dw : ℝ)) =
        (wZ i : ℝ) / (Dw : ℝ) := Real.mul_self_sqrt (div_nonneg (le_of_lt (hwR i)) (le_of_lt hDwR))
    calc Real.sqrt ((wZ i : ℝ) / (Dw : ℝ)) * (((Dw : ℝ) ^ 2 / (wZ i : ℝ) / (Dw : ℝ)) *
          Real.sqrt ((wZ i : ℝ) / (Dw : ℝ)))
        = (Real.sqrt ((wZ i : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ i : ℝ) / (Dw : ℝ))) *
          ((Dw : ℝ) ^ 2 / (wZ i : ℝ) / (Dw : ℝ)) := by ring
      _ = ((wZ i : ℝ) / (Dw : ℝ)) * ((Dw : ℝ) ^ 2 / (wZ i : ℝ) / (Dw : ℝ)) := by rw [hsq]
      _ = 1 := by field_simp [ne_of_gt hDwR, ne_of_gt (hwR i)]
  · rw [if_neg hij] at hcast ⊢
    have hsum0 : (∑ k : Fin m, (MZ i k : ℝ) * (wZ k : ℝ) * (MZ k j : ℝ)) = 0 := by
      rcases mul_eq_zero.mp hcast with h0 | h0
      · exact h0
      · exact absurd h0 (ne_of_gt (hwR i))
    rw [hsum0]; ring

/-- Pure integer-scaled `BlockRC` theorem: if `MZ`, `wZ`, `aZ`, `eZ`, `BZ`, `B2Z` satisfy
the exact `ℤ` identities (checked by `decide`), then `BlockRC (intFactorMat Dw wZ MZ) a e`
holds over `ℝ`! -/
theorem intFactor_blockRC {m : ℕ} (Dw Da De : ℤ) (wZ aZ eZ : Fin m → ℤ)
    (MZ BZ B2Z : Matrix (Fin m) (Fin m) ℤ)
    (hDw : 0 < Dw) (hDa : 0 < Da) (hDe : 0 < De) (hw : ∀ i, 0 < wZ i)
    (hinv : ∀ i j : Fin m,
      sumZ (fun k => if hk : k < m then MZ i ⟨k, hk⟩ * wZ ⟨k, hk⟩ * MZ ⟨k, hk⟩ j else 0) m * wZ i =
      if i = j then Dw ^ 2 else 0)
    (hB : ∀ i j : Fin m,
      sumZ (fun k => if hk : k < m then MZ i ⟨k, hk⟩ * wZ ⟨k, hk⟩ * aZ ⟨k, hk⟩ * MZ ⟨k, hk⟩ j else 0) m =
      BZ i j)
    (hB2 : ∀ i j : Fin m,
      sumZ (fun k => if hk : k < m then MZ i ⟨k, hk⟩ * wZ ⟨k, hk⟩ * (aZ ⟨k, hk⟩ ^ 2) * MZ ⟨k, hk⟩ j else 0) m =
      B2Z i j)
    (hRC : ∀ i j : Fin m,
      let t_aba := aZ i * BZ i j * aZ j
      let t_bab := sumZ (fun k => if hk : k < m then BZ i ⟨k, hk⟩ * wZ ⟨k, hk⟩ * aZ ⟨k, hk⟩ * BZ ⟨k, hk⟩ j else 0) m
      let t_ba2 := BZ i j * aZ j ^ 2
      let t_a2b := aZ i ^ 2 * BZ i j
      let t_ab2 := aZ i * B2Z i j
      let t_b2a := B2Z i j * aZ j
      let t_me := sumZ (fun k => if hk : k < m then MZ i ⟨k, hk⟩ * wZ ⟨k, hk⟩ * eZ ⟨k, hk⟩ * MZ ⟨k, hk⟩ j else 0) m
      (Dw ^ 2 * De * wZ i) * (2 * t_aba - t_ba2 - t_a2b + t_ab2 + t_b2a) - 2 * De * wZ i * t_bab =
      (Dw ^ 2 * Da ^ 3 * wZ i) * t_me - (if i = j then Dw ^ 4 * Da ^ 3 * eZ i else 0)) :
    BlockRC (intFactorMat Dw wZ MZ)
      (fun i => (aZ i : ℝ) / (Da : ℝ)) (fun i => (eZ i : ℝ) / (De : ℝ)) := by
  have hDwR : (Dw : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hDw)
  have hDaR : (Da : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hDa)
  have hDeR : (De : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hDe)
  have hwR : ∀ i, (0 : ℝ) < (wZ i : ℝ) := fun i => Int.cast_pos.mpr (hw i)
  have hF2 : intFactorMat Dw wZ MZ * intFactorMat Dw wZ MZ = 1 :=
    intFactorMat_sq Dw wZ MZ hDw hw hinv
  set F := intFactorMat Dw wZ MZ
  set a : Fin m → ℝ := fun i => (aZ i : ℝ) / (Da : ℝ)
  set e : Fin m → ℝ := fun i => (eZ i : ℝ) / (De : ℝ)
  set s : Fin m → ℝ := fun i => Real.sqrt ((wZ i : ℝ) / (Dw : ℝ))
  have hs2 : ∀ i, s i * s i = (wZ i : ℝ) / (Dw : ℝ) := fun i =>
    Real.mul_self_sqrt (div_nonneg (le_of_lt (hwR i)) (le_of_lt (Int.cast_pos.mpr hDw)))
  have hF_apply : ∀ i j, F i j = s i * (MZ i j : ℝ) * s j := fun i j => by
    simp [F, intFactorMat, s, diagonal_mul, mul_diagonal]
  -- Entrywise formulas for B = F * diag(a) * F, B^2 = F * diag(a^2) * F, F * diag(e) * F
  have hB_apply : ∀ i j, (F * diagonal a * F) i j = s i * ((BZ i j : ℝ) / ((Dw : ℝ) * (Da : ℝ))) * s j := by
    intro i j
    rw [mul_apply]; simp only [mul_diagonal, hF_apply]
    have hcast := congrArg (Int.cast : ℤ → ℝ) (hB i j)
    rw [sumZ_eq_finset (f := fun k : Fin m => MZ i k * wZ k * aZ k * MZ k j)] at hcast
    push_cast at hcast
    rw [← hcast, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    have hk := hs2 k
    calc s i * (MZ i k : ℝ) * s k * a k * (s k * (MZ k j : ℝ) * s j)
        = s i * (MZ i k : ℝ) * (s k * s k) * ((aZ k : ℝ) / (Da : ℝ)) * (MZ k j : ℝ) * s j := by
          dsimp [a]; ring
      _ = s i * (MZ i k : ℝ) * ((wZ k : ℝ) / (Dw : ℝ)) * ((aZ k : ℝ) / (Da : ℝ)) * (MZ k j : ℝ) * s j := by
          rw [hk]
      _ = s i * ((MZ i k : ℝ) * (wZ k : ℝ) * (aZ k : ℝ) * (MZ k j : ℝ) / ((Dw : ℝ) * (Da : ℝ))) * s j := by
          ring
  have hB2_apply : ∀ i j, ((F * diagonal a * F) ^ 2) i j =
      s i * ((B2Z i j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 2)) * s j := by
    intro i j
    have hsq : (F * diagonal a * F) ^ 2 = F * diagonal (fun k => a k ^ 2) * F := by
      calc (F * diagonal a * F) ^ 2 = F * diagonal a * (F * F) * diagonal a * F := by
            rw [sq]; simp only [Matrix.mul_assoc]
        _ = F * (diagonal a * diagonal a) * F := by
            rw [hF2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = F * diagonal (fun k => a k ^ 2) * F := by
            congr 2; ext x y; simp only [diagonal_mul_diagonal, diagonal_apply]; by_cases h : x = y <;> simp [h, sq]
    rw [hsq]
    rw [mul_apply]; simp only [mul_diagonal, hF_apply]
    have hcast := congrArg (Int.cast : ℤ → ℝ) (hB2 i j)
    rw [sumZ_eq_finset (f := fun k : Fin m => MZ i k * wZ k * aZ k ^ 2 * MZ k j)] at hcast
    push_cast at hcast
    rw [← hcast, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    have hk := hs2 k
    calc s i * (MZ i k : ℝ) * s k * a k ^ 2 * (s k * (MZ k j : ℝ) * s j)
        = s i * (MZ i k : ℝ) * (s k * s k) * (((aZ k : ℝ) / (Da : ℝ)) ^ 2) * (MZ k j : ℝ) * s j := by
          dsimp [a]; ring
      _ = s i * (MZ i k : ℝ) * ((wZ k : ℝ) / (Dw : ℝ)) * (((aZ k : ℝ) / (Da : ℝ)) ^ 2) * (MZ k j : ℝ) * s j := by
          rw [hk]
      _ = s i * ((MZ i k : ℝ) * (wZ k : ℝ) * (aZ k : ℝ) ^ 2 * (MZ k j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 2)) * s j := by
          ring
  have hFE_apply : ∀ i j, (F * diagonal e * F) i j =
      s i * ((∑ k : Fin m, (MZ i k : ℝ) * (wZ k : ℝ) * (eZ k : ℝ) * (MZ k j : ℝ)) / ((Dw : ℝ) * (De : ℝ))) * s j := by
    intro i j
    rw [mul_apply]; simp only [mul_diagonal, hF_apply]
    rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    have hk := hs2 k
    calc s i * (MZ i k : ℝ) * s k * e k * (s k * (MZ k j : ℝ) * s j)
        = s i * (MZ i k : ℝ) * (s k * s k) * ((eZ k : ℝ) / (De : ℝ)) * (MZ k j : ℝ) * s j := by
          dsimp [e]; ring
      _ = s i * (MZ i k : ℝ) * ((wZ k : ℝ) / (Dw : ℝ)) * ((eZ k : ℝ) / (De : ℝ)) * (MZ k j : ℝ) * s j := by
          rw [hk]
      _ = s i * ((MZ i k : ℝ) * (wZ k : ℝ) * (eZ k : ℝ) * (MZ k j : ℝ) / ((Dw : ℝ) * (De : ℝ))) * s j := by
          ring
  -- Now prove BlockRC entrywise!
  unfold BlockRC; dsimp only
  rw [reshetikhinD_expand]
  have hA2 : (diagonal a) ^ 2 = diagonal (fun k => a k ^ 2) := by
    rw [sq]; ext x y; simp only [diagonal_mul_diagonal, diagonal_apply]; by_cases h : x = y <;> simp [h, sq]
  rw [hA2]
  ext i j
  have h2apply : ∀ X : Matrix (Fin m) (Fin m) ℝ, ((2 : Matrix (Fin m) (Fin m) ℝ) * X) i j = 2 * X i j := by
    intro X; rw [two_mul, Matrix.add_apply, two_mul]
  simp only [Matrix.add_apply, Matrix.sub_apply, h2apply]
  have hABA : (diagonal a * (F * diagonal a * F) * diagonal a) i j =
      s i * ((aZ i : ℝ) * (BZ i j : ℝ) * (aZ j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s j := by
    simp only [diagonal_mul, mul_diagonal, hB_apply, a]; ring
  have hBAB : ((F * diagonal a * F) * diagonal a * (F * diagonal a * F)) i j =
      s i * ((∑ k : Fin m, (BZ i k : ℝ) * (wZ k : ℝ) * (aZ k : ℝ) * (BZ k j : ℝ)) /
        ((Dw : ℝ) ^ 3 * (Da : ℝ) ^ 3)) * s j := by
    rw [mul_apply]; simp only [mul_diagonal, hB_apply]
    rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    have hk := hs2 k
    calc s i * ((BZ i k : ℝ) / ((Dw : ℝ) * (Da : ℝ))) * s k * a k *
          (s k * ((BZ k j : ℝ) / ((Dw : ℝ) * (Da : ℝ))) * s j)
        = s i * ((BZ i k : ℝ) / ((Dw : ℝ) * (Da : ℝ))) * (s k * s k) * ((aZ k : ℝ) / (Da : ℝ)) *
          ((BZ k j : ℝ) / ((Dw : ℝ) * (Da : ℝ))) * s j := by dsimp [a]; ring
      _ = s i * ((BZ i k : ℝ) / ((Dw : ℝ) * (Da : ℝ))) * ((wZ k : ℝ) / (Dw : ℝ)) *
          ((aZ k : ℝ) / (Da : ℝ)) * ((BZ k j : ℝ) / ((Dw : ℝ) * (Da : ℝ))) * s j := by rw [hk]
      _ = s i * ((BZ i k : ℝ) * (wZ k : ℝ) * (aZ k : ℝ) * (BZ k j : ℝ) /
          ((Dw : ℝ) ^ 3 * (Da : ℝ) ^ 3)) * s j := by ring
  have hBA2 : ((F * diagonal a * F) * diagonal (fun k => a k ^ 2)) i j =
      s i * ((BZ i j : ℝ) * (aZ j : ℝ) ^ 2 / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s j := by
    simp only [mul_diagonal, hB_apply, a]; ring
  have hA2B : (diagonal (fun k => a k ^ 2) * (F * diagonal a * F)) i j =
      s i * ((aZ i : ℝ) ^ 2 * (BZ i j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s j := by
    simp only [diagonal_mul, hB_apply, a]; ring
  have hAB2 : (diagonal a * (F * diagonal a * F) ^ 2) i j =
      s i * ((aZ i : ℝ) * (B2Z i j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s j := by
    simp only [diagonal_mul, hB2_apply, a]; ring
  have hB2A : ((F * diagonal a * F) ^ 2 * diagonal a) i j =
      s i * ((B2Z i j : ℝ) * (aZ j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s j := by
    simp only [mul_diagonal, hB2_apply, a]; ring
  rw [hABA, hBAB, hBA2, hA2B, hAB2, hB2A, hFE_apply]
  have hrc_cast := congrArg (Int.cast : ℤ → ℝ) (hRC i j)
  rw [sumZ_eq_finset (f := fun k : Fin m => BZ i k * wZ k * aZ k * BZ k j),
      sumZ_eq_finset (f := fun k : Fin m => MZ i k * wZ k * eZ k * MZ k j)] at hrc_cast
  push_cast at hrc_cast
  have hsi : s i ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (div_pos (hwR i) (Int.cast_pos.mpr hDw)))
  have hwi : (wZ i : ℝ) ≠ 0 := ne_of_gt (hwR i)
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl] at hrc_cast
    simp only [diagonal_apply, ↓reduceIte, e]
    have hsi2 : s i * s i = (wZ i : ℝ) / (Dw : ℝ) := hs2 i
    -- Both sides equal s i * (...) * s i
    have hE_eq : (eZ i : ℝ) / (De : ℝ) =
        s i * ((Dw : ℝ) * (eZ i : ℝ) / ((wZ i : ℝ) * (De : ℝ))) * s i := by
      calc (eZ i : ℝ) / (De : ℝ)
          = ((wZ i : ℝ) / (Dw : ℝ)) * ((Dw : ℝ) * (eZ i : ℝ) / ((wZ i : ℝ) * (De : ℝ))) := by
              field_simp [hDwR, hDeR, hwi]
        _ = (s i * s i) * ((Dw : ℝ) * (eZ i : ℝ) / ((wZ i : ℝ) * (De : ℝ))) := by rw [← hsi2]
        _ = s i * ((Dw : ℝ) * (eZ i : ℝ) / ((wZ i : ℝ) * (De : ℝ))) * s i := by ring
    rw [hE_eq]
    have hfactor :
        2 * ((aZ i : ℝ) * (BZ i i : ℝ) * (aZ i : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) -
        2 * ((∑ k : Fin m, (BZ i k : ℝ) * (wZ k : ℝ) * (aZ k : ℝ) * (BZ k i : ℝ)) /
          ((Dw : ℝ) ^ 3 * (Da : ℝ) ^ 3)) -
        (BZ i i : ℝ) * (aZ i : ℝ) ^ 2 / ((Dw : ℝ) * (Da : ℝ) ^ 3) -
        (aZ i : ℝ) ^ 2 * (BZ i i : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3) +
        (aZ i : ℝ) * (B2Z i i : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3) +
        (B2Z i i : ℝ) * (aZ i : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3) =
        (∑ k : Fin m, (MZ i k : ℝ) * (wZ k : ℝ) * (eZ k : ℝ) * (MZ k i : ℝ)) / ((Dw : ℝ) * (De : ℝ)) -
        (Dw : ℝ) * (eZ i : ℝ) / ((wZ i : ℝ) * (De : ℝ)) := by
      field_simp [hDwR, hDaR, hDeR, hwi]
      linarith [hrc_cast]
    calc 2 * (s i * ((aZ i : ℝ) * (BZ i i : ℝ) * (aZ i : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s i) -
          2 * (s i * ((∑ k : Fin m, (BZ i k : ℝ) * (wZ k : ℝ) * (aZ k : ℝ) * (BZ k i : ℝ)) /
            ((Dw : ℝ) ^ 3 * (Da : ℝ) ^ 3)) * s i) -
          s i * ((BZ i i : ℝ) * (aZ i : ℝ) ^ 2 / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s i -
          s i * ((aZ i : ℝ) ^ 2 * (BZ i i : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s i +
          s i * ((aZ i : ℝ) * (B2Z i i : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s i +
          s i * ((B2Z i i : ℝ) * (aZ i : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s i
        = s i * (2 * ((aZ i : ℝ) * (BZ i i : ℝ) * (aZ i : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) -
            2 * ((∑ k : Fin m, (BZ i k : ℝ) * (wZ k : ℝ) * (aZ k : ℝ) * (BZ k i : ℝ)) /
              ((Dw : ℝ) ^ 3 * (Da : ℝ) ^ 3)) -
            (BZ i i : ℝ) * (aZ i : ℝ) ^ 2 / ((Dw : ℝ) * (Da : ℝ) ^ 3) -
            (aZ i : ℝ) ^ 2 * (BZ i i : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3) +
            (aZ i : ℝ) * (B2Z i i : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3) +
            (B2Z i i : ℝ) * (aZ i : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s i := by ring
      _ = s i * ((∑ k : Fin m, (MZ i k : ℝ) * (wZ k : ℝ) * (eZ k : ℝ) * (MZ k i : ℝ)) / ((Dw : ℝ) * (De : ℝ)) -
            (Dw : ℝ) * (eZ i : ℝ) / ((wZ i : ℝ) * (De : ℝ))) * s i := by rw [hfactor]
      _ = _ := by ring
  · rw [if_neg hij] at hrc_cast
    simp only [diagonal_apply, if_neg hij, sub_zero]
    have hfactor :
        2 * ((aZ i : ℝ) * (BZ i j : ℝ) * (aZ j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) -
        2 * ((∑ k : Fin m, (BZ i k : ℝ) * (wZ k : ℝ) * (aZ k : ℝ) * (BZ k j : ℝ)) /
          ((Dw : ℝ) ^ 3 * (Da : ℝ) ^ 3)) -
        (BZ i j : ℝ) * (aZ j : ℝ) ^ 2 / ((Dw : ℝ) * (Da : ℝ) ^ 3) -
        (aZ i : ℝ) ^ 2 * (BZ i j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3) +
        (aZ i : ℝ) * (B2Z i j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3) +
        (B2Z i j : ℝ) * (aZ j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3) =
        (∑ k : Fin m, (MZ i k : ℝ) * (wZ k : ℝ) * (eZ k : ℝ) * (MZ k j : ℝ)) / ((Dw : ℝ) * (De : ℝ)) := by
      have hden : (Dw : ℝ) ^ 3 * (Da : ℝ) ^ 3 * (De : ℝ) * (wZ i : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hDwR) (pow_ne_zero 3 hDaR)) hDeR) hwi
      apply mul_left_cancel₀ hden
      rw [sub_zero] at hrc_cast
      have hL :
          (Dw : ℝ) ^ 3 * (Da : ℝ) ^ 3 * (De : ℝ) * (wZ i : ℝ) *
          (2 * ((aZ i : ℝ) * (BZ i j : ℝ) * (aZ j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) -
          2 * ((∑ k : Fin m, (BZ i k : ℝ) * (wZ k : ℝ) * (aZ k : ℝ) * (BZ k j : ℝ)) /
            ((Dw : ℝ) ^ 3 * (Da : ℝ) ^ 3)) -
          (BZ i j : ℝ) * (aZ j : ℝ) ^ 2 / ((Dw : ℝ) * (Da : ℝ) ^ 3) -
          (aZ i : ℝ) ^ 2 * (BZ i j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3) +
          (aZ i : ℝ) * (B2Z i j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3) +
          (B2Z i j : ℝ) * (aZ j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) =
          ((Dw : ℝ) ^ 2 * (De : ℝ) * (wZ i : ℝ)) *
            (2 * ((aZ i : ℝ) * (BZ i j : ℝ) * (aZ j : ℝ)) -
              (BZ i j : ℝ) * (aZ j : ℝ) ^ 2 - (aZ i : ℝ) ^ 2 * (BZ i j : ℝ) +
              (aZ i : ℝ) * (B2Z i j : ℝ) + (B2Z i j : ℝ) * (aZ j : ℝ)) -
          2 * (De : ℝ) * (wZ i : ℝ) *
            (∑ k : Fin m, (BZ i k : ℝ) * (wZ k : ℝ) * (aZ k : ℝ) * (BZ k j : ℝ)) := by
        field_simp [hDwR, hDaR, hDeR]; ring
      have hR :
          (Dw : ℝ) ^ 3 * (Da : ℝ) ^ 3 * (De : ℝ) * (wZ i : ℝ) *
          ((∑ k : Fin m, (MZ i k : ℝ) * (wZ k : ℝ) * (eZ k : ℝ) * (MZ k j : ℝ)) / ((Dw : ℝ) * (De : ℝ))) =
          ((Dw : ℝ) ^ 2 * (Da : ℝ) ^ 3 * (wZ i : ℝ)) *
            (∑ k : Fin m, (MZ i k : ℝ) * (wZ k : ℝ) * (eZ k : ℝ) * (MZ k j : ℝ)) := by
        field_simp [hDwR, hDeR]
      rw [hL, hR]
      exact hrc_cast
    calc 2 * (s i * ((aZ i : ℝ) * (BZ i j : ℝ) * (aZ j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s j) -
          2 * (s i * ((∑ k : Fin m, (BZ i k : ℝ) * (wZ k : ℝ) * (aZ k : ℝ) * (BZ k j : ℝ)) /
            ((Dw : ℝ) ^ 3 * (Da : ℝ) ^ 3)) * s j) -
          s i * ((BZ i j : ℝ) * (aZ j : ℝ) ^ 2 / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s j -
          s i * ((aZ i : ℝ) ^ 2 * (BZ i j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s j +
          s i * ((aZ i : ℝ) * (B2Z i j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s j +
          s i * ((B2Z i j : ℝ) * (aZ j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s j
        = s i * (2 * ((aZ i : ℝ) * (BZ i j : ℝ) * (aZ j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) -
            2 * ((∑ k : Fin m, (BZ i k : ℝ) * (wZ k : ℝ) * (aZ k : ℝ) * (BZ k j : ℝ)) /
              ((Dw : ℝ) ^ 3 * (Da : ℝ) ^ 3)) -
            (BZ i j : ℝ) * (aZ j : ℝ) ^ 2 / ((Dw : ℝ) * (Da : ℝ) ^ 3) -
            (aZ i : ℝ) ^ 2 * (BZ i j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3) +
            (aZ i : ℝ) * (B2Z i j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3) +
            (B2Z i j : ℝ) * (aZ j : ℝ) / ((Dw : ℝ) * (Da : ℝ) ^ 3)) * s j := by ring
      _ = s i * ((∑ k : Fin m, (MZ i k : ℝ) * (wZ k : ℝ) * (eZ k : ℝ) * (MZ k j : ℝ)) / ((Dw : ℝ) * (De : ℝ))) * s j := by
          rw [hfactor]

/-! ## 2. Exact `n = 4, J = 1` Sector (`SymmInvolution 3` with diagonal `(1/5, 1/2, 3/10)`) -/


def n4J1_Dw : ℤ := 151200
def n4J1_wZ : Fin 3 → ℤ := fun i => match i.val with | 0 => (9 : ℤ) | 1 => (10 : ℤ) | 2 => (126 : ℤ) | _ => 0
def n4J1_MZ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (3360 : ℤ) | 1 => (10080 : ℤ) | 2 => (3360 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (10080 : ℤ) | 1 => (7560 : ℤ) | 2 => (-2520 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (3360 : ℤ) | 1 => (-2520 : ℤ) | 2 => (360 : ℤ) | _ => 0) | _ => 0

lemma n4J1_Dw_pos : 0 < n4J1_Dw := by decide
lemma n4J1_wZ_pos : ∀ i : Fin 3, 0 < n4J1_wZ i := by decide
lemma n4J1_MZ_symm : n4J1_MZᵀ = n4J1_MZ := by decide
lemma n4J1_MZ_inv : ∀ i j : Fin 3,
    sumZ (fun k => if hk : k < 3 then n4J1_MZ i ⟨k, hk⟩ * n4J1_wZ ⟨k, hk⟩ * n4J1_MZ ⟨k, hk⟩ j else 0) 3 * n4J1_wZ i =
    if i = j then n4J1_Dw ^ 2 else 0 := by decide

/-- Concrete `SymmInvolution 3` for the `n = 4, J = 1` sector (Appendix A, line 494). -/
noncomputable def F_n4_J1_concrete : SymmInvolution 3 where
  mat := intFactorMat n4J1_Dw n4J1_wZ n4J1_MZ
  symm := intFactorMat_symm n4J1_Dw n4J1_wZ n4J1_MZ n4J1_MZ_symm
  sq := intFactorMat_sq n4J1_Dw n4J1_wZ n4J1_MZ n4J1_Dw_pos n4J1_wZ_pos n4J1_MZ_inv

theorem F_n4_J1_concrete_diag :
    F_n4_J1_concrete.mat 0 0 = 1 / 5 ∧
    F_n4_J1_concrete.mat 1 1 = 1 / 2 ∧
    F_n4_J1_concrete.mat 2 2 = 3 / 10 := by
  have hdiag : ∀ i : Fin 3, F_n4_J1_concrete.mat i i = ((n4J1_wZ i : ℝ) / (n4J1_Dw : ℝ)) * (n4J1_MZ i i : ℝ) := by
    intro i
    change intFactorMat n4J1_Dw n4J1_wZ n4J1_MZ i i = _
    unfold intFactorMat
    simp only [diagonal_mul, mul_diagonal, map_apply]
    have hpos : 0 ≤ (n4J1_wZ i : ℝ) / (n4J1_Dw : ℝ) :=
      div_nonneg (le_of_lt (Int.cast_pos.mpr (n4J1_wZ_pos i))) (le_of_lt (Int.cast_pos.mpr n4J1_Dw_pos))
    rw [mul_comm (Real.sqrt _), mul_assoc, Real.mul_self_sqrt hpos, mul_comm]
  rw [hdiag 0, hdiag 1, hdiag 2]
  norm_num [n4J1_Dw, n4J1_wZ, n4J1_MZ]

/-! ## 3. Full-Sector Family V (`n = 6`, Spin-3 `G₂`) Across ALL 10 Sectors `J = 0..9` -/

def familyV_Da : ℤ := 12
def familyV_De : ℤ := 3456
def familyV_aZ_j : ℕ → ℤ
  | 0 => 14 | 1 => 12 | 2 => 0 | 3 => 3
  | 4 => 0 | 5 => 12 | _ => 0
def familyV_eZ_j : ℕ → ℤ
  | 0 => -1736 | 1 => -1728 | 2 => 0 | 3 => -27
  | 4 => 0 | 5 => -1728 | _ => 0

def n6_dim : Fin 10 → ℕ
  | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 7 | 4 => 6
  | 5 => 5 | 6 => 4 | 7 => 3 | 8 => 2 | 9 => 1

def n6_jmin : Fin 10 → ℕ
  | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 1
  | 5 => 2 | 6 => 3 | 7 => 4 | 8 => 5 | 9 => 6

def n6_js (J : Fin 10) (a : Fin (n6_dim J)) : ℕ := n6_jmin J + a.val


def n6_Dw_0 : ℤ := 16800
def n6_wZ_0 : Fin 1 → ℤ := fun i => match i.val with | 0 => (1 : ℤ) | _ => 0
def n6_MZ_0 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (-16800 : ℤ) | _ => 0) | _ => 0
def n6_BZ_0 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (846720000 : ℤ) | _ => 0) | _ => 0
def n6_B2Z_0 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (2540160000 : ℤ) | _ => 0) | _ => 0

lemma n6_inv_0 : ∀ i j : Fin 1,
    sumZ (fun k => if hk : k < 1 then n6_MZ_0 i ⟨k, hk⟩ * n6_wZ_0 ⟨k, hk⟩ * n6_MZ_0 ⟨k, hk⟩ j else 0) 1 * n6_wZ_0 i =
    if i = j then n6_Dw_0 ^ 2 else 0 := by decide

lemma n6_B_0 : ∀ i j : Fin 1,
    sumZ (fun k => if hk : k < 1 then n6_MZ_0 i ⟨k, hk⟩ * n6_wZ_0 ⟨k, hk⟩ * familyV_aZ_j (n6_js 0 ⟨k, hk⟩) * n6_MZ_0 ⟨k, hk⟩ j else 0) 1 =
    n6_BZ_0 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_B2_0 : ∀ i j : Fin 1,
    sumZ (fun k => if hk : k < 1 then n6_MZ_0 i ⟨k, hk⟩ * n6_wZ_0 ⟨k, hk⟩ * (familyV_aZ_j (n6_js 0 ⟨k, hk⟩) ^ 2) * n6_MZ_0 ⟨k, hk⟩ j else 0) 1 =
    n6_B2Z_0 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_RC_0 : ∀ i j : Fin 1,
    let aZ := fun k : Fin 1 => familyV_aZ_j (n6_js 0 k)
    let eZ := fun k : Fin 1 => familyV_eZ_j (n6_js 0 k)
    let t_aba := aZ i * n6_BZ_0 i j * aZ j
    let t_bab := sumZ (fun k => if hk : k < 1 then n6_BZ_0 i ⟨k, hk⟩ * n6_wZ_0 ⟨k, hk⟩ * aZ ⟨k, hk⟩ * n6_BZ_0 ⟨k, hk⟩ j else 0) 1
    let t_ba2 := n6_BZ_0 i j * aZ j ^ 2
    let t_a2b := aZ i ^ 2 * n6_BZ_0 i j
    let t_ab2 := aZ i * n6_B2Z_0 i j
    let t_b2a := n6_B2Z_0 i j * aZ j
    let t_me := sumZ (fun k => if hk : k < 1 then n6_MZ_0 i ⟨k, hk⟩ * n6_wZ_0 ⟨k, hk⟩ * eZ ⟨k, hk⟩ * n6_MZ_0 ⟨k, hk⟩ j else 0) 1
    (n6_Dw_0 ^ 2 * familyV_De * n6_wZ_0 i) * (2 * t_aba - t_ba2 - t_a2b + t_ab2 + t_b2a) - 2 * familyV_De * n6_wZ_0 i * t_bab =
    (n6_Dw_0 ^ 2 * familyV_Da ^ 3 * n6_wZ_0 i) * t_me - (if i = j then n6_Dw_0 ^ 4 * familyV_Da ^ 3 * eZ i else 0) := by decide

noncomputable def F_n6_sector_0 : SymmInvolution 1 where
  mat := intFactorMat n6_Dw_0 n6_wZ_0 n6_MZ_0
  symm := intFactorMat_symm n6_Dw_0 n6_wZ_0 n6_MZ_0 (by decide)
  sq := intFactorMat_sq n6_Dw_0 n6_wZ_0 n6_MZ_0 (by decide) (by decide) n6_inv_0

theorem familyV_sector_0_blockRC :
    BlockRC F_n6_sector_0.mat
      (fun i => (familyV_aZ_j (n6_js 0 i) : ℝ) / (familyV_Da : ℝ))
      (fun i => (familyV_eZ_j (n6_js 0 i) : ℝ) / (familyV_De : ℝ)) :=
  intFactor_blockRC n6_Dw_0 familyV_Da familyV_De n6_wZ_0
    (fun k => familyV_aZ_j (n6_js 0 k)) (fun k => familyV_eZ_j (n6_js 0 k))
    n6_MZ_0 n6_BZ_0 n6_B2Z_0 (by decide) (by decide) (by decide) (by decide)
    n6_inv_0 n6_B_0 n6_B2_0 n6_RC_0


def n6_Dw_1 : ℤ := 558835200
def n6_wZ_1 : Fin 3 → ℤ := fun i => match i.val with | 0 => (7040 : ℤ) | 1 => (693 : ℤ) | 2 => (576 : ℤ) | _ => 0
def n6_MZ_1 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (-22680 : ℤ) | 1 => (151200 : ℤ) | 2 => (-207900 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (151200 : ℤ) | 1 => (-403200 : ℤ) | 2 => (-554400 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-207900 : ℤ) | 1 => (-554400 : ℤ) | 2 => (-207900 : ℤ) | _ => 0) | _ => 0
def n6_BZ_1 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (47528933760000 : ℤ) | 1 => (-126743823360000 : ℤ) | 2 => (-174272757120000 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (-126743823360000 : ℤ) | 1 => (337983528960000 : ℤ) | 2 => (464727352320000 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-174272757120000 : ℤ) | 1 => (464727352320000 : ℤ) | 2 => (639000109440000 : ℤ) | _ => 0) | _ => 0
def n6_B2Z_1 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (142586801280000 : ℤ) | 1 => (-380231470080000 : ℤ) | 2 => (-522818271360000 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (-380231470080000 : ℤ) | 1 => (1013950586880000 : ℤ) | 2 => (1394182056960000 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-522818271360000 : ℤ) | 1 => (1394182056960000 : ℤ) | 2 => (1917000328320000 : ℤ) | _ => 0) | _ => 0

lemma n6_inv_1 : ∀ i j : Fin 3,
    sumZ (fun k => if hk : k < 3 then n6_MZ_1 i ⟨k, hk⟩ * n6_wZ_1 ⟨k, hk⟩ * n6_MZ_1 ⟨k, hk⟩ j else 0) 3 * n6_wZ_1 i =
    if i = j then n6_Dw_1 ^ 2 else 0 := by decide

lemma n6_B_1 : ∀ i j : Fin 3,
    sumZ (fun k => if hk : k < 3 then n6_MZ_1 i ⟨k, hk⟩ * n6_wZ_1 ⟨k, hk⟩ * familyV_aZ_j (n6_js 1 ⟨k, hk⟩) * n6_MZ_1 ⟨k, hk⟩ j else 0) 3 =
    n6_BZ_1 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_B2_1 : ∀ i j : Fin 3,
    sumZ (fun k => if hk : k < 3 then n6_MZ_1 i ⟨k, hk⟩ * n6_wZ_1 ⟨k, hk⟩ * (familyV_aZ_j (n6_js 1 ⟨k, hk⟩) ^ 2) * n6_MZ_1 ⟨k, hk⟩ j else 0) 3 =
    n6_B2Z_1 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_RC_1 : ∀ i j : Fin 3,
    let aZ := fun k : Fin 3 => familyV_aZ_j (n6_js 1 k)
    let eZ := fun k : Fin 3 => familyV_eZ_j (n6_js 1 k)
    let t_aba := aZ i * n6_BZ_1 i j * aZ j
    let t_bab := sumZ (fun k => if hk : k < 3 then n6_BZ_1 i ⟨k, hk⟩ * n6_wZ_1 ⟨k, hk⟩ * aZ ⟨k, hk⟩ * n6_BZ_1 ⟨k, hk⟩ j else 0) 3
    let t_ba2 := n6_BZ_1 i j * aZ j ^ 2
    let t_a2b := aZ i ^ 2 * n6_BZ_1 i j
    let t_ab2 := aZ i * n6_B2Z_1 i j
    let t_b2a := n6_B2Z_1 i j * aZ j
    let t_me := sumZ (fun k => if hk : k < 3 then n6_MZ_1 i ⟨k, hk⟩ * n6_wZ_1 ⟨k, hk⟩ * eZ ⟨k, hk⟩ * n6_MZ_1 ⟨k, hk⟩ j else 0) 3
    (n6_Dw_1 ^ 2 * familyV_De * n6_wZ_1 i) * (2 * t_aba - t_ba2 - t_a2b + t_ab2 + t_b2a) - 2 * familyV_De * n6_wZ_1 i * t_bab =
    (n6_Dw_1 ^ 2 * familyV_Da ^ 3 * n6_wZ_1 i) * t_me - (if i = j then n6_Dw_1 ^ 4 * familyV_Da ^ 3 * eZ i else 0) := by decide

noncomputable def F_n6_sector_1 : SymmInvolution 3 where
  mat := intFactorMat n6_Dw_1 n6_wZ_1 n6_MZ_1
  symm := intFactorMat_symm n6_Dw_1 n6_wZ_1 n6_MZ_1 (by decide)
  sq := intFactorMat_sq n6_Dw_1 n6_wZ_1 n6_MZ_1 (by decide) (by decide) n6_inv_1

theorem familyV_sector_1_blockRC :
    BlockRC F_n6_sector_1.mat
      (fun i => (familyV_aZ_j (n6_js 1 i) : ℝ) / (familyV_Da : ℝ))
      (fun i => (familyV_eZ_j (n6_js 1 i) : ℝ) / (familyV_De : ℝ)) :=
  intFactor_blockRC n6_Dw_1 familyV_Da familyV_De n6_wZ_1
    (fun k => familyV_aZ_j (n6_js 1 k)) (fun k => familyV_eZ_j (n6_js 1 k))
    n6_MZ_1 n6_BZ_1 n6_B2Z_1 (by decide) (by decide) (by decide) (by decide)
    n6_inv_1 n6_B_1 n6_B2_1 n6_RC_1


def n6_Dw_2 : ℤ := 698544000
def n6_wZ_2 : Fin 5 → ℤ := fun i => match i.val with | 0 => (59400 : ℤ) | 1 => (825 : ℤ) | 2 => (77 : ℤ) | 3 => (36 : ℤ) | 4 => (100 : ℤ) | _ => 0
def n6_MZ_2 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (-1680 : ℤ) | 1 => (30240 : ℤ) | 2 => (-151200 : ℤ) | 3 => (277200 : ℤ) | 4 => (-166320 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (30240 : ℤ) | 1 => (-423360 : ℤ) | 2 => (1209600 : ℤ) | 3 => (0 : ℤ) | 4 => (-1663200 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-151200 : ℤ) | 1 => (1209600 : ℤ) | 2 => (1512000 : ℤ) | 3 => (-8316000 : ℤ) | 4 => (-3326400 : ℤ) | _ => 0) | 3 => (match j.val with | 0 => (277200 : ℤ) | 1 => (0 : ℤ) | 2 => (-8316000 : ℤ) | 3 => (-9702000 : ℤ) | 4 => (-1663200 : ℤ) | _ => 0) | 4 => (match j.val with | 0 => (-166320 : ℤ) | 1 => (-1663200 : ℤ) | 2 => (-3326400 : ℤ) | 3 => (-1663200 : ℤ) | 4 => (-166320 : ℤ) | _ => 0) | _ => 0
def n6_BZ_2 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (40487610240000 : ℤ) | 1 => (253487646720000 : ℤ) | 2 => (792148896000000 : ℤ) | 3 => (290454595200000 : ℤ) | 4 => (348545514240000 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (253487646720000 : ℤ) | 1 => (4309289994240000 : ℤ) | 2 => (3802314700800000 : ℤ) | 3 => (6970910284800000 : ℤ) | 4 => (-4182546170880000 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (792148896000000 : ℤ) | 1 => (3802314700800000 : ℤ) | 2 => (30101658048000000 : ℤ) | 3 => (-26140913568000000 : ℤ) | 4 => (17427275712000000 : ℤ) | _ => 0) | 3 => (match j.val with | 0 => (290454595200000 : ℤ) | 1 => (6970910284800000 : ℤ) | 2 => (-26140913568000000 : ℤ) | 3 => (74065921776000000 : ℤ) | 4 => (-26140913568000000 : ℤ) | _ => 0) | 4 => (match j.val with | 0 => (348545514240000 : ℤ) | 1 => (-4182546170880000 : ℤ) | 2 => (17427275712000000 : ℤ) | 3 => (-26140913568000000 : ℤ) | 4 => (22306912911360000 : ℤ) | _ => 0) | _ => 0
def n6_B2Z_2 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (438322389120000 : ℤ) | 1 => (3422083230720000 : ℤ) | 2 => (9981076089600000 : ℤ) | 3 => (871363785600000 : ℤ) | 4 => (3136909628160000 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (3422083230720000 : ℤ) | 1 => (48669628170240000 : ℤ) | 2 => (41825461708800000 : ℤ) | 3 => (104563654272000000 : ℤ) | 4 => (-41825461708800000 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (9981076089600000 : ℤ) | 1 => (41825461708800000 : ℤ) | 2 => (356467003200000000 : ℤ) | 3 => (-287550049248000000 : ℤ) | 4 => (219583673971200000 : ℤ) | _ => 0) | 3 => (match j.val with | 0 => (871363785600000 : ℤ) | 1 => (104563654272000000 : ℤ) | 2 => (-287550049248000000 : ℤ) | 3 => (745016036688000000 : ℤ) | 4 => (-371200972665600000 : ℤ) | _ => 0) | 4 => (match j.val with | 0 => (3136909628160000 : ℤ) | 1 => (-41825461708800000 : ℤ) | 2 => (219583673971200000 : ℤ) | 3 => (-371200972665600000 : ℤ) | 4 => (244678950996480000 : ℤ) | _ => 0) | _ => 0

lemma n6_inv_2 : ∀ i j : Fin 5,
    sumZ (fun k => if hk : k < 5 then n6_MZ_2 i ⟨k, hk⟩ * n6_wZ_2 ⟨k, hk⟩ * n6_MZ_2 ⟨k, hk⟩ j else 0) 5 * n6_wZ_2 i =
    if i = j then n6_Dw_2 ^ 2 else 0 := by decide

lemma n6_B_2 : ∀ i j : Fin 5,
    sumZ (fun k => if hk : k < 5 then n6_MZ_2 i ⟨k, hk⟩ * n6_wZ_2 ⟨k, hk⟩ * familyV_aZ_j (n6_js 2 ⟨k, hk⟩) * n6_MZ_2 ⟨k, hk⟩ j else 0) 5 =
    n6_BZ_2 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_B2_2 : ∀ i j : Fin 5,
    sumZ (fun k => if hk : k < 5 then n6_MZ_2 i ⟨k, hk⟩ * n6_wZ_2 ⟨k, hk⟩ * (familyV_aZ_j (n6_js 2 ⟨k, hk⟩) ^ 2) * n6_MZ_2 ⟨k, hk⟩ j else 0) 5 =
    n6_B2Z_2 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_RC_2 : ∀ i j : Fin 5,
    let aZ := fun k : Fin 5 => familyV_aZ_j (n6_js 2 k)
    let eZ := fun k : Fin 5 => familyV_eZ_j (n6_js 2 k)
    let t_aba := aZ i * n6_BZ_2 i j * aZ j
    let t_bab := sumZ (fun k => if hk : k < 5 then n6_BZ_2 i ⟨k, hk⟩ * n6_wZ_2 ⟨k, hk⟩ * aZ ⟨k, hk⟩ * n6_BZ_2 ⟨k, hk⟩ j else 0) 5
    let t_ba2 := n6_BZ_2 i j * aZ j ^ 2
    let t_a2b := aZ i ^ 2 * n6_BZ_2 i j
    let t_ab2 := aZ i * n6_B2Z_2 i j
    let t_b2a := n6_B2Z_2 i j * aZ j
    let t_me := sumZ (fun k => if hk : k < 5 then n6_MZ_2 i ⟨k, hk⟩ * n6_wZ_2 ⟨k, hk⟩ * eZ ⟨k, hk⟩ * n6_MZ_2 ⟨k, hk⟩ j else 0) 5
    (n6_Dw_2 ^ 2 * familyV_De * n6_wZ_2 i) * (2 * t_aba - t_ba2 - t_a2b + t_ab2 + t_b2a) - 2 * familyV_De * n6_wZ_2 i * t_bab =
    (n6_Dw_2 ^ 2 * familyV_Da ^ 3 * n6_wZ_2 i) * t_me - (if i = j then n6_Dw_2 ^ 4 * familyV_Da ^ 3 * eZ i else 0) := by decide

noncomputable def F_n6_sector_2 : SymmInvolution 5 where
  mat := intFactorMat n6_Dw_2 n6_wZ_2 n6_MZ_2
  symm := intFactorMat_symm n6_Dw_2 n6_wZ_2 n6_MZ_2 (by decide)
  sq := intFactorMat_sq n6_Dw_2 n6_wZ_2 n6_MZ_2 (by decide) (by decide) n6_inv_2

theorem familyV_sector_2_blockRC :
    BlockRC F_n6_sector_2.mat
      (fun i => (familyV_aZ_j (n6_js 2 i) : ℝ) / (familyV_Da : ℝ))
      (fun i => (familyV_eZ_j (n6_js 2 i) : ℝ) / (familyV_De : ℝ)) :=
  intFactor_blockRC n6_Dw_2 familyV_Da familyV_De n6_wZ_2
    (fun k => familyV_aZ_j (n6_js 2 k)) (fun k => familyV_eZ_j (n6_js 2 k))
    n6_MZ_2 n6_BZ_2 n6_B2Z_2 (by decide) (by decide) (by decide) (by decide)
    n6_inv_2 n6_B_2 n6_B2_2 n6_RC_2


def n6_Dw_3 : ℤ := 35961045120000
def n6_wZ_3 : Fin 7 → ℤ := fun i => match i.val with | 0 => (733898880000 : ℤ) | 1 => (955597500 : ℤ) | 2 => (12584000 : ℤ) | 3 => (891891 : ℤ) | 4 => (269568 : ℤ) | 5 => (357500 : ℤ) | 6 => (3240000 : ℤ) | _ => 0
def n6_MZ_3 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (-7 : ℤ) | 1 => (336 : ℤ) | 2 => (-3780 : ℤ) | 3 => (16800 : ℤ) | 4 => (-34650 : ℤ) | 5 => (33264 : ℤ) | 6 => (-12012 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (336 : ℤ) | 1 => (-14784 : ℤ) | 2 => (136080 : ℤ) | 3 => (-403200 : ℤ) | 4 => (277200 : ℤ) | 5 => (399168 : ℤ) | 6 => (-432432 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-3780 : ℤ) | 1 => (136080 : ℤ) | 2 => (-646380 : ℤ) | 3 => (-1512000 : ℤ) | 4 => (9355500 : ℤ) | 5 => (-7484400 : ℤ) | 6 => (-2702700 : ℤ) | _ => 0) | 3 => (match j.val with | 0 => (16800 : ℤ) | 1 => (-403200 : ℤ) | 2 => (-1512000 : ℤ) | 3 => (20160000 : ℤ) | 4 => (-13860000 : ℤ) | 5 => (-39916800 : ℤ) | 6 => (-4804800 : ℤ) | _ => 0) | 4 => (match j.val with | 0 => (-34650 : ℤ) | 1 => (277200 : ℤ) | 2 => (9355500 : ℤ) | 3 => (-13860000 : ℤ) | 4 => (-84026250 : ℤ) | 5 => (-42411600 : ℤ) | 6 => (-2702700 : ℤ) | _ => 0) | 5 => (match j.val with | 0 => (33264 : ℤ) | 1 => (399168 : ℤ) | 2 => (-7484400 : ℤ) | 3 => (-39916800 : ℤ) | 4 => (-42411600 : ℤ) | 5 => (-10777536 : ℤ) | 6 => (-432432 : ℤ) | _ => 0) | 6 => (match j.val with | 0 => (-12012 : ℤ) | 1 => (-432432 : ℤ) | 2 => (-2702700 : ℤ) | 3 => (-4804800 : ℤ) | 4 => (-2702700 : ℤ) | 5 => (-432432 : ℤ) | 6 => (-12012 : ℤ) | _ => 0) | _ => 0
def n6_BZ_3 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (7300092159360000 : ℤ) | 1 => (-42290189061120000 : ℤ) | 2 => (-339831876384000000 : ℤ) | 3 => (-7551819475200000000 : ℤ) | 4 => (-3115125533520000000 : ℤ) | 5 => (-4186728717050880000 : ℤ) | 6 => (-1079910184953600000 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (-42290189061120000 : ℤ) | 1 => (4784832819486720000 : ℤ) | 2 => (-47304597192652800000 : ℤ) | 3 => (36248733480960000000 : ℤ) | 4 => (-224289038413440000000 : ℤ) | 5 => (71772492292300800000 : ℤ) | 6 => (36284982214440960000 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-339831876384000000 : ℤ) | 1 => (-47304597192652800000 : ℤ) | 2 => (605580403716288000000 : ℤ) | 3 => (-81559650332160000000 : ℤ) | 4 => (3196118797391520000000 : ℤ) | 5 => (-161488107657676800000 : ℤ) | 6 => (-174945449962483200000 : ℤ) | _ => 0) | 3 => (match j.val with | 0 => (-7551819475200000000 : ℤ) | 1 => (36248733480960000000 : ℤ) | 2 => (-81559650332160000000 : ℤ) | 3 => (12687056718336000000000 : ℤ) | 4 => (-747630128044800000000 : ℤ) | 5 => (3588624614615040000000 : ℤ) | 6 => (-259178444388864000000 : ℤ) | _ => 0) | 4 => (match j.val with | 0 => (-3115125533520000000 : ℤ) | 1 => (-224289038413440000000 : ℤ) | 2 => (3196118797391520000000 : ℤ) | 3 => (-747630128044800000000 : ℤ) | 4 => (21447639298285200000000 : ℤ) | 5 => (-7132391421547392000000 : ℤ) | 6 => (3158737290989280000000 : ℤ) | _ => 0) | 5 => (match j.val with | 0 => (-4186728717050880000 : ℤ) | 1 => (71772492292300800000 : ℤ) | 2 => (-161488107657676800000 : ℤ) | 3 => (3588624614615040000000 : ℤ) | 4 => (-7132391421547392000000 : ℤ) | 5 => (17957477571533660160000 : ℤ) | 6 => (-5551602278809466880000 : ℤ) | _ => 0) | 6 => (match j.val with | 0 => (-1079910184953600000 : ℤ) | 1 => (36284982214440960000 : ℤ) | 2 => (-174945449962483200000 : ℤ) | 3 => (-259178444388864000000 : ℤ) | 4 => (3158737290989280000000 : ℤ) | 5 => (-5551602278809466880000 : ℤ) | 6 => (3689405155875479040000 : ℤ) | _ => 0) | _ => 0
def n6_B2Z_3 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (81811377648000000 : ℤ) | 1 => (-392694612710400000 : ℤ) | 2 => (-2922554136902400000 : ℤ) | 3 => (-101194380967680000000 : ℤ) | 4 => (-26790079588272000000 : ℤ) | 5 => (-38876766658329600000 : ℤ) | 6 => (-9287227590600960000 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (-392694612710400000 : ℤ) | 1 => (55823049560678400000 : ℤ) | 2 => (-608434991477913600000 : ℤ) | 3 => (746723909707776000000 : ℤ) | 4 => (-3065283524983680000000 : ℤ) | 5 => (703370424464547840000 : ℤ) | 6 => (305830564378859520000 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-2922554136902400000 : ℤ) | 1 => (-608434991477913600000 : ℤ) | 2 => (7505526821817024000000 : ℤ) | 3 => (-1549633356311040000000 : ℤ) | 4 => (40540243693229280000000 : ℤ) | 5 => (-5975059983334041600000 : ℤ) | 6 => (-1341248449712371200000 : ℤ) | _ => 0) | 3 => (match j.val with | 0 => (-101194380967680000000 : ℤ) | 1 => (746723909707776000000 : ℤ) | 2 => (-1549633356311040000000 : ℤ) | 3 => (148257319937126400000000 : ℤ) | 4 => (-14204972432851200000000 : ℤ) | 5 => (73925667061069824000000 : ℤ) | 6 => (-4924390443388416000000 : ℤ) | _ => 0) | 4 => (match j.val with | 0 => (-26790079588272000000 : ℤ) | 1 => (-3065283524983680000000 : ℤ) | 2 => (40540243693229280000000 : ℤ) | 3 => (-14204972432851200000000 : ℤ) | 4 => (277417504387623600000000 : ℤ) | 5 => (-122596388396786304000000 : ℤ) | 6 => (44854069532047776000000 : ℤ) | _ => 0) | 5 => (match j.val with | 0 => (-38876766658329600000 : ℤ) | 1 => (703370424464547840000 : ℤ) | 2 => (-5975059983334041600000 : ℤ) | 3 => (73925667061069824000000 : ℤ) | 4 => (-122596388396786304000000 : ℤ) | 5 => (199857682037140807680000 : ℤ) | 6 => (-79448560342962370560000 : ℤ) | _ => 0) | 6 => (match j.val with | 0 => (-9287227590600960000 : ℤ) | 1 => (305830564378859520000 : ℤ) | 2 => (-1341248449712371200000 : ℤ) | 3 => (-4924390443388416000000 : ℤ) | 4 => (44854069532047776000000 : ℤ) | 5 => (-79448560342962370560000 : ℤ) | 6 => (46681925511100239360000 : ℤ) | _ => 0) | _ => 0

lemma n6_inv_3 : ∀ i j : Fin 7,
    sumZ (fun k => if hk : k < 7 then n6_MZ_3 i ⟨k, hk⟩ * n6_wZ_3 ⟨k, hk⟩ * n6_MZ_3 ⟨k, hk⟩ j else 0) 7 * n6_wZ_3 i =
    if i = j then n6_Dw_3 ^ 2 else 0 := by decide

lemma n6_B_3 : ∀ i j : Fin 7,
    sumZ (fun k => if hk : k < 7 then n6_MZ_3 i ⟨k, hk⟩ * n6_wZ_3 ⟨k, hk⟩ * familyV_aZ_j (n6_js 3 ⟨k, hk⟩) * n6_MZ_3 ⟨k, hk⟩ j else 0) 7 =
    n6_BZ_3 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_B2_3 : ∀ i j : Fin 7,
    sumZ (fun k => if hk : k < 7 then n6_MZ_3 i ⟨k, hk⟩ * n6_wZ_3 ⟨k, hk⟩ * (familyV_aZ_j (n6_js 3 ⟨k, hk⟩) ^ 2) * n6_MZ_3 ⟨k, hk⟩ j else 0) 7 =
    n6_B2Z_3 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_RC_3 : ∀ i j : Fin 7,
    let aZ := fun k : Fin 7 => familyV_aZ_j (n6_js 3 k)
    let eZ := fun k : Fin 7 => familyV_eZ_j (n6_js 3 k)
    let t_aba := aZ i * n6_BZ_3 i j * aZ j
    let t_bab := sumZ (fun k => if hk : k < 7 then n6_BZ_3 i ⟨k, hk⟩ * n6_wZ_3 ⟨k, hk⟩ * aZ ⟨k, hk⟩ * n6_BZ_3 ⟨k, hk⟩ j else 0) 7
    let t_ba2 := n6_BZ_3 i j * aZ j ^ 2
    let t_a2b := aZ i ^ 2 * n6_BZ_3 i j
    let t_ab2 := aZ i * n6_B2Z_3 i j
    let t_b2a := n6_B2Z_3 i j * aZ j
    let t_me := sumZ (fun k => if hk : k < 7 then n6_MZ_3 i ⟨k, hk⟩ * n6_wZ_3 ⟨k, hk⟩ * eZ ⟨k, hk⟩ * n6_MZ_3 ⟨k, hk⟩ j else 0) 7
    (n6_Dw_3 ^ 2 * familyV_De * n6_wZ_3 i) * (2 * t_aba - t_ba2 - t_a2b + t_ab2 + t_b2a) - 2 * familyV_De * n6_wZ_3 i * t_bab =
    (n6_Dw_3 ^ 2 * familyV_Da ^ 3 * n6_wZ_3 i) * t_me - (if i = j then n6_Dw_3 ^ 4 * familyV_Da ^ 3 * eZ i else 0) := by decide

noncomputable def F_n6_sector_3 : SymmInvolution 7 where
  mat := intFactorMat n6_Dw_3 n6_wZ_3 n6_MZ_3
  symm := intFactorMat_symm n6_Dw_3 n6_wZ_3 n6_MZ_3 (by decide)
  sq := intFactorMat_sq n6_Dw_3 n6_wZ_3 n6_MZ_3 (by decide) (by decide) n6_inv_3

theorem familyV_sector_3_blockRC :
    BlockRC F_n6_sector_3.mat
      (fun i => (familyV_aZ_j (n6_js 3 i) : ℝ) / (familyV_Da : ℝ))
      (fun i => (familyV_eZ_j (n6_js 3 i) : ℝ) / (familyV_De : ℝ)) :=
  intFactor_blockRC n6_Dw_3 familyV_Da familyV_De n6_wZ_3
    (fun k => familyV_aZ_j (n6_js 3 k)) (fun k => familyV_eZ_j (n6_js 3 k))
    n6_MZ_3 n6_BZ_3 n6_B2Z_3 (by decide) (by decide) (by decide) (by decide)
    n6_inv_3 n6_B_3 n6_B2_3 n6_RC_3


def n6_Dw_4 : ℤ := 749188440000
def n6_wZ_4 : Fin 6 → ℤ := fun i => match i.val with | 0 => (26544375 : ℤ) | 1 => (196625 : ℤ) | 2 => (9009 : ℤ) | 3 => (1755 : ℤ) | 4 => (1375 : ℤ) | 5 => (5625 : ℤ) | _ => 0
def n6_MZ_4 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (3024 : ℤ) | 1 => (-75600 : ℤ) | 2 => (554400 : ℤ) | 3 => (-1663200 : ℤ) | 4 => (2162160 : ℤ) | 5 => (-1009008 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (-75600 : ℤ) | 1 => (1587600 : ℤ) | 2 => (-8316000 : ℤ) | 3 => (11642400 : ℤ) | 4 => (6486480 : ℤ) | 5 => (-15135120 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (554400 : ℤ) | 1 => (-8316000 : ℤ) | 2 => (13860000 : ℤ) | 3 => (69300000 : ℤ) | 4 => (-108108000 : ℤ) | 5 => (-50450400 : ℤ) | _ => 0) | 3 => (match j.val with | 0 => (-1663200 : ℤ) | 1 => (11642400 : ℤ) | 2 => (69300000 : ℤ) | 3 => (-174636000 : ℤ) | 4 => (-281080800 : ℤ) | 5 => (-50450400 : ℤ) | _ => 0) | 4 => (match j.val with | 0 => (2162160 : ℤ) | 1 => (6486480 : ℤ) | 2 => (-108108000 : ℤ) | 3 => (-281080800 : ℤ) | 4 => (-149189040 : ℤ) | 5 => (-15135120 : ℤ) | _ => 0) | 5 => (match j.val with | 0 => (-1009008 : ℤ) | 1 => (-15135120 : ℤ) | 2 => (-50450400 : ℤ) | 3 => (-50450400 : ℤ) | 4 => (-15135120 : ℤ) | 5 => (-1009008 : ℤ) | _ => 0) | _ => 0
def n6_BZ_4 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (88356287859840000 : ℤ) | 1 => (33983187638400000 : ℤ) | 2 => (-3115125533520000000 : ℤ) | 3 => (-10591426813968000000 : ℤ) | 4 => (-4859595832291200000 : ℤ) | 5 => (-2267811388402560000 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (33983187638400000 : ℤ) | 1 => (4383831205353600000 : ℤ) | 2 => (-28036129801680000000 : ℤ) | 3 => (-5607225960336000000 : ℤ) | 4 => (-43736362490620800000 : ℤ) | 5 => (34017170826038400000 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-3115125533520000000 : ℤ) | 1 => (-28036129801680000000 : ℤ) | 2 => (295936925684400000000 : ℤ) | 3 => (233634415014000000000 : ℤ) | 4 => (607449479036400000000 : ℤ) | 5 => (-170085854130192000000 : ℤ) | _ => 0) | 3 => (match j.val with | 0 => (-10591426813968000000 : ℤ) | 1 => (-5607225960336000000 : ℤ) | 2 => (233634415014000000000 : ℤ) | 3 => (2314538271405360000000 : ℤ) | 4 => (-656045437359312000000 : ℤ) | 5 => (510257562390576000000 : ℤ) | _ => 0) | 4 => (match j.val with | 0 => (-4859595832291200000 : ℤ) | 1 => (-43736362490620800000 : ℤ) | 2 => (607449479036400000000 : ℤ) | 3 => (-656045437359312000000 : ℤ) | 4 => (2172239337034166400000 : ℤ) | 5 => (-510257562390576000000 : ℤ) | _ => 0) | 5 => (match j.val with | 0 => (-2267811388402560000 : ℤ) | 1 => (34017170826038400000 : ℤ) | 2 => (-170085854130192000000 : ℤ) | 3 => (510257562390576000000 : ℤ) | 4 => (-510257562390576000000 : ℤ) | 5 => (396866992970448000000 : ℤ) | _ => 0) | _ => 0
def n6_B2Z_4 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (985512441513600000 : ℤ) | 1 => (1529243443728000000 : ℤ) | 2 => (-39250581722352000000 : ℤ) | 3 => (-136442498368176000000 : ℤ) | 4 => (-43736362490620800000 : ℤ) | 5 => (-20410302495623040000 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (1529243443728000000 : ℤ) | 1 => (35784296583235200000 : ℤ) | 2 => (-308397427818480000000 : ℤ) | 3 => (72893937484368000000 : ℤ) | 4 => (-743518162340553600000 : ℤ) | 5 => (306154537434345600000 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-39250581722352000000 : ℤ) | 1 => (-308397427818480000000 : ℤ) | 2 => (3504516225210000000000 : ℤ) | 3 => (2569978565154000000000 : ℤ) | 4 => (7653863435858640000000 : ℤ) | 5 => (-1870944395432112000000 : ℤ) | _ => 0) | 3 => (match j.val with | 0 => (-136442498368176000000 : ℤ) | 1 => (72893937484368000000 : ℤ) | 2 => (2569978565154000000000 : ℤ) | 3 => (26606287181794320000000 : ℤ) | 4 => (-6050196811202544000000 : ℤ) | 5 => (6973520019337872000000 : ℤ) | _ => 0) | 4 => (match j.val with | 0 => (-43736362490620800000 : ℤ) | 1 => (-743518162340553600000 : ℤ) | 2 => (7653863435858640000000 : ℤ) | 3 => (-6050196811202544000000 : ℤ) | 4 => (23224008482519644800000 : ℤ) | 5 => (-7449760410902409600000 : ℤ) | _ => 0) | 5 => (match j.val with | 0 => (-20410302495623040000 : ℤ) | 1 => (306154537434345600000 : ℤ) | 2 => (-1870944395432112000000 : ℤ) | 3 => (6973520019337872000000 : ℤ) | 4 => (-7449760410902409600000 : ℤ) | 5 => (4143291406611477120000 : ℤ) | _ => 0) | _ => 0

lemma n6_inv_4 : ∀ i j : Fin 6,
    sumZ (fun k => if hk : k < 6 then n6_MZ_4 i ⟨k, hk⟩ * n6_wZ_4 ⟨k, hk⟩ * n6_MZ_4 ⟨k, hk⟩ j else 0) 6 * n6_wZ_4 i =
    if i = j then n6_Dw_4 ^ 2 else 0 := by decide

lemma n6_B_4 : ∀ i j : Fin 6,
    sumZ (fun k => if hk : k < 6 then n6_MZ_4 i ⟨k, hk⟩ * n6_wZ_4 ⟨k, hk⟩ * familyV_aZ_j (n6_js 4 ⟨k, hk⟩) * n6_MZ_4 ⟨k, hk⟩ j else 0) 6 =
    n6_BZ_4 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_B2_4 : ∀ i j : Fin 6,
    sumZ (fun k => if hk : k < 6 then n6_MZ_4 i ⟨k, hk⟩ * n6_wZ_4 ⟨k, hk⟩ * (familyV_aZ_j (n6_js 4 ⟨k, hk⟩) ^ 2) * n6_MZ_4 ⟨k, hk⟩ j else 0) 6 =
    n6_B2Z_4 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_RC_4 : ∀ i j : Fin 6,
    let aZ := fun k : Fin 6 => familyV_aZ_j (n6_js 4 k)
    let eZ := fun k : Fin 6 => familyV_eZ_j (n6_js 4 k)
    let t_aba := aZ i * n6_BZ_4 i j * aZ j
    let t_bab := sumZ (fun k => if hk : k < 6 then n6_BZ_4 i ⟨k, hk⟩ * n6_wZ_4 ⟨k, hk⟩ * aZ ⟨k, hk⟩ * n6_BZ_4 ⟨k, hk⟩ j else 0) 6
    let t_ba2 := n6_BZ_4 i j * aZ j ^ 2
    let t_a2b := aZ i ^ 2 * n6_BZ_4 i j
    let t_ab2 := aZ i * n6_B2Z_4 i j
    let t_b2a := n6_B2Z_4 i j * aZ j
    let t_me := sumZ (fun k => if hk : k < 6 then n6_MZ_4 i ⟨k, hk⟩ * n6_wZ_4 ⟨k, hk⟩ * eZ ⟨k, hk⟩ * n6_MZ_4 ⟨k, hk⟩ j else 0) 6
    (n6_Dw_4 ^ 2 * familyV_De * n6_wZ_4 i) * (2 * t_aba - t_ba2 - t_a2b + t_ab2 + t_b2a) - 2 * familyV_De * n6_wZ_4 i * t_bab =
    (n6_Dw_4 ^ 2 * familyV_Da ^ 3 * n6_wZ_4 i) * t_me - (if i = j then n6_Dw_4 ^ 4 * familyV_Da ^ 3 * eZ i else 0) := by decide

noncomputable def F_n6_sector_4 : SymmInvolution 6 where
  mat := intFactorMat n6_Dw_4 n6_wZ_4 n6_MZ_4
  symm := intFactorMat_symm n6_Dw_4 n6_wZ_4 n6_MZ_4 (by decide)
  sq := intFactorMat_sq n6_Dw_4 n6_wZ_4 n6_MZ_4 (by decide) (by decide) n6_inv_4

theorem familyV_sector_4_blockRC :
    BlockRC F_n6_sector_4.mat
      (fun i => (familyV_aZ_j (n6_js 4 i) : ℝ) / (familyV_Da : ℝ))
      (fun i => (familyV_eZ_j (n6_js 4 i) : ℝ) / (familyV_De : ℝ)) :=
  intFactor_blockRC n6_Dw_4 familyV_Da familyV_De n6_wZ_4
    (fun k => familyV_aZ_j (n6_js 4 k)) (fun k => familyV_eZ_j (n6_js 4 k))
    n6_MZ_4 n6_BZ_4 n6_B2Z_4 (by decide) (by decide) (by decide) (by decide)
    n6_inv_4 n6_B_4 n6_B2_4 n6_RC_4


def n6_Dw_5 : ℤ := 399567168000
def n6_wZ_5 : Fin 5 → ℤ := fun i => match i.val with | 0 => (228800 : ℤ) | 1 => (5005 : ℤ) | 2 => (576 : ℤ) | 3 => (275 : ℤ) | 4 => (640 : ℤ) | _ => 0
def n6_MZ_5 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (-207900 : ℤ) | 1 => (3326400 : ℤ) | 2 => (-16216200 : ℤ) | 3 => (30270240 : ℤ) | 4 => (-18918900 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (3326400 : ℤ) | 1 => (-39916800 : ℤ) | 2 => (108108000 : ℤ) | 3 => (0 : ℤ) | 4 => (-151351200 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-16216200 : ℤ) | 1 => (108108000 : ℤ) | 2 => (103603500 : ℤ) | 3 => (-605404800 : ℤ) | 4 => (-283783500 : ℤ) | _ => 0) | 3 => (match j.val with | 0 => (30270240 : ℤ) | 1 => (0 : ℤ) | 2 => (-605404800 : ℤ) | 3 => (-726485760 : ℤ) | 4 => (-151351200 : ℤ) | _ => 0) | 4 => (match j.val with | 0 => (-18918900 : ℤ) | 1 => (-151351200 : ℤ) | 2 => (-283783500 : ℤ) | 3 => (-151351200 : ℤ) | 4 => (-18918900 : ℤ) | _ => 0) | _ => 0
def n6_BZ_5 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (3189888546324480000 : ℤ) | 1 => (-1993680341452800000 : ℤ) | 2 => (-55075419432633600000 : ℤ) | 3 => (-72569964428881920000 : ℤ) | 4 => (-22678113884025600000 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (-1993680341452800000 : ℤ) | 1 => (23924164097433600000 : ℤ) | 2 => (-64794611097216000000 : ℤ) | 3 => (0 : ℤ) | 4 => (90712455536102400000 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-55075419432633600000 : ℤ) | 1 => (-64794611097216000000 : ℤ) | 2 => (1384984812202992000000 : ℤ) | 3 => (1451399288577638400000 : ℤ) | 4 => (56695284710064000000 : ℤ) | _ => 0) | 3 => (match j.val with | 0 => (-72569964428881920000 : ℤ) | 1 => (0 : ℤ) | 2 => (1451399288577638400000 : ℤ) | 3 => (1741679146293166080000 : ℤ) | 4 => (362849822144409600000 : ℤ) | _ => 0) | 4 => (match j.val with | 0 => (-22678113884025600000 : ℤ) | 1 => (90712455536102400000 : ℤ) | 2 => (56695284710064000000 : ℤ) | 3 => (362849822144409600000 : ℤ) | 4 => (419545106854473600000 : ℤ) | _ => 0) | _ => 0
def n6_B2Z_5 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (36783402299804160000 : ℤ) | 1 => (-5981041024358400000 : ℤ) | 2 => (-709500991514515200000 : ℤ) | 3 => (-870839573146583040000 : ℤ) | 4 => (-204103024956230400000 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (-5981041024358400000 : ℤ) | 1 => (71772492292300800000 : ℤ) | 2 => (-194383833291648000000 : ℤ) | 3 => (0 : ℤ) | 4 => (272137366608307200000 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-709500991514515200000 : ℤ) | 1 => (-194383833291648000000 : ℤ) | 2 => (15040449100941264000000 : ℤ) | 3 => (17416791462931660800000 : ℤ) | 4 => (2891459520213264000000 : ℤ) | _ => 0) | 3 => (match j.val with | 0 => (-870839573146583040000 : ℤ) | 1 => (0 : ℤ) | 2 => (17416791462931660800000 : ℤ) | 3 => (20900149755517992960000 : ℤ) | 4 => (4354197865732915200000 : ℤ) | _ => 0) | 4 => (match j.val with | 0 => (-204103024956230400000 : ℤ) | 1 => (272137366608307200000 : ℤ) | 2 => (2891459520213264000000 : ℤ) | 3 => (4354197865732915200000 : ℤ) | 4 => (1938978737084188800000 : ℤ) | _ => 0) | _ => 0

lemma n6_inv_5 : ∀ i j : Fin 5,
    sumZ (fun k => if hk : k < 5 then n6_MZ_5 i ⟨k, hk⟩ * n6_wZ_5 ⟨k, hk⟩ * n6_MZ_5 ⟨k, hk⟩ j else 0) 5 * n6_wZ_5 i =
    if i = j then n6_Dw_5 ^ 2 else 0 := by decide

lemma n6_B_5 : ∀ i j : Fin 5,
    sumZ (fun k => if hk : k < 5 then n6_MZ_5 i ⟨k, hk⟩ * n6_wZ_5 ⟨k, hk⟩ * familyV_aZ_j (n6_js 5 ⟨k, hk⟩) * n6_MZ_5 ⟨k, hk⟩ j else 0) 5 =
    n6_BZ_5 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_B2_5 : ∀ i j : Fin 5,
    sumZ (fun k => if hk : k < 5 then n6_MZ_5 i ⟨k, hk⟩ * n6_wZ_5 ⟨k, hk⟩ * (familyV_aZ_j (n6_js 5 ⟨k, hk⟩) ^ 2) * n6_MZ_5 ⟨k, hk⟩ j else 0) 5 =
    n6_B2Z_5 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_RC_5 : ∀ i j : Fin 5,
    let aZ := fun k : Fin 5 => familyV_aZ_j (n6_js 5 k)
    let eZ := fun k : Fin 5 => familyV_eZ_j (n6_js 5 k)
    let t_aba := aZ i * n6_BZ_5 i j * aZ j
    let t_bab := sumZ (fun k => if hk : k < 5 then n6_BZ_5 i ⟨k, hk⟩ * n6_wZ_5 ⟨k, hk⟩ * aZ ⟨k, hk⟩ * n6_BZ_5 ⟨k, hk⟩ j else 0) 5
    let t_ba2 := n6_BZ_5 i j * aZ j ^ 2
    let t_a2b := aZ i ^ 2 * n6_BZ_5 i j
    let t_ab2 := aZ i * n6_B2Z_5 i j
    let t_b2a := n6_B2Z_5 i j * aZ j
    let t_me := sumZ (fun k => if hk : k < 5 then n6_MZ_5 i ⟨k, hk⟩ * n6_wZ_5 ⟨k, hk⟩ * eZ ⟨k, hk⟩ * n6_MZ_5 ⟨k, hk⟩ j else 0) 5
    (n6_Dw_5 ^ 2 * familyV_De * n6_wZ_5 i) * (2 * t_aba - t_ba2 - t_a2b + t_ab2 + t_b2a) - 2 * familyV_De * n6_wZ_5 i * t_bab =
    (n6_Dw_5 ^ 2 * familyV_Da ^ 3 * n6_wZ_5 i) * t_me - (if i = j then n6_Dw_5 ^ 4 * familyV_Da ^ 3 * eZ i else 0) := by decide

noncomputable def F_n6_sector_5 : SymmInvolution 5 where
  mat := intFactorMat n6_Dw_5 n6_wZ_5 n6_MZ_5
  symm := intFactorMat_symm n6_Dw_5 n6_wZ_5 n6_MZ_5 (by decide)
  sq := intFactorMat_sq n6_Dw_5 n6_wZ_5 n6_MZ_5 (by decide) (by decide) n6_inv_5

theorem familyV_sector_5_blockRC :
    BlockRC F_n6_sector_5.mat
      (fun i => (familyV_aZ_j (n6_js 5 i) : ℝ) / (familyV_Da : ℝ))
      (fun i => (familyV_eZ_j (n6_js 5 i) : ℝ) / (familyV_De : ℝ)) :=
  intFactor_blockRC n6_Dw_5 familyV_Da familyV_De n6_wZ_5
    (fun k => familyV_aZ_j (n6_js 5 k)) (fun k => familyV_eZ_j (n6_js 5 k))
    n6_MZ_5 n6_BZ_5 n6_B2Z_5 (by decide) (by decide) (by decide) (by decide)
    n6_inv_5 n6_B_5 n6_B2_5 n6_RC_5


def n6_Dw_6 : ℤ := 359610451200
def n6_wZ_6 : Fin 4 → ℤ := fun i => match i.val with | 0 => (12474 : ℤ) | 1 => (648 : ℤ) | 2 => (176 : ℤ) | 3 => (243 : ℤ) | _ => 0
def n6_MZ_6 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (4804800 : ℤ) | 1 => (-50450400 : ℤ) | 2 => (151351200 : ℤ) | 3 => (-134534400 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (-50450400 : ℤ) | 1 => (327927600 : ℤ) | 2 => (-227026800 : ℤ) | 3 => (-605404800 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (151351200 : ℤ) | 1 => (-227026800 : ℤ) | 2 => (-1362160800 : ℤ) | 3 => (-605404800 : ℤ) | _ => 0) | 3 => (match j.val with | 0 => (-134534400 : ℤ) | 1 => (-605404800 : ℤ) | 2 => (-605404800 : ℤ) | 3 => (-134534400 : ℤ) | _ => 0) | _ => 0
def n6_BZ_6 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (49243904433884160000 : ℤ) | 1 => (-81641209982492160000 : ℤ) | 2 => (-408206049912460800000 : ℤ) | 3 => (-217709893286645760000 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (-81641209982492160000 : ℤ) | 1 => (204103024956230400000 : ℤ) | 2 => (367385444921214720000 : ℤ) | 3 => (544274733216614400000 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-408206049912460800000 : ℤ) | 1 => (367385444921214720000 : ℤ) | 2 => (4776010783975791360000 : ℤ) | 3 => (979694519789905920000 : ℤ) | _ => 0) | 3 => (match j.val with | 0 => (-217709893286645760000 : ℤ) | 1 => (544274733216614400000 : ℤ) | 2 => (979694519789905920000 : ℤ) | 3 => (1451399288577638400000 : ℤ) | _ => 0) | _ => 0
def n6_B2Z_6 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (583151499874944000000 : ℤ) | 1 => (-898053309807413760000 : ℤ) | 2 => (-5143396228897006080000 : ℤ) | 3 => (-2394808826153103360000 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (-898053309807413760000 : ℤ) | 1 => (1592003594658597120000 : ℤ) | 2 => (6980323453503079680000 : ℤ) | 3 => (4245342919089592320000 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-5143396228897006080000 : ℤ) | 1 => (6980323453503079680000 : ℤ) | 2 => (49597035064363987200000 : ℤ) | 3 => (18614195876008212480000 : ℤ) | _ => 0) | 3 => (match j.val with | 0 => (-2394808826153103360000 : ℤ) | 1 => (4245342919089592320000 : ℤ) | 2 => (18614195876008212480000 : ℤ) | 3 => (11320914450905579520000 : ℤ) | _ => 0) | _ => 0

lemma n6_inv_6 : ∀ i j : Fin 4,
    sumZ (fun k => if hk : k < 4 then n6_MZ_6 i ⟨k, hk⟩ * n6_wZ_6 ⟨k, hk⟩ * n6_MZ_6 ⟨k, hk⟩ j else 0) 4 * n6_wZ_6 i =
    if i = j then n6_Dw_6 ^ 2 else 0 := by decide

lemma n6_B_6 : ∀ i j : Fin 4,
    sumZ (fun k => if hk : k < 4 then n6_MZ_6 i ⟨k, hk⟩ * n6_wZ_6 ⟨k, hk⟩ * familyV_aZ_j (n6_js 6 ⟨k, hk⟩) * n6_MZ_6 ⟨k, hk⟩ j else 0) 4 =
    n6_BZ_6 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_B2_6 : ∀ i j : Fin 4,
    sumZ (fun k => if hk : k < 4 then n6_MZ_6 i ⟨k, hk⟩ * n6_wZ_6 ⟨k, hk⟩ * (familyV_aZ_j (n6_js 6 ⟨k, hk⟩) ^ 2) * n6_MZ_6 ⟨k, hk⟩ j else 0) 4 =
    n6_B2Z_6 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_RC_6 : ∀ i j : Fin 4,
    let aZ := fun k : Fin 4 => familyV_aZ_j (n6_js 6 k)
    let eZ := fun k : Fin 4 => familyV_eZ_j (n6_js 6 k)
    let t_aba := aZ i * n6_BZ_6 i j * aZ j
    let t_bab := sumZ (fun k => if hk : k < 4 then n6_BZ_6 i ⟨k, hk⟩ * n6_wZ_6 ⟨k, hk⟩ * aZ ⟨k, hk⟩ * n6_BZ_6 ⟨k, hk⟩ j else 0) 4
    let t_ba2 := n6_BZ_6 i j * aZ j ^ 2
    let t_a2b := aZ i ^ 2 * n6_BZ_6 i j
    let t_ab2 := aZ i * n6_B2Z_6 i j
    let t_b2a := n6_B2Z_6 i j * aZ j
    let t_me := sumZ (fun k => if hk : k < 4 then n6_MZ_6 i ⟨k, hk⟩ * n6_wZ_6 ⟨k, hk⟩ * eZ ⟨k, hk⟩ * n6_MZ_6 ⟨k, hk⟩ j else 0) 4
    (n6_Dw_6 ^ 2 * familyV_De * n6_wZ_6 i) * (2 * t_aba - t_ba2 - t_a2b + t_ab2 + t_b2a) - 2 * familyV_De * n6_wZ_6 i * t_bab =
    (n6_Dw_6 ^ 2 * familyV_Da ^ 3 * n6_wZ_6 i) * t_me - (if i = j then n6_Dw_6 ^ 4 * familyV_Da ^ 3 * eZ i else 0) := by decide

noncomputable def F_n6_sector_6 : SymmInvolution 4 where
  mat := intFactorMat n6_Dw_6 n6_wZ_6 n6_MZ_6
  symm := intFactorMat_symm n6_Dw_6 n6_wZ_6 n6_MZ_6 (by decide)
  sq := intFactorMat_sq n6_Dw_6 n6_wZ_6 n6_MZ_6 (by decide) (by decide) n6_inv_6

theorem familyV_sector_6_blockRC :
    BlockRC F_n6_sector_6.mat
      (fun i => (familyV_aZ_j (n6_js 6 i) : ℝ) / (familyV_Da : ℝ))
      (fun i => (familyV_eZ_j (n6_js 6 i) : ℝ) / (familyV_De : ℝ)) :=
  intFactor_blockRC n6_Dw_6 familyV_Da familyV_De n6_wZ_6
    (fun k => familyV_aZ_j (n6_js 6 k)) (fun k => familyV_eZ_j (n6_js 6 k))
    n6_MZ_6 n6_BZ_6 n6_B2Z_6 (by decide) (by decide) (by decide) (by decide)
    n6_inv_6 n6_B_6 n6_B2_6 n6_RC_6


def n6_Dw_7 : ℤ := 6792641856000
def n6_wZ_7 : Fin 3 → ℤ := fun i => match i.val with | 0 => (39168 : ℤ) | 1 => (4675 : ℤ) | 2 => (3600 : ℤ) | _ => 0
def n6_MZ_7 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (-47297250 : ℤ) | 1 => (302702400 : ℤ) | 2 => (-428828400 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (302702400 : ℤ) | 1 => (-726485760 : ℤ) | 2 => (-1029188160 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-428828400 : ℤ) | 1 => (-1029188160 : ℤ) | 2 => (-428828400 : ℤ) | _ => 0) | _ => 0
def n6_BZ_7 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (5140372480379136000000 : ℤ) | 1 => (-12336893952909926400000 : ℤ) | 2 => (-17477266433289062400000 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (-12336893952909926400000 : ℤ) | 1 => (29608545486983823360000 : ℤ) | 2 => (41945439439893749760000 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-17477266433289062400000 : ℤ) | 1 => (41945439439893749760000 : ℤ) | 2 => (59422705873182812160000 : ℤ) | _ => 0) | _ => 0
def n6_B2Z_7 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (61684469764549632000000 : ℤ) | 1 => (-148042727434919116800000 : ℤ) | 2 => (-209727197199468748800000 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (-148042727434919116800000 : ℤ) | 1 => (355302545843805880320000 : ℤ) | 2 => (503345273278724997120000 : ℤ) | _ => 0) | 2 => (match j.val with | 0 => (-209727197199468748800000 : ℤ) | 1 => (503345273278724997120000 : ℤ) | 2 => (713072470478193745920000 : ℤ) | _ => 0) | _ => 0

lemma n6_inv_7 : ∀ i j : Fin 3,
    sumZ (fun k => if hk : k < 3 then n6_MZ_7 i ⟨k, hk⟩ * n6_wZ_7 ⟨k, hk⟩ * n6_MZ_7 ⟨k, hk⟩ j else 0) 3 * n6_wZ_7 i =
    if i = j then n6_Dw_7 ^ 2 else 0 := by decide

lemma n6_B_7 : ∀ i j : Fin 3,
    sumZ (fun k => if hk : k < 3 then n6_MZ_7 i ⟨k, hk⟩ * n6_wZ_7 ⟨k, hk⟩ * familyV_aZ_j (n6_js 7 ⟨k, hk⟩) * n6_MZ_7 ⟨k, hk⟩ j else 0) 3 =
    n6_BZ_7 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_B2_7 : ∀ i j : Fin 3,
    sumZ (fun k => if hk : k < 3 then n6_MZ_7 i ⟨k, hk⟩ * n6_wZ_7 ⟨k, hk⟩ * (familyV_aZ_j (n6_js 7 ⟨k, hk⟩) ^ 2) * n6_MZ_7 ⟨k, hk⟩ j else 0) 3 =
    n6_B2Z_7 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_RC_7 : ∀ i j : Fin 3,
    let aZ := fun k : Fin 3 => familyV_aZ_j (n6_js 7 k)
    let eZ := fun k : Fin 3 => familyV_eZ_j (n6_js 7 k)
    let t_aba := aZ i * n6_BZ_7 i j * aZ j
    let t_bab := sumZ (fun k => if hk : k < 3 then n6_BZ_7 i ⟨k, hk⟩ * n6_wZ_7 ⟨k, hk⟩ * aZ ⟨k, hk⟩ * n6_BZ_7 ⟨k, hk⟩ j else 0) 3
    let t_ba2 := n6_BZ_7 i j * aZ j ^ 2
    let t_a2b := aZ i ^ 2 * n6_BZ_7 i j
    let t_ab2 := aZ i * n6_B2Z_7 i j
    let t_b2a := n6_B2Z_7 i j * aZ j
    let t_me := sumZ (fun k => if hk : k < 3 then n6_MZ_7 i ⟨k, hk⟩ * n6_wZ_7 ⟨k, hk⟩ * eZ ⟨k, hk⟩ * n6_MZ_7 ⟨k, hk⟩ j else 0) 3
    (n6_Dw_7 ^ 2 * familyV_De * n6_wZ_7 i) * (2 * t_aba - t_ba2 - t_a2b + t_ab2 + t_b2a) - 2 * familyV_De * n6_wZ_7 i * t_bab =
    (n6_Dw_7 ^ 2 * familyV_Da ^ 3 * n6_wZ_7 i) * t_me - (if i = j then n6_Dw_7 ^ 4 * familyV_Da ^ 3 * eZ i else 0) := by decide

noncomputable def F_n6_sector_7 : SymmInvolution 3 where
  mat := intFactorMat n6_Dw_7 n6_wZ_7 n6_MZ_7
  symm := intFactorMat_symm n6_Dw_7 n6_wZ_7 n6_MZ_7 (by decide)
  sq := intFactorMat_sq n6_Dw_7 n6_wZ_7 n6_MZ_7 (by decide) (by decide) n6_inv_7

theorem familyV_sector_7_blockRC :
    BlockRC F_n6_sector_7.mat
      (fun i => (familyV_aZ_j (n6_js 7 i) : ℝ) / (familyV_Da : ℝ))
      (fun i => (familyV_eZ_j (n6_js 7 i) : ℝ) / (familyV_De : ℝ)) :=
  intFactor_blockRC n6_Dw_7 familyV_Da familyV_De n6_wZ_7
    (fun k => familyV_aZ_j (n6_js 7 k)) (fun k => familyV_eZ_j (n6_js 7 k))
    n6_MZ_7 n6_BZ_7 n6_B2Z_7 (by decide) (by decide) (by decide) (by decide)
    n6_inv_7 n6_B_7 n6_B2_7 n6_RC_7


def n6_Dw_8 : ℤ := 1235025792
def n6_wZ_8 : Fin 2 → ℤ := fun i => match i.val with | 0 => (3 : ℤ) | 1 => (1 : ℤ) | _ => 0
def n6_MZ_8 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (205837632 : ℤ) | 1 => (-617512896 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (-617512896 : ℤ) | 1 => (-617512896 : ℤ) | _ => 0) | _ => 0
def n6_BZ_8 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (1525288706905227264 : ℤ) | 1 => (-4575866120715681792 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (-4575866120715681792 : ℤ) | 1 => (13727598362147045376 : ℤ) | _ => 0) | _ => 0
def n6_B2Z_8 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (18303464482862727168 : ℤ) | 1 => (-54910393448588181504 : ℤ) | _ => 0) | 1 => (match j.val with | 0 => (-54910393448588181504 : ℤ) | 1 => (164731180345764544512 : ℤ) | _ => 0) | _ => 0

lemma n6_inv_8 : ∀ i j : Fin 2,
    sumZ (fun k => if hk : k < 2 then n6_MZ_8 i ⟨k, hk⟩ * n6_wZ_8 ⟨k, hk⟩ * n6_MZ_8 ⟨k, hk⟩ j else 0) 2 * n6_wZ_8 i =
    if i = j then n6_Dw_8 ^ 2 else 0 := by decide

lemma n6_B_8 : ∀ i j : Fin 2,
    sumZ (fun k => if hk : k < 2 then n6_MZ_8 i ⟨k, hk⟩ * n6_wZ_8 ⟨k, hk⟩ * familyV_aZ_j (n6_js 8 ⟨k, hk⟩) * n6_MZ_8 ⟨k, hk⟩ j else 0) 2 =
    n6_BZ_8 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_B2_8 : ∀ i j : Fin 2,
    sumZ (fun k => if hk : k < 2 then n6_MZ_8 i ⟨k, hk⟩ * n6_wZ_8 ⟨k, hk⟩ * (familyV_aZ_j (n6_js 8 ⟨k, hk⟩) ^ 2) * n6_MZ_8 ⟨k, hk⟩ j else 0) 2 =
    n6_B2Z_8 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_RC_8 : ∀ i j : Fin 2,
    let aZ := fun k : Fin 2 => familyV_aZ_j (n6_js 8 k)
    let eZ := fun k : Fin 2 => familyV_eZ_j (n6_js 8 k)
    let t_aba := aZ i * n6_BZ_8 i j * aZ j
    let t_bab := sumZ (fun k => if hk : k < 2 then n6_BZ_8 i ⟨k, hk⟩ * n6_wZ_8 ⟨k, hk⟩ * aZ ⟨k, hk⟩ * n6_BZ_8 ⟨k, hk⟩ j else 0) 2
    let t_ba2 := n6_BZ_8 i j * aZ j ^ 2
    let t_a2b := aZ i ^ 2 * n6_BZ_8 i j
    let t_ab2 := aZ i * n6_B2Z_8 i j
    let t_b2a := n6_B2Z_8 i j * aZ j
    let t_me := sumZ (fun k => if hk : k < 2 then n6_MZ_8 i ⟨k, hk⟩ * n6_wZ_8 ⟨k, hk⟩ * eZ ⟨k, hk⟩ * n6_MZ_8 ⟨k, hk⟩ j else 0) 2
    (n6_Dw_8 ^ 2 * familyV_De * n6_wZ_8 i) * (2 * t_aba - t_ba2 - t_a2b + t_ab2 + t_b2a) - 2 * familyV_De * n6_wZ_8 i * t_bab =
    (n6_Dw_8 ^ 2 * familyV_Da ^ 3 * n6_wZ_8 i) * t_me - (if i = j then n6_Dw_8 ^ 4 * familyV_Da ^ 3 * eZ i else 0) := by decide

noncomputable def F_n6_sector_8 : SymmInvolution 2 where
  mat := intFactorMat n6_Dw_8 n6_wZ_8 n6_MZ_8
  symm := intFactorMat_symm n6_Dw_8 n6_wZ_8 n6_MZ_8 (by decide)
  sq := intFactorMat_sq n6_Dw_8 n6_wZ_8 n6_MZ_8 (by decide) (by decide) n6_inv_8

theorem familyV_sector_8_blockRC :
    BlockRC F_n6_sector_8.mat
      (fun i => (familyV_aZ_j (n6_js 8 i) : ℝ) / (familyV_Da : ℝ))
      (fun i => (familyV_eZ_j (n6_js 8 i) : ℝ) / (familyV_De : ℝ)) :=
  intFactor_blockRC n6_Dw_8 familyV_Da familyV_De n6_wZ_8
    (fun k => familyV_aZ_j (n6_js 8 k)) (fun k => familyV_eZ_j (n6_js 8 k))
    n6_MZ_8 n6_BZ_8 n6_B2Z_8 (by decide) (by decide) (by decide) (by decide)
    n6_inv_8 n6_B_8 n6_B2_8 n6_RC_8


def n6_Dw_9 : ℤ := 325909584
def n6_wZ_9 : Fin 1 → ℤ := fun i => match i.val with | 0 => (1 : ℤ) | _ => 0
def n6_MZ_9 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (-325909584 : ℤ) | _ => 0) | _ => 0
def n6_BZ_9 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (0 : ℤ) | _ => 0) | _ => 0
def n6_B2Z_9 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun i j => match i.val with | 0 => (match j.val with | 0 => (0 : ℤ) | _ => 0) | _ => 0

lemma n6_inv_9 : ∀ i j : Fin 1,
    sumZ (fun k => if hk : k < 1 then n6_MZ_9 i ⟨k, hk⟩ * n6_wZ_9 ⟨k, hk⟩ * n6_MZ_9 ⟨k, hk⟩ j else 0) 1 * n6_wZ_9 i =
    if i = j then n6_Dw_9 ^ 2 else 0 := by decide

lemma n6_B_9 : ∀ i j : Fin 1,
    sumZ (fun k => if hk : k < 1 then n6_MZ_9 i ⟨k, hk⟩ * n6_wZ_9 ⟨k, hk⟩ * familyV_aZ_j (n6_js 9 ⟨k, hk⟩) * n6_MZ_9 ⟨k, hk⟩ j else 0) 1 =
    n6_BZ_9 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_B2_9 : ∀ i j : Fin 1,
    sumZ (fun k => if hk : k < 1 then n6_MZ_9 i ⟨k, hk⟩ * n6_wZ_9 ⟨k, hk⟩ * (familyV_aZ_j (n6_js 9 ⟨k, hk⟩) ^ 2) * n6_MZ_9 ⟨k, hk⟩ j else 0) 1 =
    n6_B2Z_9 i j := by intro i j; fin_cases i <;> fin_cases j <;> decide

lemma n6_RC_9 : ∀ i j : Fin 1,
    let aZ := fun k : Fin 1 => familyV_aZ_j (n6_js 9 k)
    let eZ := fun k : Fin 1 => familyV_eZ_j (n6_js 9 k)
    let t_aba := aZ i * n6_BZ_9 i j * aZ j
    let t_bab := sumZ (fun k => if hk : k < 1 then n6_BZ_9 i ⟨k, hk⟩ * n6_wZ_9 ⟨k, hk⟩ * aZ ⟨k, hk⟩ * n6_BZ_9 ⟨k, hk⟩ j else 0) 1
    let t_ba2 := n6_BZ_9 i j * aZ j ^ 2
    let t_a2b := aZ i ^ 2 * n6_BZ_9 i j
    let t_ab2 := aZ i * n6_B2Z_9 i j
    let t_b2a := n6_B2Z_9 i j * aZ j
    let t_me := sumZ (fun k => if hk : k < 1 then n6_MZ_9 i ⟨k, hk⟩ * n6_wZ_9 ⟨k, hk⟩ * eZ ⟨k, hk⟩ * n6_MZ_9 ⟨k, hk⟩ j else 0) 1
    (n6_Dw_9 ^ 2 * familyV_De * n6_wZ_9 i) * (2 * t_aba - t_ba2 - t_a2b + t_ab2 + t_b2a) - 2 * familyV_De * n6_wZ_9 i * t_bab =
    (n6_Dw_9 ^ 2 * familyV_Da ^ 3 * n6_wZ_9 i) * t_me - (if i = j then n6_Dw_9 ^ 4 * familyV_Da ^ 3 * eZ i else 0) := by decide

noncomputable def F_n6_sector_9 : SymmInvolution 1 where
  mat := intFactorMat n6_Dw_9 n6_wZ_9 n6_MZ_9
  symm := intFactorMat_symm n6_Dw_9 n6_wZ_9 n6_MZ_9 (by decide)
  sq := intFactorMat_sq n6_Dw_9 n6_wZ_9 n6_MZ_9 (by decide) (by decide) n6_inv_9

theorem familyV_sector_9_blockRC :
    BlockRC F_n6_sector_9.mat
      (fun i => (familyV_aZ_j (n6_js 9 i) : ℝ) / (familyV_Da : ℝ))
      (fun i => (familyV_eZ_j (n6_js 9 i) : ℝ) / (familyV_De : ℝ)) :=
  intFactor_blockRC n6_Dw_9 familyV_Da familyV_De n6_wZ_9
    (fun k => familyV_aZ_j (n6_js 9 k)) (fun k => familyV_eZ_j (n6_js 9 k))
    n6_MZ_9 n6_BZ_9 n6_B2Z_9 (by decide) (by decide) (by decide) (by decide)
    n6_inv_9 n6_B_9 n6_B2_9 n6_RC_9


/-- Unified `SymmInvolution` for every total-spin sector `J ∈ {0..9}` of `n = 6` (`S = 3`). -/
noncomputable def F_n6_sector : (J : Fin 10) → SymmInvolution (n6_dim J)
  | ⟨0, _⟩ => F_n6_sector_0 | ⟨1, _⟩ => F_n6_sector_1 | ⟨2, _⟩ => F_n6_sector_2
  | ⟨3, _⟩ => F_n6_sector_3 | ⟨4, _⟩ => F_n6_sector_4 | ⟨5, _⟩ => F_n6_sector_5
  | ⟨6, _⟩ => F_n6_sector_6 | ⟨7, _⟩ => F_n6_sector_7 | ⟨8, _⟩ => F_n6_sector_8
  | ⟨9, _⟩ => F_n6_sector_9

/-- **Full-sector sufficiency of Family V (`n = 6`, spin-3 `G₂`)**:
Every single total-spin sector `J ∈ {0, 1, …, 9}` of `V_3^{\otimes 3}` satisfies `BlockRC`
with the exact Wigner-6j recoupling matrix `F_n6_sector J` and common auxiliary spectrum `e_V`! -/
theorem familyV_all_sectors_blockRC (J : Fin 10) :
    BlockRC (F_n6_sector J).mat
      (fun i => (familyV_aZ_j (n6_js J i) : ℝ) / (familyV_Da : ℝ))
      (fun i => (familyV_eZ_j (n6_js J i) : ℝ) / (familyV_De : ℝ)) := by
  fin_cases J
  · exact familyV_sector_0_blockRC
  · exact familyV_sector_1_blockRC
  · exact familyV_sector_2_blockRC
  · exact familyV_sector_3_blockRC
  · exact familyV_sector_4_blockRC
  · exact familyV_sector_5_blockRC
  · exact familyV_sector_6_blockRC
  · exact familyV_sector_7_blockRC
  · exact familyV_sector_8_blockRC
  · exact familyV_sector_9_blockRC

end AllSpin
