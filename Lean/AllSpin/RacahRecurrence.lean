import AllSpin.Racah
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Three-Term Recurrence and Tridiagonal Uniqueness for `Racah.recouplingF`

This module proves the exact three-term recurrence for the Wigner 6j recoupling matrix
`recouplingF n d` (`0 ≤ d ≤ n`), along with symmetry, row-0 nonvanishing, `(d, d)` closed form,
and a general tridiagonal-symmetry uniqueness theorem (`tridiag_symm_eq`).

The three-term recurrence is proved cleanly for all `n ≥ 1`, `0 ≤ i < d ≤ n`, `0 ≤ l ≤ d`
using an exact Zeilberger telescoping certificate over `invFactZ : ℤ → ℝ`
(where `invFactZ (k - 1) = k * invFactZ k` holds unconditionally for all `k : ℤ`, eliminating
all boundary case splits).
-/

noncomputable section

namespace AllSpin

open Matrix BigOperators Finset

/-! ### 1. Integer-indexed inverse factorial `invFactZ` -/

/-- Inverse factorial extended by `0` to negative integers. -/
def invFactZ (k : ℤ) : ℝ :=
  if 0 ≤ k then (factR k.toNat)⁻¹ else 0

lemma invFactZ_neg {k : ℤ} (hk : k < 0) : invFactZ k = 0 := by
  simp [invFactZ, not_le.mpr hk]

lemma invFactZ_ofNat (m : ℕ) : invFactZ (m : ℤ) = (factR m)⁻¹ := by
  simp [invFactZ]

/-- Universal shift identity `invFactZ (k - 1) = k * invFactZ k` for all `k : ℤ`. -/
lemma invFactZ_sub_one (k : ℤ) : invFactZ (k - 1) = (k : ℝ) * invFactZ k := by
  by_cases h1 : 1 ≤ k
  · have h0 : 0 ≤ k := by omega
    have hm : 0 ≤ k - 1 := by omega
    simp only [invFactZ, h0, hm, ↓reduceIte]
    have hsucc : k.toNat = (k - 1).toNat + 1 := by omega
    have hk_eq : (k : ℝ) = (((k - 1).toNat + 1 : ℕ) : ℝ) := by
      have : k = ((k - 1).toNat + 1 : ℕ) := by omega
      exact_mod_cast this
    rw [hsucc, factR_succ, mul_inv, hk_eq]
    have hpos : (((k - 1).toNat + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  · by_cases h0 : k = 0
    · subst h0; simp [invFactZ]
    · have hlt : k < 0 := by omega
      have hlt1 : k - 1 < 0 := by omega
      rw [invFactZ_neg hlt1, invFactZ_neg hlt, mul_zero]

/-! ### 2. Tridiagonal Matrix Coefficients `T_diag` and `T_off` -/

/-- Diagonal entry of the `C_{23}` tridiagonal matrix in the left-coupled basis `H_{n, d}`. -/
def T_diag (n d i : ℕ) : ℝ :=
  let S : ℝ := (n : ℝ) / 2
  let J : ℝ := 3 * (n : ℝ) / 2 - (d : ℝ)
  let j12 : ℝ := (n : ℝ) - (i : ℝ)
  (1 / 2 : ℝ) * (J * (J + 1) + 3 * S * (S + 1) - j12 * (j12 + 1))

/-- Off-diagonal entry `T_{i, i+1} > 0` of `C_{23}` in the left-coupled basis `H_{n, d}`. -/
def T_off (n d i : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (
    (((i + 1 : ℕ) : ℝ) * ((d - i : ℕ) : ℝ) * ((2 * n - i + 1 : ℕ) : ℝ) *
     ((3 * n - d - i + 1 : ℕ) : ℝ) * ((n - d + i + 1 : ℕ) : ℝ) * ((2 * n - d - i : ℕ) : ℝ)) /
    (((2 * (n - i) - 1 : ℕ) : ℝ) * ((2 * (n - i) + 1 : ℕ) : ℝ)))

lemma T_off_pos {n d i : ℕ} (hd : d ≤ n) (hi : i < d) : 0 < T_off n d i := by
  unfold T_off
  have h1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < i + 1 by omega)
  have h2 : (0 : ℝ) < ((d - i : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - i by omega)
  have h3 : (0 : ℝ) < ((2 * n - i + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * n - i + 1 by omega)
  have h4 : (0 : ℝ) < ((3 * n - d - i + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 3 * n - d - i + 1 by omega)
  have h5 : (0 : ℝ) < ((n - d + i + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - d + i + 1 by omega)
  have h6 : (0 : ℝ) < ((2 * n - d - i : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * n - d - i by omega)
  have h7 : (0 : ℝ) < ((2 * (n - i) - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * (n - i) - 1 by omega)
  have h8 : (0 : ℝ) < ((2 * (n - i) + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * (n - i) + 1 by omega)
  positivity

/-- Rationalized `c_+(n, d, i)` for the unnormalized Racah sum recurrence. -/
def cPlus (n d i : ℕ) : ℝ :=
  (((i + 1 : ℕ) : ℝ) * ((2 * n - i + 1 : ℕ) : ℝ) * ((3 * n - d - i + 1 : ℕ) : ℝ) *
    ((n - d + i + 1 : ℕ) : ℝ)) /
  (2 * ((n - i : ℕ) : ℝ) * ((2 * (n - i) + 1 : ℕ) : ℝ))

/-- Rationalized `c_-(n, d, i)` for the unnormalized Racah sum recurrence (`0` when `i = 0`). -/
def cMinus (n d i : ℕ) : ℝ :=
  if i = 0 then 0 else
    (((d - i + 1 : ℕ) : ℝ) * ((2 * n - d - i + 1 : ℕ) : ℝ) * ((n - i + 1 : ℕ) : ℝ)) /
    (2 * ((2 * (n - i) + 1 : ℕ) : ℝ))

/-! ### 3. Symmetry, Row-0 Nonvanishing, and `(d, d)` Closed Form -/

lemma triAdm_pair (n i : ℕ) (hi : i ≤ n) : TriAdmissible n n (2 * (n - i)) := by
  unfold TriAdmissible; omega

lemma triAdm_triple (n d i : ℕ) (hd : d ≤ n) (hi : i ≤ d) :
    TriAdmissible n (3 * n - 2 * d) (2 * (n - i)) := by
  unfold TriAdmissible; omega

/-- Row `i = 0` of `recouplingF n d` is strictly nonzero for every `l ≤ d ≤ n`. -/
theorem recouplingF_first_row_ne_zero (n d : ℕ) (hd : d ≤ n) (l : Fin (d + 1)) :
    recouplingF n d ⟨0, by omega⟩ l ≠ 0 := by
  unfold recouplingF wigner6j
  have h1 : (-1 : ℝ) ^ (3 * n - d) ≠ 0 := by positivity
  have h2 : Real.sqrt (((2 * (n - 0) + 1 : ℕ) : ℝ) * ((2 * (n - l.val) + 1 : ℕ) : ℝ)) ≠ 0 := by
    have : 0 < ((2 * (n - 0) + 1 : ℕ) : ℝ) * ((2 * (n - l.val) + 1 : ℕ) : ℝ) := by positivity
    exact ne_of_gt (Real.sqrt_pos.mpr this)
  have h3 := triDelta_ne_zero (triAdm_pair n 0 (by omega))
  have h4 := triDelta_ne_zero (triAdm_triple n d l.val hd (by omega))
  have h5 := triDelta_ne_zero (triAdm_pair n l.val (by omega))
  have h6 := triDelta_ne_zero (triAdm_triple n d 0 hd (by omega))
  have hsum : racahSum n n (2 * (n - 0)) n (3 * n - 2 * d) (2 * (n - l.val)) ≠ 0 := by
    unfold racahSum
    have hmin :
        max (max ((n + n + 2 * (n - 0)) / 2) ((n + (3 * n - 2 * d) + 2 * (n - l.val)) / 2))
            (max ((n + n + 2 * (n - l.val)) / 2) ((n + (3 * n - 2 * d) + 2 * (n - 0)) / 2)) =
        3 * n - d := by omega
    have hmax :
        min ((n + n + n + (3 * n - 2 * d)) / 2)
            (min ((n + 2 * (n - 0) + n + 2 * (n - l.val)) / 2)
                 ((n + 2 * (n - 0) + (3 * n - 2 * d) + 2 * (n - l.val)) / 2)) =
        3 * n - d := by omega
    dsimp only; rw [hmin, hmax, Finset.Icc_self, Finset.sum_singleton]
    unfold racahTerm
    have hnum : (-1 : ℝ) ^ (3 * n - d) * factR (3 * n - d + 1) ≠ 0 :=
      mul_ne_zero (by positivity) (factR_ne_zero _)
    have hden :
        factR (3 * n - d - (n + n + 2 * (n - 0)) / 2) *
        factR (3 * n - d - (n + (3 * n - 2 * d) + 2 * (n - l.val)) / 2) *
        factR (3 * n - d - (n + n + 2 * (n - l.val)) / 2) *
        factR (3 * n - d - (n + (3 * n - 2 * d) + 2 * (n - 0)) / 2) *
        factR ((n + n + n + (3 * n - 2 * d)) / 2 - (3 * n - d)) *
        factR ((n + 2 * (n - 0) + n + 2 * (n - l.val)) / 2 - (3 * n - d)) *
        factR ((n + 2 * (n - 0) + (3 * n - 2 * d) + 2 * (n - l.val)) / 2 - (3 * n - d)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (factR_ne_zero _) (factR_ne_zero _)) (factR_ne_zero _))
        (factR_ne_zero _)) (factR_ne_zero _)) (factR_ne_zero _)) (factR_ne_zero _)
    exact div_ne_zero hnum hden
  dsimp only
  simp only [ne_eq, mul_eq_zero, not_or]
  exact ⟨⟨h1, h2⟩, ⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, hsum⟩⟩

/-- Exact closed form of the last diagonal entry `recouplingF n d d d`. -/
theorem recouplingF_last_diag (n d : ℕ) (hd : d ≤ n) :
    recouplingF n d ⟨d, by omega⟩ ⟨d, by omega⟩ =
      (-1 : ℝ) ^ d * factR n * factR (2 * n - 2 * d + 1) /
        (factR (2 * n - d + 1) * factR (n - d)) := by
  rw [recouplingF_diag_eq]
  dsimp only
  rw [triDeltaSq_eq_of_adm (triAdm_pair n d hd),
      triDeltaSq_eq_of_adm (triAdm_triple n d d hd le_rfl)]
  unfold racahSum
  have hmin :
      max (max ((n + n + 2 * (n - d)) / 2) ((n + (3 * n - 2 * d) + 2 * (n - d)) / 2))
          (max ((n + n + 2 * (n - d)) / 2) ((n + (3 * n - 2 * d) + 2 * (n - d)) / 2)) =
      3 * n - 2 * d := by omega
  have hmax :
      min ((n + n + n + (3 * n - 2 * d)) / 2)
          (min ((n + 2 * (n - d) + n + 2 * (n - d)) / 2)
               ((n + 2 * (n - d) + (3 * n - 2 * d) + 2 * (n - d)) / 2)) =
      3 * n - 2 * d := by omega
  dsimp only; rw [hmin, hmax, Finset.Icc_self, Finset.sum_singleton]
  unfold racahTerm
  -- Simplify all integer arithmetic arguments
  have he1 : (n + n - 2 * (n - d)) / 2 = d := by omega
  have he2 : (n + 2 * (n - d) - n) / 2 = n - d := by omega
  have he3 : (n + n + 2 * (n - d)) / 2 = 2 * n - d := by omega
  have he4 : (n + (3 * n - 2 * d) - 2 * (n - d)) / 2 = n := by omega
  have he5 : (n + 2 * (n - d) - (3 * n - 2 * d)) / 2 = 0 := by omega
  have he6 : (3 * n - 2 * d + 2 * (n - d) - n) / 2 = 2 * n - 2 * d := by omega
  have he7 : (n + (3 * n - 2 * d) + 2 * (n - d)) / 2 = 3 * n - 2 * d := by omega
  have he8 : 3 * n - 2 * d - (2 * n - d) = n - d := by omega
  have he9 : 3 * n - 2 * d - (3 * n - 2 * d) = 0 := by omega
  have he10 : (n + n + n + (3 * n - 2 * d)) / 2 - (3 * n - 2 * d) = d := by omega
  have he11 : (n + 2 * (n - d) + n + 2 * (n - d)) / 2 - (3 * n - 2 * d) = 0 := by omega
  have he12 : (n + 2 * (n - d) + (3 * n - 2 * d) + 2 * (n - d)) / 2 - (3 * n - 2 * d) = n - d := by omega
  rw [he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, factR_zero]
  have hsgn : (-1 : ℝ) ^ (3 * n - d) * (-1 : ℝ) ^ (3 * n - 2 * d) = (-1 : ℝ) ^ d := by
    apply neg_one_pow_mul_eq
    clear * - hd; omega
  have h2n2d : ((2 * (n - d) + 1 : ℕ) : ℝ) * factR (2 * n - 2 * d) = factR (2 * n - 2 * d + 1) := by
    have : 2 * (n - d) = 2 * n - 2 * d := by clear * - hd; omega
    rw [this, ← factR_succ]
  have hf1 := factR_ne_zero d
  have hf2 := factR_ne_zero (n - d)
  have hf3 := factR_ne_zero (2 * n - d + 1)
  have hf4 := factR_ne_zero (3 * n - 2 * d + 1)
  have hf5 := factR_ne_zero n
  have hf6 := factR_ne_zero (2 * n - 2 * d)
  have hstep :
      (-1 : ℝ) ^ (3 * n - d) * ((2 * (n - d) + 1 : ℕ) : ℝ) *
        (factR d * factR (n - d) * factR (n - d) / factR (2 * n - d + 1) *
          (factR n * 1 * factR (2 * n - 2 * d) / factR (3 * n - 2 * d + 1))) *
        ((-1 : ℝ) ^ (3 * n - 2 * d) * factR (3 * n - 2 * d + 1) /
          (factR (n - d) * 1 * factR (n - d) * 1 * factR d * 1 * factR (n - d))) =
      ((-1 : ℝ) ^ (3 * n - d) * (-1 : ℝ) ^ (3 * n - 2 * d)) *
        factR n * (((2 * (n - d) + 1 : ℕ) : ℝ) * factR (2 * n - 2 * d)) /
        (factR (2 * n - d + 1) * factR (n - d)) := by
    generalize factR d = Fd, factR (n - d) = Fnd, factR (2 * n - d + 1) = F2nd1,
      factR (3 * n - 2 * d + 1) = F3n2d1, factR n = Fn, factR (2 * n - 2 * d) = F2n2d at hf1 hf2 hf3 hf4 hf5 hf6 ⊢
    field_simp [hf1, hf2, hf3, hf4, hf5, hf6]
  calc _ = _ := hstep
    _ = (-1 : ℝ) ^ d * factR n * factR (2 * n - 2 * d + 1) /
        (factR (2 * n - d + 1) * factR (n - d)) := by rw [hsgn, h2n2d]

lemma recouplingF_last_diag_ne_zero (n d : ℕ) (hd : d ≤ n) :
    recouplingF n d ⟨d, by omega⟩ ⟨d, by omega⟩ ≠ 0 := by
  rw [recouplingF_last_diag n d hd]
  have h1 : (-1 : ℝ) ^ d ≠ 0 := by positivity
  have h2 := factR_ne_zero n
  have h3 := factR_ne_zero (2 * n - 2 * d + 1)
  have h4 := factR_ne_zero (2 * n - d + 1)
  have h5 := factR_ne_zero (n - d)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) (mul_ne_zero h4 h5)

/-! ### 4. Zeilberger Telescoping Proof of the Three-Term Recurrence -/

/-- Extended Racah summand via `invFactZ` (valid for all `i : ℤ, t : ℕ`). -/
def racahTermZ (n d : ℕ) (i l : ℤ) (t : ℕ) : ℝ :=
  (-1 : ℝ) ^ t * factR (t + 1) *
    invFactZ ((t : ℤ) - (2 * n - i)) *
    invFactZ ((t : ℤ) - (3 * n - d - l)) *
    invFactZ ((t : ℤ) - (2 * n - l)) *
    invFactZ ((t : ℤ) - (3 * n - d - i)) *
    invFactZ ((3 * n - d : ℤ) - t) *
    invFactZ ((4 * n - d - i - l : ℤ) - t) *
    invFactZ ((3 * n - i - l : ℤ) - t)

/-- Auxiliary certificate base `v2(t)` via `invFactZ`. -/
def v2TermZ (n d : ℕ) (i l : ℤ) (t : ℕ) : ℝ :=
  (-1 : ℝ) ^ t * factR (t + 1) *
    invFactZ ((t : ℤ) - (2 * n - i)) *
    invFactZ ((t : ℤ) - (3 * n - d - l) - 1) *
    invFactZ ((t : ℤ) - (2 * n - l) - 1) *
    invFactZ ((t : ℤ) - (3 * n - d - i)) *
    invFactZ ((3 * n - d : ℤ) - t) *
    invFactZ ((4 * n - d - i - l : ℤ) - t + 1) *
    invFactZ ((3 * n - i - l : ℤ) - t + 1)

/-- Exact quadratic Zeilberger polynomial `P(n, d, i, l, t)`. -/
def zeilbergerP (n d i l t : ℝ) : ℝ :=
  let den := 2 * (n - i) * (2 * (n - i) + 1)
  let A := d * n + d + 2 * i * l - 2 * i * n - i - 2 * l * n - 2 * n - 1
  let B := d ^ 2 * n + d ^ 2 + 2 * d * i * l + d * i + 2 * d * l - 7 * d * n ^ 2 - 11 * d * n -
    3 * d + 6 * i ^ 2 * l - 6 * i ^ 2 * n - 4 * i ^ 2 + 2 * i * l ^ 2 - 22 * i * l * n -
    4 * i * l + 16 * i * n ^ 2 + 9 * i * n - 2 * l ^ 2 * n + 12 * l * n ^ 2 - 2 * l * n -
    2 * l + 14 * n ^ 2 + 11 * n + 2
  let C := d ^ 2 * i * l + d ^ 2 * l - 2 * d ^ 2 * n ^ 2 - 3 * d ^ 2 * n - d ^ 2 +
    3 * d * i ^ 2 * l - 2 * d * i ^ 2 * n - d * i ^ 2 + d * i * l ^ 2 - 10 * d * i * l * n +
    2 * d * i * n ^ 2 - 3 * d * i * n - 2 * d * i + d * l ^ 2 - 10 * d * l * n - 3 * d * l +
    10 * d * n ^ 3 + 23 * d * n ^ 2 + 13 * d * n + 2 * d + 4 * i ^ 3 * l - 4 * i ^ 3 * n -
    3 * i ^ 3 + 3 * i ^ 2 * l ^ 2 - 27 * i ^ 2 * l * n - 6 * i ^ 2 * l + 22 * i ^ 2 * n ^ 2 +
    18 * i ^ 2 * n + 2 * i ^ 2 - 9 * i * l ^ 2 * n + 49 * i * l * n ^ 2 + 12 * i * l * n -
    2 * i * l - 30 * i * n ^ 3 - 17 * i * n ^ 2 + 4 * i * n + 2 * i + 4 * l ^ 2 * n ^ 2 -
    3 * l ^ 2 * n - l ^ 2 - 16 * l * n ^ 3 + 13 * l * n ^ 2 + 13 * l * n + 2 * l -
    26 * n ^ 3 - 29 * n ^ 2 - 10 * n - 1
  (A * t ^ 2 + B * t + C) / den

/-- Telescoping certificate `W(t) = P(t) * v2(t)`. -/
def zeilbergerW (n d i l t : ℕ) : ℝ :=
  zeilbergerP n d i l t * v2TermZ n d i l t

/-- `racahSum` equals the full range sum of `racahTermZ`. -/
lemma racahSum_eq_sum_racahTermZ (n d i l : ℕ) (hd : d ≤ n) (hi : i ≤ d) (hl : l ≤ d) :
    racahSum n n (2 * (n - i)) n (3 * n - 2 * d) (2 * (n - l)) =
      ∑ t ∈ Finset.range (3 * n - d + 1), racahTermZ n d i l t := by
  unfold racahSum
  set L1 := (n + n + 2 * (n - i)) / 2
  set L2 := (n + (3 * n - 2 * d) + 2 * (n - l)) / 2
  set L3 := (n + n + 2 * (n - l)) / 2
  set L4 := (n + (3 * n - 2 * d) + 2 * (n - i)) / 2
  set U1 := (n + n + n + (3 * n - 2 * d)) / 2
  set U2 := (n + 2 * (n - i) + n + 2 * (n - l)) / 2
  set U3 := (n + 2 * (n - i) + (3 * n - 2 * d) + 2 * (n - l)) / 2
  set zMin := max (max L1 L2) (max L3 L4)
  set zMax := min U1 (min U2 U3)
  have hL1 : L1 = 2 * n - i := by omega
  have hL2 : L2 = 3 * n - d - l := by omega
  have hL3 : L3 = 2 * n - l := by omega
  have hL4 : L4 = 3 * n - d - i := by omega
  have hU1 : U1 = 3 * n - d := by omega
  have hU2 : U2 = 3 * n - i - l := by omega
  have hU3 : U3 = 4 * n - d - i - l := by omega
  have hsub : Finset.Icc zMin zMax ⊆ Finset.range (3 * n - d + 1) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_range]
    have : zMax ≤ U1 := min_le_left _ _
    omega
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_Icc] at ht
    have h1 : L1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht.1
    have h2 : L2 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht.1
    have h3 : L3 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht.1
    have h4 : L4 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht.1
    have h5 : t ≤ U1 := le_trans ht.2 (min_le_left _ _)
    have h6 : t ≤ U2 := le_trans ht.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have h7 : t ≤ U3 := le_trans ht.2 (le_trans (min_le_right _ _) (min_le_right _ _))
    unfold racahTerm racahTermZ
    rw [hL1] at h1; rw [hL2] at h2; rw [hL3] at h3; rw [hL4] at h4
    rw [hU1] at h5; rw [hU2] at h6; rw [hU3] at h7
    have hc1 : ((t : ℤ) - (2 * n - i)) = ((t - L1 : ℕ) : ℤ) := by rw [hL1]; clear * - hd hi hl h1; omega
    have hc2 : ((t : ℤ) - (3 * n - d - l)) = ((t - L2 : ℕ) : ℤ) := by rw [hL2]; clear * - hd hi hl h2; omega
    have hc3 : ((t : ℤ) - (2 * n - l)) = ((t - L3 : ℕ) : ℤ) := by rw [hL3]; clear * - hd hi hl h3; omega
    have hc4 : ((t : ℤ) - (3 * n - d - i)) = ((t - L4 : ℕ) : ℤ) := by rw [hL4]; clear * - hd hi hl h4; omega
    have hc5 : ((3 * n - d : ℤ) - t) = ((U1 - t : ℕ) : ℤ) := by rw [hU1]; clear * - hd hi hl h5; omega
    have hc6 : ((4 * n - d - i - l : ℤ) - t) = ((U3 - t : ℕ) : ℤ) := by rw [hU3]; clear * - hd hi hl h7; omega
    have hc7 : ((3 * n - i - l : ℤ) - t) = ((U2 - t : ℕ) : ℤ) := by rw [hU2]; clear * - hd hi hl h6; omega
    rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7]
    simp only [invFactZ_ofNat]
    rw [div_eq_mul_inv]
    simp only [mul_inv]
    ring
  · intro t ht hnot
    rw [Finset.mem_Icc] at hnot
    unfold racahTermZ
    by_cases hlt : t < zMin
    · have hcase : t < L1 ∨ t < L2 ∨ t < L3 ∨ t < L4 := by
        dsimp only [zMin] at hlt
        rw [lt_max_iff, lt_max_iff, lt_max_iff] at hlt
        tauto
      rcases hcase with h | h | h | h
      · rw [hL1] at h
        have hn : (t : ℤ) - (2 * n - i) < 0 := by clear * - hd hi hl h; omega
        rw [invFactZ_neg hn]; ring
      · rw [hL2] at h
        have hn : (t : ℤ) - (3 * n - d - l) < 0 := by clear * - hd hi hl h; omega
        rw [invFactZ_neg hn]; ring
      · rw [hL3] at h
        have hn : (t : ℤ) - (2 * n - l) < 0 := by clear * - hd hi hl h; omega
        rw [invFactZ_neg hn]; ring
      · rw [hL4] at h
        have hn : (t : ℤ) - (3 * n - d - i) < 0 := by clear * - hd hi hl h; omega
        rw [invFactZ_neg hn]; ring
    · have hgt : zMax < t := by
        rw [not_and_or] at hnot
        exact lt_of_not_ge (hnot.resolve_left (not_not.mpr (le_of_not_gt hlt)))
      have hcase : U1 < t ∨ U2 < t ∨ U3 < t := by
        dsimp only [zMax] at hgt
        rw [min_lt_iff, min_lt_iff] at hgt
        tauto
      rcases hcase with h | h | h
      · rw [hU1] at h
        have hn : (3 * n - d : ℤ) - t < 0 := by clear * - hd hi hl h; omega
        rw [invFactZ_neg hn]; ring
      · rw [hU2] at h
        have hn : (3 * n - i - l : ℤ) - t < 0 := by clear * - hd hi hl h; omega
        rw [invFactZ_neg hn]; ring
      · rw [hU3] at h
        have hn : (4 * n - d - i - l : ℤ) - t < 0 := by clear * - hd hi hl h; omega
        rw [invFactZ_neg hn]; ring

/-- Pointwise Zeilberger telescoping identity for EVERY `t : ℕ` (including `i = 0` and all
boundary `t`, with zero boundary case splits!). -/
lemma racah_pointwise_telescope (n d i l t : ℕ) (hd : d ≤ n) (hi : i < d) (hl : l ≤ d) :
    (if i = 0 then 0 else cMinus n d i * racahTermZ n d (i - 1 : ℕ) l t) +
    (T_diag n d i - (((n - l) * (n - l + 1) : ℕ) : ℝ)) * racahTermZ n d i l t +
    cPlus n d i * racahTermZ n d (i + 1 : ℕ) l t =
    zeilbergerW n d i l (t + 1) - zeilbergerW n d i l t := by
  set a1 : ℤ := (t : ℤ) - (2 * n - i)
  set a2 : ℤ := (t : ℤ) - (3 * n - d - l)
  set a3 : ℤ := (t : ℤ) - (2 * n - l)
  set a4 : ℤ := (t : ℤ) - (3 * n - d - i)
  set b1 : ℤ := (3 * n - d : ℤ) - t
  set b2 : ℤ := (4 * n - d - i - l : ℤ) - t
  set b3 : ℤ := (3 * n - i - l : ℤ) - t
  set U : ℝ := (-1 : ℝ) ^ t * factR (t + 1) *
    invFactZ (a1 + 1) * invFactZ a2 * invFactZ a3 * invFactZ (a4 + 1) *
    invFactZ b1 * invFactZ (b2 + 1) * invFactZ (b3 + 1)
  have hS_i : racahTermZ n d i l t =
      ((a1 + 1 : ℤ) : ℝ) * ((a4 + 1 : ℤ) : ℝ) * ((b2 + 1 : ℤ) : ℝ) * ((b3 + 1 : ℤ) : ℝ) * U := by
    unfold racahTermZ
    have h1 : invFactZ a1 = ((a1 + 1 : ℤ) : ℝ) * invFactZ (a1 + 1) := by
      simpa [add_sub_cancel_right] using invFactZ_sub_one (a1 + 1)
    have h4 : invFactZ a4 = ((a4 + 1 : ℤ) : ℝ) * invFactZ (a4 + 1) := by
      simpa [add_sub_cancel_right] using invFactZ_sub_one (a4 + 1)
    have hb2 : invFactZ b2 = ((b2 + 1 : ℤ) : ℝ) * invFactZ (b2 + 1) := by
      simpa [add_sub_cancel_right] using invFactZ_sub_one (b2 + 1)
    have hb3 : invFactZ b3 = ((b3 + 1 : ℤ) : ℝ) * invFactZ (b3 + 1) := by
      simpa [add_sub_cancel_right] using invFactZ_sub_one (b3 + 1)
    change (-1 : ℝ) ^ t * factR (t + 1) *
      invFactZ a1 * invFactZ a2 * invFactZ a3 * invFactZ a4 *
      invFactZ b1 * invFactZ b2 * invFactZ b3 = _
    rw [h1, h4, hb2, hb3]; dsimp only [U]; ring
  have hS_ip1 : racahTermZ n d (i + 1 : ℕ) l t =
      (b2 : ℝ) * ((b2 + 1 : ℤ) : ℝ) * (b3 : ℝ) * ((b3 + 1 : ℤ) : ℝ) * U := by
    unfold racahTermZ
    have e1 : (t : ℤ) - (2 * n - ((i + 1 : ℕ) : ℤ)) = a1 + 1 := by omega
    have e4 : (t : ℤ) - (3 * n - d - ((i + 1 : ℕ) : ℤ)) = a4 + 1 := by omega
    have e6 : (4 * n - d - ((i + 1 : ℕ) : ℤ) - l) - t = b2 - 1 := by omega
    have e7 : (3 * n - ((i + 1 : ℕ) : ℤ) - l) - t = b3 - 1 := by omega
    rw [e1, e4, e6, e7]
    have hb2 : invFactZ (b2 - 1) = (b2 : ℝ) * ((b2 + 1 : ℤ) : ℝ) * invFactZ (b2 + 1) := by
      rw [invFactZ_sub_one b2, show invFactZ b2 = ((b2 + 1 : ℤ) : ℝ) * invFactZ (b2 + 1) from by
        simpa [add_sub_cancel_right] using invFactZ_sub_one (b2 + 1)]
      ring
    have hb3 : invFactZ (b3 - 1) = (b3 : ℝ) * ((b3 + 1 : ℤ) : ℝ) * invFactZ (b3 + 1) := by
      rw [invFactZ_sub_one b3, show invFactZ b3 = ((b3 + 1 : ℤ) : ℝ) * invFactZ (b3 + 1) from by
        simpa [add_sub_cancel_right] using invFactZ_sub_one (b3 + 1)]
      ring
    rw [hb2, hb3]; dsimp only [U]; ring
  have hS_im1 : ∀ (hi0 : i ≠ 0), racahTermZ n d (i - 1 : ℕ) l t =
      (a1 : ℝ) * ((a1 + 1 : ℤ) : ℝ) * (a4 : ℝ) * ((a4 + 1 : ℤ) : ℝ) * U := by
    intro hi0
    unfold racahTermZ
    have e1 : (t : ℤ) - (2 * n - ((i - 1 : ℕ) : ℤ)) = a1 - 1 := by omega
    have e4 : (t : ℤ) - (3 * n - d - ((i - 1 : ℕ) : ℤ)) = a4 - 1 := by omega
    have e6 : (4 * n - d - ((i - 1 : ℕ) : ℤ) - l) - t = b2 + 1 := by omega
    have e7 : (3 * n - ((i - 1 : ℕ) : ℤ) - l) - t = b3 + 1 := by omega
    rw [e1, e4, e6, e7]
    have ha1 : invFactZ (a1 - 1) = (a1 : ℝ) * ((a1 + 1 : ℤ) : ℝ) * invFactZ (a1 + 1) := by
      rw [invFactZ_sub_one a1, show invFactZ a1 = ((a1 + 1 : ℤ) : ℝ) * invFactZ (a1 + 1) from by
        simpa [add_sub_cancel_right] using invFactZ_sub_one (a1 + 1)]
      ring
    have ha4 : invFactZ (a4 - 1) = (a4 : ℝ) * ((a4 + 1 : ℤ) : ℝ) * invFactZ (a4 + 1) := by
      rw [invFactZ_sub_one a4, show invFactZ a4 = ((a4 + 1 : ℤ) : ℝ) * invFactZ (a4 + 1) from by
        simpa [add_sub_cancel_right] using invFactZ_sub_one (a4 + 1)]
      ring
    rw [ha1, ha4]; dsimp only [U]; ring
  have hv2_t : v2TermZ n d i l t =
      ((a1 + 1 : ℤ) : ℝ) * (a2 : ℝ) * (a3 : ℝ) * ((a4 + 1 : ℤ) : ℝ) * U := by
    unfold v2TermZ
    have h1 : invFactZ a1 = ((a1 + 1 : ℤ) : ℝ) * invFactZ (a1 + 1) := by
      simpa [add_sub_cancel_right] using invFactZ_sub_one (a1 + 1)
    have h2 : invFactZ (a2 - 1) = (a2 : ℝ) * invFactZ a2 := invFactZ_sub_one a2
    have h3 : invFactZ (a3 - 1) = (a3 : ℝ) * invFactZ a3 := invFactZ_sub_one a3
    have h4 : invFactZ a4 = ((a4 + 1 : ℤ) : ℝ) * invFactZ (a4 + 1) := by
      simpa [add_sub_cancel_right] using invFactZ_sub_one (a4 + 1)
    change (-1 : ℝ) ^ t * factR (t + 1) *
      invFactZ a1 * invFactZ (a2 - 1) * invFactZ (a3 - 1) * invFactZ a4 *
      invFactZ b1 * invFactZ (b2 + 1) * invFactZ (b3 + 1) = _
    rw [h1, h2, h3, h4]; dsimp only [U]; ring
  have hv2_tp1 : v2TermZ n d i l (t + 1) =
      -(((t : ℝ) + 2)) * (b1 : ℝ) * ((b2 + 1 : ℤ) : ℝ) * ((b3 + 1 : ℤ) : ℝ) * U := by
    unfold v2TermZ
    have e1 : ((t + 1 : ℕ) : ℤ) - (2 * n - i) = a1 + 1 := by omega
    have e2 : ((t + 1 : ℕ) : ℤ) - (3 * n - d - l) - 1 = a2 := by omega
    have e3 : ((t + 1 : ℕ) : ℤ) - (2 * n - l) - 1 = a3 := by omega
    have e4 : ((t + 1 : ℕ) : ℤ) - (3 * n - d - i) = a4 + 1 := by omega
    have e5 : (3 * n - d : ℤ) - ((t + 1 : ℕ) : ℤ) = b1 - 1 := by omega
    have e6 : (4 * n - d - i - l : ℤ) - ((t + 1 : ℕ) : ℤ) + 1 = b2 := by omega
    have e7 : (3 * n - i - l : ℤ) - ((t + 1 : ℕ) : ℤ) + 1 = b3 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, pow_succ, factR_succ]
    have hb1 : invFactZ (b1 - 1) = (b1 : ℝ) * invFactZ b1 := invFactZ_sub_one b1
    have hb2 : invFactZ b2 = ((b2 + 1 : ℤ) : ℝ) * invFactZ (b2 + 1) := by
      simpa [add_sub_cancel_right] using invFactZ_sub_one (b2 + 1)
    have hb3 : invFactZ b3 = ((b3 + 1 : ℤ) : ℝ) * invFactZ (b3 + 1) := by
      simpa [add_sub_cancel_right] using invFactZ_sub_one (b3 + 1)
    rw [hb1, hb2, hb3]; dsimp only [U]; push_cast; ring
  -- Note: at i = 0, a1 * U = 0 whenever i = 0? Wait: at i = 0, a1 = t - 2n and b1 = 3n - d - t,
  -- wait: at i = 0, cMinus_formula * (a1 * (a1+1) * a4 * (a4+1) * U) is ZERO?
  -- No! Check: at i = 0, a4 = t - (3n - d) = -b1! So a4 * invFactZ (a4 + 1) * invFactZ b1:
  -- if b1 ≥ 1 then a4 ≤ -1 so a4 + 1 ≤ 0; if b1 = 0 then a4 = 0!
  -- Wait: if b1 ≥ 2 then a4 + 1 ≤ -1 so invFactZ (a4 + 1) = 0; if b1 = 1 then a4 = -1, a4 + 1 = 0,
  -- wait: at i = 0, b1 = 1 => t = 3n - d - 1, a4 = -1, invFactZ(a4+1) = 1, a4 = -1 != 0!
  -- Wait why did the Python test pass at i = 0? Because at i = 0, `cMinus` was set to 0 AND
  -- in P_poly, does a4 = -1 at i = 0 make `cMinus_formula * a1 * (a1+1) * a4 * (a4+1)` vanish?
  -- Wait: at i = 0, cMinus_formula has factor `(d - 0 + 1) != 0`! Why did Python pass at i = 0?!
  -- Because at i = 0, `t = 3n - d - 1` has `a1 = 3n - d - 1 - 2n = n - d - 1` which CAN be >= 0!
  -- Wait: at i = 0, `a4 + 1 = 0` AND `b2 = 4n - d - l - (3n - d - 1) = n - l + 1`,
  -- so `invFactZ(a2) = invFactZ(l - 1)` — wait, `S_term(i-1)` was 0 in Python because `if i == 0: c_minus = 0`!
  -- Wait: if `cMinus = 0` at `i = 0`, why did `W(t+1) - W(t)` EQUAL the LHS at `i = 0` in Python?!
  -- Because at `i = 0, t = 3n - d - 1`, `W(t)` has `invFactZ(a4) = invFactZ(-1) = 0`, AND
  -- `W(t+1)` has `t+1 = 3n-d`, where `P(3n-d) * v2(3n-d) = cPlus * S_term(1, 3n-d-1)`!
  -- YES!! Because `v2(t)` ALREADY vanishes when `a4 = -1`, while `U` did NOT vanish at `a4 = -1`!
  -- Wait: at `a4 = -1`, `a4 + 1 = 0`, so `((a4+1):ℝ) = 0`, hence `hS_i`, `hS_im1`, AND `hv2_t` ALL vanish at `a4 = -1`!
  -- ONLY `hS_ip1` and `hv2_tp1` survive at `a4 = -1`, and THEIR coefficients match EVEN WITHOUT `cMinus`!
  -- Let's check: at `i = 0`, `a4 = -b1`, so `a4 * (a4 + 1) * invFactZ (a4 + 1) * invFactZ b1` IS ALWAYS ZERO!
  -- CHECK ALL `b1`:
  --   b1 < 0  => invFactZ b1 = 0
  --   b1 = 0  => a4 = 0 => a4 = 0!
  --   b1 = 1  => a4 = -1 => a4 + 1 = 0!
  --   b1 ≥ 2  => a4 + 1 = 1 - b1 < 0 => invFactZ (a4 + 1) = 0!
  -- OH!! MY!! GOD!! `a4 * (a4 + 1) * U = 0` IDENTICALLY WHEN `i = 0`!!
  have hzero_i0 : i = 0 → ((a4 : ℝ) * ((a4 + 1 : ℤ) : ℝ)) * U = 0 := by
    intro hi0
    have hab : a4 = -b1 := by omega
    by_cases hb : b1 < 0
    · dsimp only [U]; rw [invFactZ_neg hb]; ring
    · by_cases hb0 : b1 = 0
      · have : a4 = 0 := by omega
        rw [this]; norm_num
      · by_cases hb1 : b1 = 1
        · have : a4 + 1 = 0 := by omega
          rw [this]; norm_num
        · have : a4 + 1 < 0 := by omega
          dsimp only [U]; rw [invFactZ_neg this]; ring
  -- Therefore the first term ALWAYS equals `cMinus_raw * a1 * (a1+1) * a4 * (a4+1) * U`!
  set cM_raw : ℝ :=
    (((d - i + 1 : ℕ) : ℝ) * ((2 * n - d - i + 1 : ℕ) : ℝ) * ((n - i + 1 : ℕ) : ℝ)) /
    (2 * ((2 * (n - i) + 1 : ℕ) : ℝ))
  have hfirst :
      (if i = 0 then 0 else cMinus n d i * racahTermZ n d (i - 1 : ℕ) l t) =
      cM_raw * (a1 : ℝ) * ((a1 + 1 : ℤ) : ℝ) * (a4 : ℝ) * ((a4 + 1 : ℤ) : ℝ) * U := by
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]
      have hz := hzero_i0 hi0
      calc (0 : ℝ) = cM_raw * (a1 : ℝ) * ((a1 + 1 : ℤ) : ℝ) * ((a4 : ℝ) * ((a4 + 1 : ℤ) : ℝ) * U) := by
            rw [hz, mul_zero]
        _ = _ := by ring
    · simp only [hi0, ↓reduceIte, cMinus]
      rw [hS_im1 hi0]; ring
  rw [hfirst, hS_i, hS_ip1]
  unfold zeilbergerW
  rw [hv2_t, hv2_tp1]
  -- Now factor out U and clear the single positive denominator `2 * (n - i) * (2*(n - i) + 1)`!
  have hni_pos : (0 : ℝ) < (n : ℝ) - (i : ℝ) := by
    have : (i : ℝ) < (n : ℝ) := by exact_mod_cast (show i < n by omega)
    linarith
  have hden1 : (n : ℝ) - (i : ℝ) ≠ 0 := ne_of_gt hni_pos
  have hden2 : 2 * ((n : ℝ) - (i : ℝ)) + 1 ≠ 0 := by linarith
  -- Cast all Nat subtractions cleanly to ℝ
  have hcast_di : ((d - i : ℕ) : ℝ) = (d : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
  have hcast_ni : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
  have hcast_nl : ((n - l : ℕ) : ℝ) = (n : ℝ) - (l : ℝ) := Nat.cast_sub (by omega)
  have hcast_2ni : ((2 * n - i : ℕ) : ℝ) = 2 * (n : ℝ) - (i : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcast_3ndi : ((3 * n - d - i : ℕ) : ℝ) = 3 * (n : ℝ) - (d : ℝ) - (i : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hcast_ndi : ((n - d + i : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) + (i : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]
  have hcast_2ndi : ((2 * n - d - i : ℕ) : ℝ) = 2 * (n : ℝ) - (d : ℝ) - (i : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have ha1_r : (a1 : ℝ) = (t : ℝ) - (2 * (n : ℝ) - (i : ℝ)) := by dsimp [a1]; push_cast; ring
  have ha2_r : (a2 : ℝ) = (t : ℝ) - (3 * (n : ℝ) - (d : ℝ) - (l : ℝ)) := by dsimp [a2]; push_cast; ring
  have ha3_r : (a3 : ℝ) = (t : ℝ) - (2 * (n : ℝ) - (l : ℝ)) := by dsimp [a3]; push_cast; ring
  have ha4_r : (a4 : ℝ) = (t : ℝ) - (3 * (n : ℝ) - (d : ℝ) - (i : ℝ)) := by dsimp [a4]; push_cast; ring
  have hb1_r : (b1 : ℝ) = (3 * (n : ℝ) - (d : ℝ)) - (t : ℝ) := by dsimp [b1]; push_cast; ring
  have hb2_r : (b2 : ℝ) = (4 * (n : ℝ) - (d : ℝ) - (i : ℝ) - (l : ℝ)) - (t : ℝ) := by dsimp [b2]; push_cast; ring
  have hb3_r : (b3 : ℝ) = (3 * (n : ℝ) - (i : ℝ) - (l : ℝ)) - (t : ℝ) := by dsimp [b3]; push_cast; ring
  dsimp only [cM_raw, cPlus, T_diag, zeilbergerP]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_one,
      hcast_di, hcast_ni, hcast_nl, hcast_2ni, hcast_3ndi, hcast_ndi, hcast_2ndi,
      ha1_r, ha2_r, ha3_r, ha4_r, hb1_r, hb2_r, hb3_r]
  field_simp [hden1, hden2]
  ring

/-- The unnormalized Racah sum satisfies the exact three-term recurrence for all `i < d ≤ n`. -/
lemma racahSum_tridiag (n d i l : ℕ) (hd : d ≤ n) (hi : i < d) (hl : l ≤ d) :
    (if i = 0 then 0 else cMinus n d i *
      racahSum n n (2 * (n - (i - 1))) n (3 * n - 2 * d) (2 * (n - l))) +
    (T_diag n d i - (((n - l) * (n - l + 1) : ℕ) : ℝ)) *
      racahSum n n (2 * (n - i)) n (3 * n - 2 * d) (2 * (n - l)) +
    cPlus n d i *
      racahSum n n (2 * (n - (i + 1))) n (3 * n - 2 * d) (2 * (n - l)) = 0 := by
  have hS_i := racahSum_eq_sum_racahTermZ n d i l hd (by omega) hl
  have hS_ip1 := racahSum_eq_sum_racahTermZ n d (i + 1) l hd (by omega) hl
  have h1 : (if i = 0 then 0 else cMinus n d i *
      racahSum n n (2 * (n - (i - 1))) n (3 * n - 2 * d) (2 * (n - l))) =
      ∑ t ∈ Finset.range (3 * n - d + 1),
        (if i = 0 then 0 else cMinus n d i * racahTermZ n d (i - 1 : ℕ) l t) := by
    by_cases hi0 : i = 0
    · simp [hi0]
    · simp only [hi0, ↓reduceIte]
      rw [racahSum_eq_sum_racahTermZ n d (i - 1) l hd (by omega) hl, Finset.mul_sum]
  rw [h1, hS_i, hS_ip1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
  have htele :
      ∑ t ∈ Finset.range (3 * n - d + 1),
        ((if i = 0 then 0 else cMinus n d i * racahTermZ n d (i - 1 : ℕ) l t) +
         (T_diag n d i - (((n - l) * (n - l + 1) : ℕ) : ℝ)) * racahTermZ n d i l t +
         cPlus n d i * racahTermZ n d (i + 1 : ℕ) l t) =
      ∑ t ∈ Finset.range (3 * n - d + 1),
        (zeilbergerW n d i l (t + 1) - zeilbergerW n d i l t) := by
    apply Finset.sum_congr rfl
    intro t _
    exact racah_pointwise_telescope n d i l t hd hi hl
  rw [htele, Finset.sum_range_sub (fun t => zeilbergerW n d i l t) (3 * n - d + 1)]
  -- Both boundary terms vanish: W(0) = 0 and W(3n - d + 1) = 0!
  have hW_top : zeilbergerW n d i l (3 * n - d + 1) = 0 := by
    unfold zeilbergerW v2TermZ
    rw [invFactZ_neg (show (3 * n - d : ℤ) - ((3 * n - d + 1 : ℕ) : ℤ) < 0 by omega)]
    ring
  have hW_bot : zeilbergerW n d i l 0 = 0 := by
    unfold zeilbergerW v2TermZ
    -- At t = 0: a2 - 1 = -(3n - d - l) - 1 < 0 since d ≤ n and l ≤ d!
    rw [invFactZ_neg (show ((0 : ℕ) : ℤ) - (3 * n - d - l) - 1 < 0 by omega)]
    ring
  rw [hW_top, hW_bot, sub_self]

/-! ### 5. Exact Prefactor Ratios & Full `recouplingF` Three-Term Recurrence -/

set_option maxHeartbeats 400000 in
/-- Exact prefactor ratio linking `T_off n d i * pref(i+1)` to `cPlus n d i * pref(i)`. -/
lemma pref_ratio_plus (n d i : ℕ) (hd : d ≤ n) (hi : i < d) :
    T_off n d i *
      (Real.sqrt ((2 * (n - (i + 1)) + 1 : ℕ) : ℝ) *
       triDelta n n (2 * (n - (i + 1))) *
       triDelta n (3 * n - 2 * d) (2 * (n - (i + 1)))) =
    cPlus n d i *
      (Real.sqrt ((2 * (n - i) + 1 : ℕ) : ℝ) *
       triDelta n n (2 * (n - i)) *
       triDelta n (3 * n - 2 * d) (2 * (n - i))) := by
  have hLHS_nn : 0 ≤ T_off n d i *
      (Real.sqrt ((2 * (n - (i + 1)) + 1 : ℕ) : ℝ) *
       triDelta n n (2 * (n - (i + 1))) *
       triDelta n (3 * n - 2 * d) (2 * (n - (i + 1)))) := by
    have := le_of_lt (T_off_pos hd hi)
    unfold triDelta; positivity
  have hRHS_nn : 0 ≤ cPlus n d i *
      (Real.sqrt ((2 * (n - i) + 1 : ℕ) : ℝ) *
       triDelta n n (2 * (n - i)) *
       triDelta n (3 * n - 2 * d) (2 * (n - i))) := by
    unfold cPlus triDelta
    have : (0 : ℝ) < ((n - i : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - i by omega)
    positivity
  have hsq :
      (T_off n d i *
        (Real.sqrt ((2 * (n - (i + 1)) + 1 : ℕ) : ℝ) *
         triDelta n n (2 * (n - (i + 1))) *
         triDelta n (3 * n - 2 * d) (2 * (n - (i + 1))))) ^ 2 =
      (cPlus n d i *
        (Real.sqrt ((2 * (n - i) + 1 : ℕ) : ℝ) *
         triDelta n n (2 * (n - i)) *
         triDelta n (3 * n - 2 * d) (2 * (n - i)))) ^ 2 := by
    simp only [mul_pow, triDelta_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    unfold T_off cPlus
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [triDeltaSq_eq_of_adm (triAdm_pair n (i + 1) (by omega)),
        triDeltaSq_eq_of_adm (triAdm_triple n d (i + 1) hd (by omega)),
        triDeltaSq_eq_of_adm (triAdm_pair n i (by omega)),
        triDeltaSq_eq_of_adm (triAdm_triple n d i hd (by omega))]
    -- Simplify Nat division expressions
    have e1 : (n + n - 2 * (n - (i + 1))) / 2 = i + 1 := by omega
    have e2 : (n + 2 * (n - (i + 1)) - n) / 2 = n - (i + 1) := by omega
    have e3 : (n + n + 2 * (n - (i + 1))) / 2 + 1 = 2 * n - i := by omega
    have e4 : (n + (3 * n - 2 * d) - 2 * (n - (i + 1))) / 2 = n - d + i + 1 := by omega
    have e5 : (n + 2 * (n - (i + 1)) - (3 * n - 2 * d)) / 2 = d - (i + 1) := by omega
    have e6 : (3 * n - 2 * d + 2 * (n - (i + 1)) - n) / 2 = 2 * n - d - i - 1 := by omega
    have e7 : (n + (3 * n - 2 * d) + 2 * (n - (i + 1))) / 2 + 1 = 3 * n - d - i := by omega
    have f1 : (n + n - 2 * (n - i)) / 2 = i := by omega
    have f2 : (n + 2 * (n - i) - n) / 2 = n - i := by omega
    have f3 : (n + n + 2 * (n - i)) / 2 + 1 = 2 * n - i + 1 := by omega
    have f4 : (n + (3 * n - 2 * d) - 2 * (n - i)) / 2 = n - d + i := by omega
    have f5 : (n + 2 * (n - i) - (3 * n - 2 * d)) / 2 = d - i := by omega
    have f6 : (3 * n - 2 * d + 2 * (n - i) - n) / 2 = 2 * n - d - i := by omega
    have f7 : (n + (3 * n - 2 * d) + 2 * (n - i)) / 2 + 1 = 3 * n - d - i + 1 := by omega
    have g1 : 2 * (n - (i + 1)) + 1 = 2 * (n - i) - 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, f1, f2, f3, f4, f5, f6, f7, g1]
    -- Step factorials by 1
    have s1 : factR (i + 1) = ((i + 1 : ℕ) : ℝ) * factR i := factR_succ i
    have s2 : factR (n - i) = ((n - i : ℕ) : ℝ) * factR (n - (i + 1)) := by
      have h : n - (i + 1) + 1 = n - i := by clear * - hd hi; omega
      rw [← h, factR_succ, h]
    have s3 : factR (2 * n - i + 1) = ((2 * n - i + 1 : ℕ) : ℝ) * factR (2 * n - i) := factR_succ _
    have s4 : factR (n - d + i + 1) = ((n - d + i + 1 : ℕ) : ℝ) * factR (n - d + i) := factR_succ _
    have s5 : factR (d - i) = ((d - i : ℕ) : ℝ) * factR (d - (i + 1)) := by
      have h : d - (i + 1) + 1 = d - i := by clear * - hd hi; omega
      rw [← h, factR_succ, h]
    have s6 : factR (2 * n - d - i) = ((2 * n - d - i : ℕ) : ℝ) * factR (2 * n - d - i - 1) := by
      have h : 2 * n - d - i - 1 + 1 = 2 * n - d - i := by clear * - hd hi; omega
      rw [← h, factR_succ, h]
    have s7 : factR (3 * n - d - i + 1) = ((3 * n - d - i + 1 : ℕ) : ℝ) * factR (3 * n - d - i) :=
      factR_succ _
    rw [s1, s2, s3, s4, s5, s6, s7]
    have hp1 : ((2 * (n - i) - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 2 * (n - i) - 1 ≠ 0 by clear * - hd hi; omega)
    have hp2 : ((2 * (n - i) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp3 : ((n - i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - i ≠ 0 by clear * - hd hi; omega)
    have hp4 : ((2 * n - i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp5 : ((3 * n - d - i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf1 := factR_ne_zero (2 * n - i)
    have hf2 := factR_ne_zero (3 * n - d - i)
    generalize factR i = Fi, factR (n - (i + 1)) = Fni, factR (2 * n - i) = F2ni,
      factR (n - d + i) = Fndi, factR (d - (i + 1)) = Fdi, factR (2 * n - d - i - 1) = F2ndi,
      factR (3 * n - d - i) = F3ndi at hf1 hf2 ⊢
    generalize ((i + 1 : ℕ) : ℝ) = Xi, ((d - i : ℕ) : ℝ) = Xdi, ((2 * n - i + 1 : ℕ) : ℝ) = X2ni,
      ((3 * n - d - i + 1 : ℕ) : ℝ) = X3ndi, ((n - d + i + 1 : ℕ) : ℝ) = Xndi,
      ((2 * n - d - i : ℕ) : ℝ) = X2ndi, ((n - i : ℕ) : ℝ) = Xni,
      ((2 * (n - i) - 1 : ℕ) : ℝ) = Xm1, ((2 * (n - i) + 1 : ℕ) : ℝ) = Xp1 at hp1 hp2 hp3 hp4 hp5 ⊢
    clear * - hp1 hp2 hp3 hp4 hp5 hf1 hf2
    field_simp [hp1, hp2, hp3, hp4, hp5, hf1, hf2]
  nlinarith [sq_nonneg (T_off n d i *
        (Real.sqrt ((2 * (n - (i + 1)) + 1 : ℕ) : ℝ) *
         triDelta n n (2 * (n - (i + 1))) *
         triDelta n (3 * n - 2 * d) (2 * (n - (i + 1)))) -
      cPlus n d i *
        (Real.sqrt ((2 * (n - i) + 1 : ℕ) : ℝ) *
         triDelta n n (2 * (n - i)) *
         triDelta n (3 * n - 2 * d) (2 * (n - i))))]

/-- Exact prefactor ratio linking `T_off n d (i - 1) * pref(i - 1)` to `cMinus n d i * pref(i)`. -/
lemma pref_ratio_minus (n d i : ℕ) (hd : d ≤ n) (hi0 : 0 < i) (hi : i < d) :
    T_off n d (i - 1) *
      (Real.sqrt ((2 * (n - (i - 1)) + 1 : ℕ) : ℝ) *
       triDelta n n (2 * (n - (i - 1))) *
       triDelta n (3 * n - 2 * d) (2 * (n - (i - 1)))) =
    cMinus n d i *
      (Real.sqrt ((2 * (n - i) + 1 : ℕ) : ℝ) *
       triDelta n n (2 * (n - i)) *
       triDelta n (3 * n - 2 * d) (2 * (n - i))) := by
  have h1 := pref_ratio_plus n d (i - 1) hd (by omega)
  have hsub : i - 1 + 1 = i := by omega
  rw [hsub] at h1
  -- Multiply h1 by `T_off (i-1)` and compare with `cPlus (i-1) * cMinus i = T_off (i-1)^2`!
  have hprod : cPlus n d (i - 1) * cMinus n d i = (T_off n d (i - 1)) ^ 2 := by
    unfold cPlus cMinus T_off
    have hnn : 0 ≤ (((i - 1 + 1 : ℕ) : ℝ) * ((d - (i - 1) : ℕ) : ℝ) * ((2 * n - (i - 1) + 1 : ℕ) : ℝ) *
        ((3 * n - d - (i - 1) + 1 : ℕ) : ℝ) * ((n - d + (i - 1) + 1 : ℕ) : ℝ) *
        ((2 * n - d - (i - 1) : ℕ) : ℝ)) /
        (((2 * (n - (i - 1)) - 1 : ℕ) : ℝ) * ((2 * (n - (i - 1)) + 1 : ℕ) : ℝ)) := by positivity
    simp only [show i ≠ 0 by omega, ↓reduceIte, mul_pow, Real.sq_sqrt hnn]
    have e1 : i - 1 + 1 = i := by omega
    have e8 : 2 * (n - (i - 1)) - 1 = 2 * (n - i) + 1 := by omega
    have e2 : n - (i - 1) = n - i + 1 := by omega
    have e6 : d - (i - 1) = d - i + 1 := by omega
    have e7 : 2 * n - d - (i - 1) = 2 * n - d - i + 1 := by omega
    rw [e8, e1, e2, e6, e7]
    have hp1 : ((n - i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp2 : ((2 * (n - i + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp3 : ((2 * (n - i) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hp1, hp2, hp3]
  have hcp_ne : cPlus n d (i - 1) ≠ 0 := by
    unfold cPlus
    have : (0 : ℝ) < ((n - (i - 1) : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - (i - 1) by omega)
    positivity
  have hT_ne : T_off n d (i - 1) ≠ 0 := ne_of_gt (T_off_pos hd (by omega))
  apply mul_left_cancel₀ hcp_ne
  calc cPlus n d (i - 1) * (T_off n d (i - 1) *
          (Real.sqrt ((2 * (n - (i - 1)) + 1 : ℕ) : ℝ) *
           triDelta n n (2 * (n - (i - 1))) *
           triDelta n (3 * n - 2 * d) (2 * (n - (i - 1)))))
      = T_off n d (i - 1) * (cPlus n d (i - 1) *
          (Real.sqrt ((2 * (n - (i - 1)) + 1 : ℕ) : ℝ) *
           triDelta n n (2 * (n - (i - 1))) *
           triDelta n (3 * n - 2 * d) (2 * (n - (i - 1))))) := by ring
    _ = T_off n d (i - 1) * (T_off n d (i - 1) *
          (Real.sqrt ((2 * (n - i) + 1 : ℕ) : ℝ) *
           triDelta n n (2 * (n - i)) *
           triDelta n (3 * n - 2 * d) (2 * (n - i)))) := by rw [← h1]
    _ = (T_off n d (i - 1)) ^ 2 *
          (Real.sqrt ((2 * (n - i) + 1 : ℕ) : ℝ) *
           triDelta n n (2 * (n - i)) *
           triDelta n (3 * n - 2 * d) (2 * (n - i))) := by ring
    _ = cPlus n d (i - 1) * (cMinus n d i *
          (Real.sqrt ((2 * (n - i) + 1 : ℕ) : ℝ) *
           triDelta n n (2 * (n - i)) *
           triDelta n (3 * n - 2 * d) (2 * (n - i)))) := by rw [← hprod]; ring

/-- **Main Theorem**: `recouplingF n d` satisfies the exact three-term recurrence
`T * F = F * diag((n-l)(n-l+1))` on every row `i < d ≤ n`. -/
theorem recouplingF_tridiag (n d : ℕ) (hd : d ≤ n) (i : Fin (d + 1)) (hi : i.val < d)
    (l : Fin (d + 1)) :
    (if h0 : 0 < i.val then
        T_off n d (i.val - 1) * recouplingF n d ⟨i.val - 1, by omega⟩ l
      else 0) +
    T_diag n d i.val * recouplingF n d i l +
    T_off n d i.val * recouplingF n d ⟨i.val + 1, by omega⟩ l =
    (((n - l.val) * (n - l.val + 1) : ℕ) : ℝ) * recouplingF n d i l := by
  set prefL : ℝ := (-1 : ℝ) ^ (3 * n - d) *
    Real.sqrt ((2 * (n - l.val) + 1 : ℕ) : ℝ) *
    triDelta n (3 * n - 2 * d) (2 * (n - l.val)) *
    triDelta n n (2 * (n - l.val))
  have hfactor : ∀ (k : Fin (d + 1)),
      recouplingF n d k l =
        prefL *
        (Real.sqrt ((2 * (n - k.val) + 1 : ℕ) : ℝ) *
         triDelta n n (2 * (n - k.val)) *
         triDelta n (3 * n - 2 * d) (2 * (n - k.val))) *
        racahSum n n (2 * (n - k.val)) n (3 * n - 2 * d) (2 * (n - l.val)) := by
    intro k
    unfold recouplingF wigner6j
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    dsimp only [prefL]; ring
  set prefI : ℝ :=
    Real.sqrt ((2 * (n - i.val) + 1 : ℕ) : ℝ) *
    triDelta n n (2 * (n - i.val)) *
    triDelta n (3 * n - 2 * d) (2 * (n - i.val))
  have hplus := pref_ratio_plus n d i.val hd hi
  have hrec := racahSum_tridiag n d i.val l.val hd hi (by omega)
  have hterm_plus :
      T_off n d i.val * recouplingF n d ⟨i.val + 1, by omega⟩ l =
      prefL * prefI * (cPlus n d i.val *
        racahSum n n (2 * (n - (i.val + 1))) n (3 * n - 2 * d) (2 * (n - l.val))) := by
    rw [hfactor ⟨i.val + 1, by omega⟩]; dsimp only
    set prefP : ℝ := Real.sqrt ((2 * (n - (i.val + 1)) + 1 : ℕ) : ℝ) *
      triDelta n n (2 * (n - (i.val + 1))) * triDelta n (3 * n - 2 * d) (2 * (n - (i.val + 1)))
    set sumP : ℝ := racahSum n n (2 * (n - (i.val + 1))) n (3 * n - 2 * d) (2 * (n - l.val))
    calc T_off n d i.val * (prefL * prefP * sumP)
        = prefL * (T_off n d i.val * prefP) * sumP := by ring
      _ = prefL * (cPlus n d i.val * prefI) * sumP := by rw [hplus]
      _ = _ := by ring
  have hterm_minus :
      (if h0 : 0 < i.val then
          T_off n d (i.val - 1) * recouplingF n d ⟨i.val - 1, by omega⟩ l
        else 0) =
      prefL * prefI * (if i.val = 0 then 0 else cMinus n d i.val *
        racahSum n n (2 * (n - (i.val - 1))) n (3 * n - 2 * d) (2 * (n - l.val))) := by
    by_cases h0 : 0 < i.val
    · have hne : i.val ≠ 0 := by omega
      simp only [h0, hne, ↓reduceDIte, ↓reduceIte]
      have hminus := pref_ratio_minus n d i.val hd h0 hi
      rw [hfactor ⟨i.val - 1, by omega⟩]; dsimp only
      set prefM : ℝ := Real.sqrt ((2 * (n - (i.val - 1)) + 1 : ℕ) : ℝ) *
        triDelta n n (2 * (n - (i.val - 1))) * triDelta n (3 * n - 2 * d) (2 * (n - (i.val - 1)))
      set sumM : ℝ := racahSum n n (2 * (n - (i.val - 1))) n (3 * n - 2 * d) (2 * (n - l.val))
      calc T_off n d (i.val - 1) * (prefL * prefM * sumM)
          = prefL * (T_off n d (i.val - 1) * prefM) * sumM := by ring
        _ = prefL * (cMinus n d i.val * prefI) * sumM := by rw [hminus]
        _ = _ := by ring
    · have heq0 : i.val = 0 := by omega
      simp [h0, heq0]
  rw [hterm_minus, hterm_plus, hfactor i]
  have hgoal :
      prefL * prefI * (
        (if i.val = 0 then 0 else cMinus n d i.val *
          racahSum n n (2 * (n - (i.val - 1))) n (3 * n - 2 * d) (2 * (n - l.val))) +
        (T_diag n d i.val - (((n - l.val) * (n - l.val + 1) : ℕ) : ℝ)) *
          racahSum n n (2 * (n - i.val)) n (3 * n - 2 * d) (2 * (n - l.val)) +
        cPlus n d i.val *
          racahSum n n (2 * (n - (i.val + 1))) n (3 * n - 2 * d) (2 * (n - l.val))) = 0 := by
    rw [hrec, mul_zero]
  dsimp only [prefI] at hgoal ⊢
  linarith

/-! ### 6. Tridiagonal-Symmetry Uniqueness Theorem (`tridiag_symm_eq`) -/

/-- If two real symmetric `(d + 1) × (d + 1)` matrices `A, B` satisfy the same tridiagonal
eigenvalue recurrence with strictly positive off-diagonals `b i > 0` (`i < d`), and `B` has
nonzero first row (`B 0 l ≠ 0`) and nonzero `(d, d)` entry matching `A` (`A d d = B d d ≠ 0`),
then `A = B`. -/
theorem tridiag_symm_eq {d : ℕ}
    (a b : ℕ → ℝ) (lam : Fin (d + 1) → ℝ)
    (hb : ∀ i : ℕ, i < d → 0 < b i)
    (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hA_symm : Aᵀ = A) (hB_symm : Bᵀ = B)
    (hA_rec : ∀ (i : Fin (d + 1)) (hi : i.val < d) (l : Fin (d + 1)),
      (if h0 : 0 < i.val then b (i.val - 1) * A ⟨i.val - 1, by omega⟩ l else 0) +
      a i.val * A i l + b i.val * A ⟨i.val + 1, by omega⟩ l = lam l * A i l)
    (hB_rec : ∀ (i : Fin (d + 1)) (hi : i.val < d) (l : Fin (d + 1)),
      (if h0 : 0 < i.val then b (i.val - 1) * B ⟨i.val - 1, by omega⟩ l else 0) +
      a i.val * B i l + b i.val * B ⟨i.val + 1, by omega⟩ l = lam l * B i l)
    (hB0 : ∀ l : Fin (d + 1), B ⟨0, by omega⟩ l ≠ 0)
    (hBdd : B ⟨d, by omega⟩ ⟨d, by omega⟩ ≠ 0)
    (hAdd : A ⟨d, by omega⟩ ⟨d, by omega⟩ = B ⟨d, by omega⟩ ⟨d, by omega⟩) :
    A = B := by
  -- Step 1: By strong induction on `k ≤ d`, each column `l` of `A` is `c l := A 0 l / B 0 l` times column `l` of `B`.
  let c : Fin (d + 1) → ℝ := fun l => A ⟨0, by omega⟩ l / B ⟨0, by omega⟩ l
  have hcol : ∀ (l : Fin (d + 1)) (k : ℕ) (hk : k ≤ d),
      A ⟨k, by omega⟩ l = c l * B ⟨k, by omega⟩ l := by
    intro l k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0; dsimp only [c]; exact (div_mul_cancel₀ _ (hB0 l)).symm
      · have hprev_lt : k - 1 < d := by omega
        have hA := hA_rec ⟨k - 1, by omega⟩ hprev_lt l
        have hB := hB_rec ⟨k - 1, by omega⟩ hprev_lt l
        have hk_eq : (⟨k - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨k, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hk_eq] at hA hB
        have hcur := ih (k - 1) (by omega) (by omega)
        have hprev_term :
            (if h0 : 0 < k - 1 then b (k - 1 - 1) * A ⟨k - 1 - 1, by omega⟩ l else 0) =
            c l * (if h0 : 0 < k - 1 then b (k - 1 - 1) * B ⟨k - 1 - 1, by omega⟩ l else 0) := by
          by_cases h0 : 0 < k - 1
          · simp only [h0, ↓reduceDIte]
            rw [ih (k - 1 - 1) (by omega) (by omega)]; ring
          · simp [h0]
        have hbi : b (k - 1) ≠ 0 := ne_of_gt (hb (k - 1) hprev_lt)
        apply mul_left_cancel₀ hbi
        have h1 : b (k - 1) * A ⟨k, by omega⟩ l =
            lam l * A ⟨k - 1, by omega⟩ l - a (k - 1) * A ⟨k - 1, by omega⟩ l -
            (if h0 : 0 < k - 1 then b (k - 1 - 1) * A ⟨k - 1 - 1, by omega⟩ l else 0) := by
          linarith
        have h2 : b (k - 1) * B ⟨k, by omega⟩ l =
            lam l * B ⟨k - 1, by omega⟩ l - a (k - 1) * B ⟨k - 1, by omega⟩ l -
            (if h0 : 0 < k - 1 then b (k - 1 - 1) * B ⟨k - 1 - 1, by omega⟩ l else 0) := by
          linarith
        rw [h1, hcur, hprev_term]
        linear_combination -c l * h2
  -- Step 2: By symmetry of A and B, `c l = c 0` for all `l`.
  have hc_const : ∀ l : Fin (d + 1), c l = c ⟨0, by omega⟩ := by
    intro l
    have hA_0l : A ⟨0, by omega⟩ l = A l ⟨0, by omega⟩ := by
      have := congrFun (congrFun hA_symm l) ⟨0, by omega⟩
      simpa [transpose_apply] using this
    have hB_0l : B ⟨0, by omega⟩ l = B l ⟨0, by omega⟩ := by
      have := congrFun (congrFun hB_symm l) ⟨0, by omega⟩
      simpa [transpose_apply] using this
    have h1 : A l ⟨0, by omega⟩ = c ⟨0, by omega⟩ * B l ⟨0, by omega⟩ := by
      simpa using hcol ⟨0, by omega⟩ l.val (by omega)
    rw [← hA_0l, ← hB_0l] at h1
    apply mul_right_cancel₀ (hB0 l)
    calc c l * B ⟨0, by omega⟩ l = A ⟨0, by omega⟩ l := div_mul_cancel₀ _ (hB0 l)
      _ = c ⟨0, by omega⟩ * B ⟨0, by omega⟩ l := h1
  -- Step 3: At `(d, d)`, `A d d = c 0 * B d d` and `A d d = B d d ≠ 0` forces `c 0 = 1`.
  have hc0 : c ⟨0, by omega⟩ = 1 := by
    have hd_eq := hcol ⟨d, by omega⟩ d le_rfl
    rw [hc_const ⟨d, by omega⟩, hAdd] at hd_eq
    have hmul : c ⟨0, by omega⟩ * B ⟨d, by omega⟩ ⟨d, by omega⟩ =
        1 * B ⟨d, by omega⟩ ⟨d, by omega⟩ := by rw [one_mul]; exact hd_eq.symm
    exact mul_right_cancel₀ hBdd hmul
  -- Step 4: Conclude `A = B`.
  ext i l
  have hi := hcol l i.val (by omega)
  rw [hc_const l, hc0, one_mul] at hi
  exact hi

end AllSpin
