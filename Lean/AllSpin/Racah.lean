import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# AllSpin.Racah

Exact Wigner 6j symbol via the Racah formula (Appendix A, lines 468-476),
the recoupling matrix `F^{(k)}_{il}` (eq. (2), lines 77-78),
all overlap identities of Section 2.1 (`t`, `q`, `r`, `ratio`, `|t| ≤ 1/(k+1)`,
`q/t < -1`, two-row independence, lines 92-107), and all Appendix A
diagonal Racah evaluations (lines 478-494).
-/

noncomputable section

namespace AllSpin

/-- Factorial cast to `ℝ`. -/
def factR (m : ℕ) : ℝ := (Nat.factorial m : ℝ)

@[simp] theorem factR_zero : factR 0 = 1 := by simp [factR]

theorem factR_pos (m : ℕ) : 0 < factR m :=
  Nat.cast_pos.mpr (Nat.factorial_pos m)

theorem factR_ne_zero (m : ℕ) : factR m ≠ 0 := ne_of_gt (factR_pos m)

theorem factR_succ (m : ℕ) : factR (m + 1) = ((m + 1 : ℕ) : ℝ) * factR m := by
  simp [factR, Nat.factorial_succ]

/-- Triangle admissibility for doubled spins `a2, b2, c2` (sum even, triangle inequalities). -/
def TriAdmissible (a2 b2 c2 : ℕ) : Prop :=
  (a2 + b2 + c2) % 2 = 0 ∧ c2 ≤ a2 + b2 ∧ b2 ≤ a2 + c2 ∧ a2 ≤ b2 + c2

instance (a2 b2 c2 : ℕ) : Decidable (TriAdmissible a2 b2 c2) := by
  unfold TriAdmissible; infer_instance

/-- Squared triangle coefficient `Δ(a,b,c)^2` (line 475) in doubled-spin coordinates. -/
def triDeltaSq (a2 b2 c2 : ℕ) : ℝ :=
  if TriAdmissible a2 b2 c2 then
    (factR ((a2 + b2 - c2) / 2) * factR ((a2 + c2 - b2) / 2) * factR ((b2 + c2 - a2) / 2)) /
      factR ((a2 + b2 + c2) / 2 + 1)
  else 0

theorem triDeltaSq_eq_of_adm {a2 b2 c2 : ℕ} (h : TriAdmissible a2 b2 c2) :
    triDeltaSq a2 b2 c2 =
      (factR ((a2 + b2 - c2) / 2) * factR ((a2 + c2 - b2) / 2) * factR ((b2 + c2 - a2) / 2)) /
        factR ((a2 + b2 + c2) / 2 + 1) := by
  simp [triDeltaSq, h]

theorem triDeltaSq_nonneg (a2 b2 c2 : ℕ) : 0 ≤ triDeltaSq a2 b2 c2 := by
  unfold triDeltaSq
  split_ifs
  · have h1 := factR_pos ((a2 + b2 - c2) / 2)
    have h2 := factR_pos ((a2 + c2 - b2) / 2)
    have h3 := factR_pos ((b2 + c2 - a2) / 2)
    have h4 := factR_pos ((a2 + b2 + c2) / 2 + 1)
    positivity
  · exact le_rfl

theorem triDeltaSq_pos {a2 b2 c2 : ℕ} (h : TriAdmissible a2 b2 c2) : 0 < triDeltaSq a2 b2 c2 := by
  rw [triDeltaSq_eq_of_adm h]
  have h1 := factR_pos ((a2 + b2 - c2) / 2)
  have h2 := factR_pos ((a2 + c2 - b2) / 2)
  have h3 := factR_pos ((b2 + c2 - a2) / 2)
  have h4 := factR_pos ((a2 + b2 + c2) / 2 + 1)
  positivity

/-- Triangle coefficient `Δ(a,b,c) = √(Δ(a,b,c)^2)` (line 475). -/
def triDelta (a2 b2 c2 : ℕ) : ℝ := Real.sqrt (triDeltaSq a2 b2 c2)

theorem triDelta_pos {a2 b2 c2 : ℕ} (h : TriAdmissible a2 b2 c2) : 0 < triDelta a2 b2 c2 :=
  Real.sqrt_pos.mpr (triDeltaSq_pos h)

theorem triDelta_ne_zero {a2 b2 c2 : ℕ} (h : TriAdmissible a2 b2 c2) : triDelta a2 b2 c2 ≠ 0 :=
  ne_of_gt (triDelta_pos h)

theorem triDelta_sq (a2 b2 c2 : ℕ) : (triDelta a2 b2 c2) ^ 2 = triDeltaSq a2 b2 c2 :=
  Real.sq_sqrt (triDeltaSq_nonneg a2 b2 c2)

/-- Single summand of the Racah 6j sum for doubled spins. -/
def racahTerm (L1 L2 L3 L4 U1 U2 U3 z : ℕ) : ℝ :=
  ((-1 : ℝ) ^ z * factR (z + 1)) /
    (factR (z - L1) * factR (z - L2) * factR (z - L3) * factR (z - L4) *
     factR (U1 - z) * factR (U2 - z) * factR (U3 - z))

/-- Racah sum factor for Wigner 6j symbol in doubled-spin coordinates (lines 472-474). -/
def racahSum (a2 b2 c2 d2 e2 f2 : ℕ) : ℝ :=
  let L1 := (a2 + b2 + c2) / 2
  let L2 := (a2 + e2 + f2) / 2
  let L3 := (d2 + b2 + f2) / 2
  let L4 := (d2 + e2 + c2) / 2
  let U1 := (a2 + b2 + d2 + e2) / 2
  let U2 := (a2 + c2 + d2 + f2) / 2
  let U3 := (b2 + c2 + e2 + f2) / 2
  let zMin := max (max L1 L2) (max L3 L4)
  let zMax := min U1 (min U2 U3)
  ∑ z ∈ Finset.Icc zMin zMax, racahTerm L1 L2 L3 L4 U1 U2 U3 z

/-- Wigner 6j symbol `{a b c; d e f}` via the Racah formula (lines 469-476),
parameterized by doubled spins `a2 = 2a`, ..., `f2 = 2f`. -/
def wigner6j (a2 b2 c2 d2 e2 f2 : ℕ) : ℝ :=
  triDelta a2 b2 c2 * triDelta a2 e2 f2 * triDelta d2 b2 f2 * triDelta d2 e2 c2 *
    racahSum a2 b2 c2 d2 e2 f2

/-- Diagonal Wigner 6j simplifies the product of four `triDelta` factors to `triDeltaSq`. -/
theorem wigner6j_diag_eq (a2 b2 c2 e2 : ℕ) :
    wigner6j a2 b2 c2 a2 e2 c2 =
      triDeltaSq a2 b2 c2 * triDeltaSq a2 e2 c2 * racahSum a2 b2 c2 a2 e2 c2 := by
  unfold wigner6j
  have h1 := triDelta_sq a2 b2 c2
  have h2 := triDelta_sq a2 e2 c2
  calc
    triDelta a2 b2 c2 * triDelta a2 e2 c2 * triDelta a2 b2 c2 * triDelta a2 e2 c2 *
        racahSum a2 b2 c2 a2 e2 c2
        = (triDelta a2 b2 c2) ^ 2 * (triDelta a2 e2 c2) ^ 2 * racahSum a2 b2 c2 a2 e2 c2 := by ring
    _ = triDeltaSq a2 b2 c2 * triDeltaSq a2 e2 c2 * racahSum a2 b2 c2 a2 e2 c2 := by rw [h1, h2]

/-- Recoupling matrix entry `F^{(k)}_{il}` for total spin `J = 3S - k` (eq. (2), lines 77-78),
with `0 ≤ k ≤ n` and deficit indices `i, l ∈ Fin (k + 1)` corresponding to pair spins `n - i`, `n - l`. -/
def recouplingF (n k : ℕ) (i l : Fin (k + 1)) : ℝ :=
  (-1 : ℝ) ^ (3 * n - k) *
    Real.sqrt (((2 * (n - i.val) + 1 : ℕ) : ℝ) * ((2 * (n - l.val) + 1 : ℕ) : ℝ)) *
    wigner6j n n (2 * (n - i.val)) n (3 * n - 2 * k) (2 * (n - l.val))

/-- Diagonal recoupling entry simplifies the square root and `triDelta` factors. -/
theorem recouplingF_diag_eq (n k : ℕ) (i : Fin (k + 1)) :
    recouplingF n k i i =
      (-1 : ℝ) ^ (3 * n - k) * ((2 * (n - i.val) + 1 : ℕ) : ℝ) *
        (triDeltaSq n n (2 * (n - i.val)) * triDeltaSq n (3 * n - 2 * k) (2 * (n - i.val))) *
        racahSum n n (2 * (n - i.val)) n (3 * n - 2 * k) (2 * (n - i.val)) := by
  unfold recouplingF
  rw [Real.sqrt_mul_self (by positivity), wigner6j_diag_eq]
  ring

/-- Parity helper for powers of `-1`. -/
theorem neg_one_pow_mul_eq {a b c : ℕ} (h : (a + b) % 2 = c % 2) :
    (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = (-1 : ℝ) ^ c := by
  rw [← pow_add]
  rcases Nat.even_or_odd (a + b) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hc : Even c := by rw [Nat.even_iff]; omega
    rcases hc with ⟨r, hr⟩
    rw [hm, hr]
    simp only [pow_add, ← mul_pow]
    norm_num
  · have hc : Odd c := by rw [Nat.odd_iff]; omega
    rcases hc with ⟨r, hr⟩
    rw [hm, hr]
    simp only [pow_add, pow_one]
    have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
    rw [h1, h2]

/-- Symmetry `F^{(k)}_{il} = F^{(k)}_{li}` (line 75). -/
theorem recouplingF_symm (n k : ℕ) (i l : Fin (k + 1)) :
    recouplingF n k i l = recouplingF n k l i := by
  unfold recouplingF wigner6j racahSum
  dsimp only
  have hsqrt :
      Real.sqrt (((2 * (n - i.val) + 1 : ℕ) : ℝ) * ((2 * (n - l.val) + 1 : ℕ) : ℝ)) =
      Real.sqrt (((2 * (n - l.val) + 1 : ℕ) : ℝ) * ((2 * (n - i.val) + 1 : ℕ) : ℝ)) := by
    rw [mul_comm]
  rw [hsqrt]
  congr 1
  have htri :
      triDelta n n (2 * (n - i.val)) * triDelta n (3 * n - 2 * k) (2 * (n - l.val)) *
      triDelta n n (2 * (n - l.val)) * triDelta n (3 * n - 2 * k) (2 * (n - i.val)) =
      triDelta n n (2 * (n - l.val)) * triDelta n (3 * n - 2 * k) (2 * (n - i.val)) *
      triDelta n n (2 * (n - i.val)) * triDelta n (3 * n - 2 * k) (2 * (n - l.val)) := by ring
  rw [htri]
  congr 1
  have hIcc :
      max (max ((n + n + 2 * (n - i.val)) / 2) ((n + (3 * n - 2 * k) + 2 * (n - l.val)) / 2))
          (max ((n + n + 2 * (n - l.val)) / 2) ((n + (3 * n - 2 * k) + 2 * (n - i.val)) / 2)) =
      max (max ((n + n + 2 * (n - l.val)) / 2) ((n + (3 * n - 2 * k) + 2 * (n - i.val)) / 2))
          (max ((n + n + 2 * (n - i.val)) / 2) ((n + (3 * n - 2 * k) + 2 * (n - l.val)) / 2)) :=
    max_comm _ _
  have hU2 : (n + 2 * (n - i.val) + n + 2 * (n - l.val)) / 2 =
      (n + 2 * (n - l.val) + n + 2 * (n - i.val)) / 2 := by congr 1; omega
  have hU3 : (n + 2 * (n - i.val) + (3 * n - 2 * k) + 2 * (n - l.val)) / 2 =
      (n + 2 * (n - l.val) + (3 * n - 2 * k) + 2 * (n - i.val)) / 2 := by congr 1; omega
  rw [hIcc, hU2, hU3]
  apply Finset.sum_congr rfl
  intro z _
  unfold racahTerm
  congr 1
  ring

/-- Closed-form `t(n, k) = (-1)^k * (2m+1)! * n! / (m! * (n+m+1)!)` with `m = n - k` (eq. (4), line 94). -/
def tVal (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (factR (2 * (n - k) + 1) * factR n) / (factR (n - k) * factR (n + (n - k) + 1))

theorem tVal_ne_zero (n k : ℕ) : tVal n k ≠ 0 := by
  unfold tVal
  have h1 := factR_ne_zero (2 * (n - k) + 1)
  have h2 := factR_ne_zero n
  have h3 := factR_ne_zero (n - k)
  have h4 := factR_ne_zero (n + (n - k) + 1)
  have h5 : ((-1 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  exact div_ne_zero (mul_ne_zero h5 (mul_ne_zero h1 h2)) (mul_ne_zero h3 h4)

/-- Closed-form `q(n, k) = t * (m - k*(n + 2m + 1)) / (2n)` with `m = n - k` (eq. (5), line 98). -/
def qVal (n k : ℕ) : ℝ :=
  tVal n k * ((((n - k : ℕ) : ℝ) - (k : ℝ) * ((n + 2 * (n - k) + 1 : ℕ) : ℝ)) / (2 * (n : ℝ)))

/-- Closed-form `r(n, k) = -t * (n + m + 1) / (2*(2m+1))` with `m = n - k` (eq. (5), line 99). -/
def rVal (n k : ℕ) : ℝ :=
  -tVal n k * (((n + (n - k) + 1 : ℕ) : ℝ) / (2 * ((2 * (n - k) + 1 : ℕ) : ℝ)))

/-- Admissibility of the four triads in `recouplingF n k i l`. -/
theorem triAdmissible_pair (n i : ℕ) (hi : i ≤ n) : TriAdmissible n n (2 * (n - i)) := by
  unfold TriAdmissible; omega

theorem triAdmissible_triple (n k i : ℕ) (hk : k ≤ n) (hi : i ≤ k) :
    TriAdmissible n (3 * n - 2 * k) (2 * (n - i)) := by
  unfold TriAdmissible; omega

/-- Helper to evaluate `racahSum` when the bounds `L1..L4, U1..U3` are simplified. -/
theorem racahSum_eq_sum {a2 b2 c2 d2 e2 f2 L1 L2 L3 L4 U1 U2 U3 zMin zMax : ℕ}
    (hL1 : (a2 + b2 + c2) / 2 = L1) (hL2 : (a2 + e2 + f2) / 2 = L2)
    (hL3 : (d2 + b2 + f2) / 2 = L3) (hL4 : (d2 + e2 + c2) / 2 = L4)
    (hU1 : (a2 + b2 + d2 + e2) / 2 = U1) (hU2 : (a2 + c2 + d2 + f2) / 2 = U2)
    (hU3 : (b2 + c2 + e2 + f2) / 2 = U3)
    (hzMin : max (max L1 L2) (max L3 L4) = zMin)
    (hzMax : min U1 (min U2 U3) = zMax) :
    racahSum a2 b2 c2 d2 e2 f2 =
      ∑ z ∈ Finset.Icc zMin zMax, racahTerm L1 L2 L3 L4 U1 U2 U3 z := by
  unfold racahSum
  dsimp only
  rw [hL1, hL2, hL3, hL4, hU1, hU2, hU3, hzMin, hzMax]

/-- Single-term Racah sum for the last column `(i, k)` of `F^{(k)}` (line 107). -/
theorem racahSum_last_col (n k i : ℕ) (hk : k ≤ n) (hi : i ≤ k) :
    racahSum n n (2 * (n - i)) n (3 * n - 2 * k) (2 * (n - k)) =
      ((-1 : ℝ) ^ (3 * n - k - i) * factR (3 * n - k - i + 1)) /
        (factR (n - k) * factR (k - i) * factR (n - i) * factR i * factR (n - k)) := by
  rw [racahSum_eq_sum
    (L1 := 2 * n - i) (L2 := 3 * n - 2 * k) (L3 := 2 * n - k) (L4 := 3 * n - k - i)
    (U1 := 3 * n - k) (U2 := 3 * n - k - i) (U3 := 4 * n - 2 * k - i)
    (zMin := 3 * n - k - i) (zMax := 3 * n - k - i)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)]
  rw [Finset.Icc_self, Finset.sum_singleton]
  unfold racahTerm
  rw [show (3 * n - k - i) - (2 * n - i) = n - k by omega,
      show (3 * n - k - i) - (3 * n - 2 * k) = k - i by omega,
      show (3 * n - k - i) - (2 * n - k) = n - i by omega,
      show (3 * n - k - i) - (3 * n - k - i) = 0 by omega,
      show (3 * n - k) - (3 * n - k - i) = i by omega,
      show (4 * n - 2 * k - i) - (3 * n - k - i) = n - k by omega,
      factR_zero]
  ring

/-- Last-column entry of `F^{(k)}` (lines 92, 107). -/
theorem recouplingF_last_col_formula (n k : ℕ) (hk : k ≤ n) (i : Fin (k + 1)) :
    recouplingF n k i ⟨k, Nat.lt_succ_self k⟩ =
      (-1 : ℝ) ^ i.val *
      Real.sqrt (((2 * (n - i.val) + 1 : ℕ) : ℝ) * ((2 * (n - k) + 1 : ℕ) : ℝ)) *
      triDelta n n (2 * (n - i.val)) *
      triDelta n (3 * n - 2 * k) (2 * (n - k)) *
      triDelta n n (2 * (n - k)) *
      triDelta n (3 * n - 2 * k) (2 * (n - i.val)) *
      (factR (3 * n - k - i.val + 1) /
        (factR (n - k) * factR (k - i.val) * factR (n - i.val) *
         factR i.val * factR (n - k))) := by
  unfold recouplingF wigner6j
  dsimp only
  have hi : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  rw [racahSum_last_col n k i.val hk hi]
  have hsign : (-1 : ℝ) ^ (3 * n - k) * (-1 : ℝ) ^ (3 * n - k - i.val) = (-1 : ℝ) ^ i.val :=
    neg_one_pow_mul_eq (by omega)
  calc
    (-1 : ℝ) ^ (3 * n - k) *
      Real.sqrt (((2 * (n - i.val) + 1 : ℕ) : ℝ) * ((2 * (n - k) + 1 : ℕ) : ℝ)) *
      (triDelta n n (2 * (n - i.val)) * triDelta n (3 * n - 2 * k) (2 * (n - k)) *
        triDelta n n (2 * (n - k)) * triDelta n (3 * n - 2 * k) (2 * (n - i.val)) *
        ((-1 : ℝ) ^ (3 * n - k - i.val) * factR (3 * n - k - i.val + 1) /
          (factR (n - k) * factR (k - i.val) * factR (n - i.val) *
            factR i.val * factR (n - k))))
        = ((-1 : ℝ) ^ (3 * n - k) * (-1 : ℝ) ^ (3 * n - k - i.val)) *
          Real.sqrt (((2 * (n - i.val) + 1 : ℕ) : ℝ) * ((2 * (n - k) + 1 : ℕ) : ℝ)) *
          triDelta n n (2 * (n - i.val)) *
          triDelta n (3 * n - 2 * k) (2 * (n - k)) *
          triDelta n n (2 * (n - k)) *
          triDelta n (3 * n - 2 * k) (2 * (n - i.val)) *
          (factR (3 * n - k - i.val + 1) /
            (factR (n - k) * factR (k - i.val) * factR (n - i.val) *
             factR i.val * factR (n - k))) := by ring
    _ = _ := by rw [hsign]

/-- Last column of `F^{(k)}` has no zero entries (line 92). -/
theorem recouplingF_last_col_ne_zero (n k : ℕ) (hk : k ≤ n) (i : Fin (k + 1)) :
    recouplingF n k i ⟨k, Nat.lt_succ_self k⟩ ≠ 0 := by
  rw [recouplingF_last_col_formula n k hk i]
  have hi : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  have h1 : ((-1 : ℝ) ^ i.val) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : Real.sqrt (((2 * (n - i.val) + 1 : ℕ) : ℝ) * ((2 * (n - k) + 1 : ℕ) : ℝ)) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    positivity
  have h3 := triDelta_ne_zero (triAdmissible_pair n i.val (by omega))
  have h4 := triDelta_ne_zero (triAdmissible_triple n k k hk le_rfl)
  have h5 := triDelta_ne_zero (triAdmissible_pair n k hk)
  have h6 := triDelta_ne_zero (triAdmissible_triple n k i.val hk hi)
  have h7 : factR (3 * n - k - i.val + 1) /
      (factR (n - k) * factR (k - i.val) * factR (n - i.val) *
       factR i.val * factR (n - k)) ≠ 0 := by
    have := factR_pos (3 * n - k - i.val + 1)
    have := factR_pos (n - k)
    have := factR_pos (k - i.val)
    have := factR_pos (n - i.val)
    have := factR_pos i.val
    positivity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5) h6) h7

/-- Equation (4) (line 94): `F^{(k)}_{kk} = t(n, k) = (-1)^k * (2m+1)! * n! / (m! * (n+m+1)!)`. -/
theorem recouplingF_kk (n k : ℕ) (hk : k ≤ n) :
    recouplingF n k ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩ = tVal n k := by
  rw [recouplingF_diag_eq, racahSum_last_col n k k hk le_rfl]
  dsimp only
  unfold tVal
  set m := n - k with hm_def
  rw [triDeltaSq_eq_of_adm (triAdmissible_pair n k hk),
      triDeltaSq_eq_of_adm (triAdmissible_triple n k k hk le_rfl)]
  rw [show (n + n - 2 * m) / 2 = k by omega,
      show (n + 2 * m - n) / 2 = m by omega,
      show (n + n + 2 * m) / 2 + 1 = n + m + 1 by omega,
      show (n + (3 * n - 2 * k) - 2 * m) / 2 = n by omega,
      show (n + 2 * m - (3 * n - 2 * k)) / 2 = 0 by omega,
      show (3 * n - 2 * k + 2 * m - n) / 2 = 2 * m by omega,
      show (n + (3 * n - 2 * k) + 2 * m) / 2 + 1 = 3 * n - k - k + 1 by omega,
      Nat.sub_self, factR_zero]
  have hsign : (-1 : ℝ) ^ (3 * n - k) * (-1 : ℝ) ^ (3 * n - k - k) = (-1 : ℝ) ^ k :=
    neg_one_pow_mul_eq (by omega)
  rw [factR_succ (2 * m)]
  have hne1 := factR_ne_zero (n + m + 1)
  have hne2 := factR_ne_zero (3 * n - k - k + 1)
  have hne3 := factR_ne_zero m
  have hne4 := factR_ne_zero k
  calc
    (-1 : ℝ) ^ (3 * n - k) * ((2 * m + 1 : ℕ) : ℝ) *
      (factR k * factR m * factR m / factR (n + m + 1) *
        (factR n * 1 * factR (2 * m) / factR (3 * n - k - k + 1))) *
      ((-1 : ℝ) ^ (3 * n - k - k) * factR (3 * n - k - k + 1) /
        (factR m * 1 * factR m * factR k * factR m))
        = ((-1 : ℝ) ^ (3 * n - k) * (-1 : ℝ) ^ (3 * n - k - k)) *
          (((2 * m + 1 : ℕ) : ℝ) * factR (2 * m) * factR n) / (factR m * factR (n + m + 1)) := by
            field_simp
    _ = _ := by rw [hsign]

/-- Product bound `|t(n, k)| ≤ 1 / (k + 1)` for `1 ≤ k ≤ n` (line 96). -/
theorem abs_tVal_le (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    |tVal n k| ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
  unfold tVal
  set m := n - k with hm_def
  have hn_eq : n = m + k := by omega
  rw [hn_eq]
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_of_pos (factR_pos _), abs_of_pos (factR_pos _), abs_of_pos (mul_pos (factR_pos _) (factR_pos _))]
  rw [div_le_div_iff₀ (mul_pos (factR_pos m) (factR_pos (m + k + m + 1))) (by positivity)]
  rw [one_mul]
  have hkey : ∀ j : ℕ, 1 ≤ j →
      factR (2 * m + 1) * factR (m + j) * ((j + 1 : ℕ) : ℝ) ≤
        factR m * factR (m + j + m + 1) := by
    intro j hj
    induction j with
    | zero => omega
    | succ r ih =>
      by_cases hr : r = 0
      · subst hr
        simp only [Nat.zero_add]
        have h1 : m + 1 + m + 1 = (2 * m + 1) + 1 := by omega
        rw [h1, factR_succ (2 * m + 1), factR_succ m]
        have hpos1 := factR_pos (2 * m + 1)
        have hpos2 := factR_pos m
        have h2 : (0 : ℝ) ≤ factR (2 * m + 1) * factR m := mul_nonneg (le_of_lt hpos1) (le_of_lt hpos2)
        push_cast
        nlinarith
      · have hr1 : 1 ≤ r := by omega
        have ihr := ih hr1
        have h1 : m + (r + 1) = (m + r) + 1 := by omega
        have h2 : m + r + 1 + m + 1 = (m + r + m + 1) + 1 := by omega
        rw [h1, h2, factR_succ (m + r), factR_succ (m + r + m + 1)]
        have hstep : (((m + r + 1 : ℕ) : ℝ) * ((r + 1 + 1 : ℕ) : ℝ)) ≤
            ((r + 1 : ℕ) : ℝ) * ((m + r + m + 1 + 1 : ℕ) : ℝ) := by
          push_cast
          nlinarith
        have hpos1 : 0 < factR (2 * m + 1) * factR (m + r) := mul_pos (factR_pos _) (factR_pos _)
        have hmul1 : factR (2 * m + 1) * (((m + r + 1 : ℕ) : ℝ) * factR (m + r)) * ((r + 1 + 1 : ℕ) : ℝ) =
            (factR (2 * m + 1) * factR (m + r)) * (((m + r + 1 : ℕ) : ℝ) * ((r + 1 + 1 : ℕ) : ℝ)) := by ring
        rw [hmul1]
        calc
          (factR (2 * m + 1) * factR (m + r)) * (((m + r + 1 : ℕ) : ℝ) * ((r + 1 + 1 : ℕ) : ℝ))
              ≤ (factR (2 * m + 1) * factR (m + r)) * (((r + 1 : ℕ) : ℝ) * ((m + r + m + 1 + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hstep (le_of_lt hpos1)
          _ = (factR (2 * m + 1) * factR (m + r) * ((r + 1 : ℕ) : ℝ)) * ((m + r + m + 1 + 1 : ℕ) : ℝ) := by ring
          _ ≤ (factR m * factR (m + r + m + 1)) * ((m + r + m + 1 + 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right ihr (by positivity)
          _ = factR m * (((m + r + m + 1 + 1 : ℕ) : ℝ) * factR (m + r + m + 1)) := by ring
  exact hkey k hk1

/-- For `1 ≤ k ≤ n`, `|t(n, k)| < 1`, hence `|F^{(k)}_{kk}| < 1` (line 114). -/
theorem abs_tVal_lt_one (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) : |tVal n k| < 1 := by
  have h := abs_tVal_le n k hk1 hkn
  have h2 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast (show 1 < k + 1 by omega)
  exact lt_of_le_of_lt h h2

/-- Second part of eq. (5) (line 99): `F^{(k+1)}_{k+1,k+1} = r(n, k) = -t * (n+m+1) / (2*(2m+1))`. -/
theorem recouplingF_next_k1k1 (n k : ℕ) (hk : k < n) :
    recouplingF n (k + 1) ⟨k + 1, Nat.lt_succ_self _⟩ ⟨k + 1, Nat.lt_succ_self _⟩ = rVal n k := by
  rw [recouplingF_kk n (k + 1) (by omega)]
  unfold rVal tVal
  set m := n - k with hm_def
  have hsub : n - (k + 1) = m - 1 := by omega
  rw [hsub]
  have e2 : m = (m - 1) + 1 := by omega
  have e3 : n + m + 1 = (n + (m - 1) + 1) + 1 := by omega
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hf1 : factR (2 * m + 1) = ((2 * m + 1 : ℕ) : ℝ) * (2 * (m : ℝ)) * factR (2 * (m - 1) + 1) := by
    have h1 : 2 * m + 1 = (2 * m) + 1 := by omega
    have h2 : 2 * m = (2 * (m - 1) + 1) + 1 := by omega
    rw [h1, factR_succ (2 * m), h2, factR_succ (2 * (m - 1) + 1)]
    push_cast; rw [hm_cast]; ring
  have hf2 : factR m = (m : ℝ) * factR (m - 1) := by
    conv_lhs => rw [e2, factR_succ (m - 1)]
    congr 1; exact_mod_cast e2.symm
  have hf3 : factR (n + m + 1) = ((n + m + 1 : ℕ) : ℝ) * factR (n + (m - 1) + 1) := by
    conv_lhs => rw [e3, factR_succ (n + (m - 1) + 1)]
    congr 1; exact_mod_cast e3.symm
  rw [hf1, hf2, hf3, pow_succ]
  have hne1 := factR_ne_zero (m - 1)
  have hne2 := factR_ne_zero (n + (m - 1) + 1)
  have hne3 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne4 : ((n + m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne5 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Key ratio `q(n, k) / t(n, k) < -1` for `2 ≤ k < n` (lines 140-143, 312). -/
theorem q_div_t_lt_neg_one (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k < n) :
    qVal n k / tVal n k < -1 := by
  unfold qVal
  rw [mul_div_cancel_left₀ _ (tVal_ne_zero n k)]
  set m := n - k with hm_def
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : 0 < n := by omega
    positivity
  rw [div_lt_iff₀ hn_pos]
  have hn_eq : (n : ℝ) = (m : ℝ) + (k : ℝ) := by exact_mod_cast (show n = m + k by omega)
  have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  push_cast
  nlinarith

/-- For `2 ≤ k < n`, `q(n, k) + r(n, k) ≠ 0` (line 146). -/
theorem q_add_r_ne_zero (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k < n) :
    qVal n k + rVal n k ≠ 0 := by
  have hq : qVal n k / tVal n k < -1 := q_div_t_lt_neg_one n k hk2 hkn
  have hr : rVal n k / tVal n k < 0 := by
    unfold rVal
    have ht := tVal_ne_zero n k
    have hneg : (-tVal n k * (((n + (n - k) + 1 : ℕ) : ℝ) / (2 * ((2 * (n - k) + 1 : ℕ) : ℝ)))) / tVal n k =
        -(((n + (n - k) + 1 : ℕ) : ℝ) / (2 * ((2 * (n - k) + 1 : ℕ) : ℝ))) := by
      field_simp
    rw [hneg]
    have : (0 : ℝ) < ((n + (n - k) + 1 : ℕ) : ℝ) / (2 * ((2 * (n - k) + 1 : ℕ) : ℝ)) := by positivity
    linarith
  have hsum : (qVal n k + rVal n k) / tVal n k < 0 := by
    rw [add_div]; linarith
  intro h0
  rw [h0, zero_div] at hsum
  exact lt_irrefl 0 hsum

/-- Exact Racah sum for `(i, k)` in block `k + 1` relative to the `(i, k+1)` single-term Racah sum (line 107). -/
theorem racahSum_next_col_ratio (n k i : ℕ) (hkn : k < n) (hik : i ≤ k) :
    racahSum n n (2 * (n - i)) n (3 * n - 2 * (k + 1)) (2 * (n - k)) =
      ((2 * ((n - i : ℕ) : ℝ) * (((n - i : ℕ) : ℝ) + 1) -
        (n : ℝ) * ((n : ℝ) + ((n - k : ℕ) : ℝ) + 1)) / ((n - k : ℕ) : ℝ)) *
      racahSum n n (2 * (n - i)) n (3 * n - 2 * (k + 1)) (2 * (n - k - 1)) := by
  set m := n - k with hm_def
  set j := n - i with hj_def
  have hm1 : 1 ≤ m := by omega
  have hrhs : racahSum n n (2 * j) n (3 * n - 2 * (k + 1)) (2 * (m - 1)) =
      ((-1 : ℝ) ^ (3 * n - (k + 1) - i) * factR (3 * n - (k + 1) - i + 1)) /
        (factR (m - 1) * factR (k + 1 - i) * factR j * factR i * factR (m - 1)) := by
    have h1 : n - (k + 1) = m - 1 := by omega
    have := racahSum_last_col n (k + 1) i (by omega) (by omega)
    simpa only [h1, ← hj_def] using this
  rw [hrhs]
  set z0 := n + m - 1 + j with hz0_def
  have hz0_eq : 3 * n - (k + 1) - i = z0 := by omega
  rw [hz0_eq]
  by_cases hi0 : i = 0
  · subst hi0
    have hj_eq : j = n := by omega
    rw [racahSum_eq_sum
      (L1 := n + j) (L2 := n + 2 * m - 1) (L3 := n + m) (L4 := z0)
      (U1 := 2 * n + m - 1) (U2 := n + m + j) (U3 := n + 2 * m - 1 + j)
      (zMin := z0) (zMax := z0)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]
    rw [Finset.Icc_self, Finset.sum_singleton]
    unfold racahTerm
    rw [show z0 - (n + j) = m - 1 by omega,
        show z0 - (n + 2 * m - 1) = k by omega,
        show z0 - (n + m) = n - 1 by omega,
        show z0 - z0 = 0 by omega,
        show (2 * n + m - 1) - z0 = 0 by omega,
        show (n + m + j) - z0 = 1 by omega,
        show (n + 2 * m - 1 + j) - z0 = m by omega,
        factR_zero, show factR 1 = 1 by simp [factR]]
    have hfk : factR (k + 1 - 0) = ((k + 1 : ℕ) : ℝ) * factR k := by
      simp only [Nat.sub_zero]; exact factR_succ k
    have hfn : factR n = (n : ℝ) * factR (n - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, factR_succ (n - 1)]
      congr 1; exact_mod_cast hn1.symm
    have hfm : factR m = (m : ℝ) * factR (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, factR_succ (m - 1)]
      congr 1; exact_mod_cast hm_eq.symm
    rw [hj_eq, hfk, hfn, hfm]
    have hne1 := factR_ne_zero (m - 1)
    have hne2 := factR_ne_zero k
    have hne3 := factR_ne_zero (n - 1)
    have hne4 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne5 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne6 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk_eq : (k : ℝ) = (n : ℝ) - (m : ℝ) := by
      have : k + m = n := by omega
      have hR : (k : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast this
      linarith
    field_simp
    push_cast
    rw [hk_eq]
    ring
  · rw [racahSum_eq_sum
      (L1 := n + j) (L2 := n + 2 * m - 1) (L3 := n + m) (L4 := z0)
      (U1 := 2 * n + m - 1) (U2 := n + m + j) (U3 := n + 2 * m - 1 + j)
      (zMin := z0) (zMax := z0 + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]
    have hIcc : Finset.Icc z0 (z0 + 1) = {z0, z0 + 1} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_pair (by omega)]
    unfold racahTerm
    rw [show z0 - (n + j) = m - 1 by omega,
        show z0 - (n + 2 * m - 1) = k - i by omega,
        show z0 - (n + m) = j - 1 by omega,
        show z0 - z0 = 0 by omega,
        show (2 * n + m - 1) - z0 = i by omega,
        show (n + m + j) - z0 = 1 by omega,
        show (n + 2 * m - 1 + j) - z0 = m by omega,
        show z0 + 1 - (n + j) = m by omega,
        show z0 + 1 - (n + 2 * m - 1) = k + 1 - i by omega,
        show z0 + 1 - (n + m) = j by omega,
        show z0 + 1 - z0 = 1 by omega,
        show (2 * n + m - 1) - (z0 + 1) = i - 1 by omega,
        show (n + m + j) - (z0 + 1) = 0 by omega,
        show (n + 2 * m - 1 + j) - (z0 + 1) = m - 1 by omega,
        factR_zero, show factR 1 = 1 by simp [factR]]
    have hfm : factR m = (m : ℝ) * factR (m - 1) := by
      have h : m = (m - 1) + 1 := by omega
      conv_lhs => rw [h, factR_succ (m - 1)]
      congr 1; exact_mod_cast h.symm
    have hfk : factR (k + 1 - i) = ((k + 1 - i : ℕ) : ℝ) * factR (k - i) := by
      have h : k + 1 - i = (k - i) + 1 := by omega
      conv_lhs => rw [h, factR_succ (k - i)]
      congr 1; exact_mod_cast h.symm
    have hfj : factR j = (j : ℝ) * factR (j - 1) := by
      have h : j = (j - 1) + 1 := by omega
      conv_lhs => rw [h, factR_succ (j - 1)]
      congr 1; exact_mod_cast h.symm
    have hfi : factR i = (i : ℝ) * factR (i - 1) := by
      have h : i = (i - 1) + 1 := by omega
      conv_lhs => rw [h, factR_succ (i - 1)]
      congr 1; exact_mod_cast h.symm
    have hfz : factR (z0 + 1 + 1) = ((z0 + 2 : ℕ) : ℝ) * factR (z0 + 1) := by
      have h : z0 + 1 + 1 = (z0 + 1) + 1 := by omega
      rw [h, factR_succ (z0 + 1)]
    rw [hfm, hfk, hfj, hfi, hfz, pow_succ]
    have hne1 := factR_ne_zero (m - 1)
    have hne2 := factR_ne_zero (k - i)
    have hne3 := factR_ne_zero (j - 1)
    have hne4 := factR_ne_zero (i - 1)
    have hne5 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne6 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne7 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne8 : ((k + 1 - i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_sub : ((k + 1 - i : ℕ) : ℝ) = (j : ℝ) - (m : ℝ) + 1 := by
      have : (k + 1 - i) + m = j + 1 := by omega
      have hR : ((k + 1 - i : ℕ) : ℝ) + (m : ℝ) = (j : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hi_eq : (i : ℝ) = (n : ℝ) - (j : ℝ) := by
      have : i + j = n := by omega
      have hR : (i : ℝ) + (j : ℝ) = (n : ℝ) := by exact_mod_cast this
      linarith
    have hz_eq : ((z0 + 2 : ℕ) : ℝ) = (n : ℝ) + (m : ℝ) + (j : ℝ) + 1 := by
      have : z0 + 2 = n + m + j + 1 := by omega
      exact_mod_cast this
    field_simp
    rw [hk_sub, hi_eq, hz_eq]
    ring

/-- The nonzero constant `C(n, k)` in eq. (6) (lines 101-104). -/
def ratioConst (n k : ℕ) : ℝ :=
  Real.sqrt (((2 * (n - k) + 1 : ℕ) : ℝ) / ((2 * (n - k - 1) + 1 : ℕ) : ℝ)) *
    (triDelta n (3 * n - 2 * (k + 1)) (2 * (n - k)) * triDelta n n (2 * (n - k))) /
    (triDelta n (3 * n - 2 * (k + 1)) (2 * (n - k - 1)) * triDelta n n (2 * (n - k - 1)))

theorem ratioConst_ne_zero (n k : ℕ) (hkn : k < n) : ratioConst n k ≠ 0 := by
  unfold ratioConst
  have h1 : Real.sqrt (((2 * (n - k) + 1 : ℕ) : ℝ) / ((2 * (n - k - 1) + 1 : ℕ) : ℝ)) ≠ 0 := by
    apply ne_of_gt; apply Real.sqrt_pos.mpr; positivity
  have h2 := triDelta_ne_zero (triAdmissible_triple n (k + 1) k (by omega) (by omega))
  have h3 := triDelta_ne_zero (triAdmissible_pair n k (by omega))
  have h4 := triDelta_ne_zero (triAdmissible_triple n (k + 1) (k + 1) (by omega) le_rfl)
  have h5 := triDelta_ne_zero (triAdmissible_pair n (k + 1) (by omega))
  have hm_eq : n - (k + 1) = n - k - 1 := by omega
  rw [hm_eq] at h4 h5
  exact div_ne_zero (mul_ne_zero h1 (mul_ne_zero h2 h3)) (mul_ne_zero h4 h5)

/-- Equation (6) (lines 101-104):
`F^{(k+1)}_{ik} / F^{(k+1)}_{i,k+1} = ratioConst n k * (2j(j+1) - n(n+m+1)) / m`. -/
theorem recouplingF_next_ratio (n k : ℕ) (hkn : k < n) (i : Fin (k + 1)) :
    recouplingF n (k + 1) ⟨i.val, by omega⟩ ⟨k, by omega⟩ /
      recouplingF n (k + 1) ⟨i.val, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩ =
      ratioConst n k *
        ((2 * ((n - i.val : ℕ) : ℝ) * (((n - i.val : ℕ) : ℝ) + 1) -
          (n : ℝ) * ((n : ℝ) + ((n - k : ℕ) : ℝ) + 1)) / ((n - k : ℕ) : ℝ)) := by
  have hi : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  have hsub : n - (k + 1) = n - k - 1 := by omega
  unfold recouplingF wigner6j ratioConst
  dsimp only
  rw [hsub, racahSum_next_col_ratio n k i.val hkn hi]
  have hsqrt1 : Real.sqrt (((2 * (n - i.val) + 1 : ℕ) : ℝ) * ((2 * (n - k) + 1 : ℕ) : ℝ)) =
      Real.sqrt ((2 * (n - i.val) + 1 : ℕ) : ℝ) * Real.sqrt ((2 * (n - k) + 1 : ℕ) : ℝ) :=
    Real.sqrt_mul (by positivity) _
  have hsqrt2 : Real.sqrt (((2 * (n - i.val) + 1 : ℕ) : ℝ) * ((2 * (n - k - 1) + 1 : ℕ) : ℝ)) =
      Real.sqrt ((2 * (n - i.val) + 1 : ℕ) : ℝ) * Real.sqrt ((2 * (n - k - 1) + 1 : ℕ) : ℝ) :=
    Real.sqrt_mul (by positivity) _
  have hsqrt3 : Real.sqrt (((2 * (n - k) + 1 : ℕ) : ℝ) / ((2 * (n - k - 1) + 1 : ℕ) : ℝ)) =
      Real.sqrt ((2 * (n - k) + 1 : ℕ) : ℝ) / Real.sqrt ((2 * (n - k - 1) + 1 : ℕ) : ℝ) :=
    Real.sqrt_div (by positivity) _
  rw [hsqrt1, hsqrt2, hsqrt3]
  have hne_sign : ((-1 : ℝ) ^ (3 * n - (k + 1))) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hne_sj : Real.sqrt ((2 * (n - i.val) + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hne_sm1 : Real.sqrt ((2 * (n - k - 1) + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hne_t1 := triDelta_ne_zero (triAdmissible_pair n i.val (by omega))
  have hne_t2 : triDelta n (3 * n - 2 * (k + 1)) (2 * (n - k - 1)) ≠ 0 := by
    have := triDelta_ne_zero (triAdmissible_triple n (k + 1) (k + 1) (by omega) le_rfl)
    simpa only [hsub] using this
  have hne_t3 : triDelta n n (2 * (n - k - 1)) ≠ 0 := by
    have := triDelta_ne_zero (triAdmissible_pair n (k + 1) (by omega))
    simpa only [hsub] using this
  have hne_t4 := triDelta_ne_zero (triAdmissible_triple n (k + 1) i.val (by omega) (by omega))
  have hne_rs : racahSum n n (2 * (n - i.val)) n (3 * n - 2 * (k + 1)) (2 * (n - k - 1)) ≠ 0 := by
    have h1 := racahSum_last_col n (k + 1) i.val (by omega) (by omega)
    rw [hsub] at h1
    rw [h1]
    have := factR_ne_zero (3 * n - (k + 1) - i.val + 1)
    have := factR_ne_zero (n - k - 1)
    have := factR_ne_zero (k + 1 - i.val)
    have := factR_ne_zero (n - i.val)
    have := factR_ne_zero i.val
    have : ((-1 : ℝ) ^ (3 * n - (k + 1) - i.val)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact div_ne_zero (mul_ne_zero ‹_› ‹_›) (by positivity)
  have hne_m : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Two-row linear independence of columns `k` and `k+1` of `F^{(k+1)}` on any two distinct rows
`i₁ ≠ i₂` among `0, ..., k` (line 105). -/
theorem recouplingF_next_two_row_det_ne_zero (n k : ℕ) (hkn : k < n)
    (i₁ i₂ : Fin (k + 1)) (hne : i₁ ≠ i₂) :
    recouplingF n (k + 1) ⟨i₁.val, by omega⟩ ⟨k, by omega⟩ *
      recouplingF n (k + 1) ⟨i₂.val, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩ -
    recouplingF n (k + 1) ⟨i₂.val, by omega⟩ ⟨k, by omega⟩ *
      recouplingF n (k + 1) ⟨i₁.val, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩ ≠ 0 := by
  have hz1 := recouplingF_last_col_ne_zero n (k + 1) (by omega) ⟨i₁.val, by omega⟩
  have hz2 := recouplingF_last_col_ne_zero n (k + 1) (by omega) ⟨i₂.val, by omega⟩
  have hr1 := recouplingF_next_ratio n k hkn i₁
  have hr2 := recouplingF_next_ratio n k hkn i₂
  intro hdet
  have hrat :
      recouplingF n (k + 1) ⟨i₁.val, by omega⟩ ⟨k, by omega⟩ /
        recouplingF n (k + 1) ⟨i₁.val, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩ =
      recouplingF n (k + 1) ⟨i₂.val, by omega⟩ ⟨k, by omega⟩ /
        recouplingF n (k + 1) ⟨i₂.val, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩ := by
    rw [div_eq_div_iff hz1 hz2]
    linarith
  rw [hr1, hr2] at hrat
  have hC := ratioConst_ne_zero n k hkn
  have hmul := mul_left_cancel₀ hC hrat
  have hm : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum : 2 * ((n - i₁.val : ℕ) : ℝ) * (((n - i₁.val : ℕ) : ℝ) + 1) -
      (n : ℝ) * ((n : ℝ) + ((n - k : ℕ) : ℝ) + 1) =
      2 * ((n - i₂.val : ℕ) : ℝ) * (((n - i₂.val : ℕ) : ℝ) + 1) -
      (n : ℝ) * ((n : ℝ) + ((n - k : ℕ) : ℝ) + 1) := by
    field_simp [hm] at hmul
    linarith
  have hdiff : (((n - i₁.val : ℕ) : ℝ) - ((n - i₂.val : ℕ) : ℝ)) *
      (((n - i₁.val : ℕ) : ℝ) + ((n - i₂.val : ℕ) : ℝ) + 1) = 0 := by linarith
  have hpos : (0 : ℝ) < ((n - i₁.val : ℕ) : ℝ) + ((n - i₂.val : ℕ) : ℝ) + 1 := by positivity
  have heqR : ((n - i₁.val : ℕ) : ℝ) = ((n - i₂.val : ℕ) : ℝ) := by
    rcases mul_eq_zero.mp hdiff with h | h <;> linarith
  have heqN : n - i₁.val = n - i₂.val := Nat.cast_injective heqR
  apply hne
  apply Fin.ext
  omega

/-- First part of eq. (5) (line 98): `F^{(k+1)}_{kk} = q(n, k) = t * (m - k*(n + 2m + 1)) / (2n)`. -/
theorem recouplingF_next_kk (n k : ℕ) (hkn : k < n) :
    recouplingF n (k + 1) ⟨k, by omega⟩ ⟨k, by omega⟩ = qVal n k := by
  rw [recouplingF_diag_eq, racahSum_next_col_ratio n k k hkn le_rfl]
  dsimp only
  set m := n - k with hm_def
  have hsub : n - (k + 1) = m - 1 := by omega
  have hrl : racahSum n n (2 * m) n (3 * n - 2 * (k + 1)) (2 * (m - 1)) =
      ((-1 : ℝ) ^ (3 * n - (k + 1) - k) * factR (3 * n - (k + 1) - k + 1)) /
        (factR (m - 1) * factR 1 * factR m * factR k * factR (m - 1)) := by
    have := racahSum_last_col n (k + 1) k (by omega) (by omega)
    simpa only [hsub, show k + 1 - k = 1 by omega] using this
  rw [hrl, show factR 1 = 1 by simp [factR]]
  rw [triDeltaSq_eq_of_adm (triAdmissible_pair n k (by omega)),
      triDeltaSq_eq_of_adm (triAdmissible_triple n (k + 1) k (by omega) (by omega))]
  rw [show (n + n - 2 * m) / 2 = k by omega,
      show (n + 2 * m - n) / 2 = m by omega,
      show (n + n + 2 * m) / 2 + 1 = n + m + 1 by omega,
      show (n + (3 * n - 2 * (k + 1)) - 2 * m) / 2 = n - 1 by omega,
      show (n + 2 * m - (3 * n - 2 * (k + 1))) / 2 = 1 by omega,
      show (3 * n - 2 * (k + 1) + 2 * m - n) / 2 = 2 * m - 1 by omega,
      show (n + (3 * n - 2 * (k + 1)) + 2 * m) / 2 + 1 = 3 * n - (k + 1) - k + 1 by omega,
      show factR 1 = 1 by simp [factR]]
  unfold qVal tVal
  rw [← hm_def]
  have hsign : (-1 : ℝ) ^ (3 * n - (k + 1)) * (-1 : ℝ) ^ (3 * n - (k + 1) - k) = (-1 : ℝ) ^ k :=
    neg_one_pow_mul_eq (by omega)
  have hfn : factR n = (n : ℝ) * factR (n - 1) := by
    have h : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h, factR_succ (n - 1)]
    congr 1; exact_mod_cast h.symm
  have hfm : factR m = (m : ℝ) * factR (m - 1) := by
    have h : m = (m - 1) + 1 := by omega
    conv_lhs => rw [h, factR_succ (m - 1)]
    congr 1; exact_mod_cast h.symm
  have hf2m : factR (2 * m + 1) = ((2 * m + 1 : ℕ) : ℝ) * (2 * (m : ℝ)) * factR (2 * m - 1) := by
    have h1 : 2 * m + 1 = (2 * m) + 1 := by omega
    have h2 : 2 * m = (2 * m - 1) + 1 := by omega
    have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1, factR_succ (2 * m), h2, factR_succ (2 * m - 1)]
    push_cast; rw [hcast]; ring
  have hnum : 2 * (m : ℝ) * ((m : ℝ) + 1) - (n : ℝ) * ((n : ℝ) + (m : ℝ) + 1) =
      (m : ℝ) - (k : ℝ) * ((n + 2 * m + 1 : ℕ) : ℝ) := by
    have hk_eq : (k : ℝ) = (n : ℝ) - (m : ℝ) := by
      have : k + m = n := by omega
      have hR : (k : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast this
      linarith
    push_cast
    rw [hk_eq]
    ring
  rw [hfn, hf2m, hnum, hfm]
  have hne1 := factR_ne_zero (n + m + 1)
  have hne2 := factR_ne_zero (3 * n - (k + 1) - k + 1)
  have hne3 := factR_ne_zero (m - 1)
  have hne4 := factR_ne_zero k
  have hne5 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne6 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    (-1 : ℝ) ^ (3 * n - (k + 1)) * ((2 * m + 1 : ℕ) : ℝ) *
      (factR k * ((m : ℝ) * factR (m - 1)) * ((m : ℝ) * factR (m - 1)) / factR (n + m + 1) *
        (factR (n - 1) * 1 * factR (2 * m - 1) / factR (3 * n - (k + 1) - k + 1))) *
      (((m : ℝ) - (k : ℝ) * ((n + 2 * m + 1 : ℕ) : ℝ)) / (m : ℝ) *
        ((-1 : ℝ) ^ (3 * n - (k + 1) - k) * factR (3 * n - (k + 1) - k + 1) /
          (factR (m - 1) * 1 * ((m : ℝ) * factR (m - 1)) * factR k * factR (m - 1))))
        = ((-1 : ℝ) ^ (3 * n - (k + 1)) * (-1 : ℝ) ^ (3 * n - (k + 1) - k)) *
          (((2 * m + 1 : ℕ) : ℝ) * (2 * (m : ℝ)) * factR (2 * m - 1) * ((n : ℝ) * factR (n - 1))) /
          (((m : ℝ) * factR (m - 1)) * factR (n + m + 1)) *
          (((m : ℝ) - (k : ℝ) * ((n + 2 * m + 1 : ℕ) : ℝ)) / (2 * (n : ℝ))) := by
            field_simp
    _ = _ := by rw [hsign]

/-! ## Specific block values and Appendix A diagonal evaluations (lines 149, 177, 300, 315, 478-494) -/

/-- Block 1 overlap (line 149): `t(n, 1) = -1/2` for `n ≥ 1`. -/
theorem tVal_1 (n : ℕ) (hn : 1 ≤ n) : tVal n 1 = -1 / 2 := by
  unfold tVal
  set m := n - 1 with hm_def
  have hn_eq : n = m + 1 := by omega
  have h1 : factR (m + 1) = ((m + 1 : ℕ) : ℝ) * factR m := factR_succ m
  have h2 : factR (m + 1 + m + 1) = ((2 * m + 2 : ℕ) : ℝ) * factR (2 * m + 1) := by
    have e : m + 1 + m + 1 = (2 * m + 1) + 1 := by omega
    rw [e, factR_succ]
  rw [hn_eq, h1, h2]
  have hne1 := factR_ne_zero m
  have hne2 := factR_ne_zero (2 * m + 1)
  have hne3 : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

/-- Singlet overlap `t(n, n) = (-1)^n / (n + 1)` (line 300). -/
theorem tVal_n (n : ℕ) : tVal n n = (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) := by
  unfold tVal
  simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  rw [show factR 1 = 1 by simp [factR], factR_zero, factR_succ n]
  have hne1 := factR_ne_zero n
  have hne2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Block 2 diagonal entries for `n ≥ 2` (line 177):
`F^{(2)}_{11} = 1/2`, `F^{(2)}_{22} = n / (2(2n - 1))`. -/
theorem recouplingF_2_1 (n : ℕ) (hn : 2 ≤ n) :
    recouplingF n 2 ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 / 2 := by
  have h := recouplingF_next_kk n 1 (by omega)
  rw [h]
  unfold qVal
  rw [tVal_1 n (by omega)]
  have hm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  rw [hm]
  field_simp
  ring

theorem recouplingF_2_2 (n : ℕ) (hn : 2 ≤ n) :
    recouplingF n 2 ⟨2, by omega⟩ ⟨2, by omega⟩ = (n : ℝ) / (2 * (2 * (n : ℝ) - 1)) := by
  rw [recouplingF_kk n 2 hn]
  unfold tVal
  set m := n - 2 with hm_def
  have hn_eq : n = m + 2 := by omega
  have h1 : factR (m + 2) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m := by
    simp only [factR_succ]; ring
  have h2 : factR (m + 2 + m + 1) = ((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) * factR (2 * m + 1) := by
    have e : m + 2 + m + 1 = (2 * m + 1) + 2 := by omega
    rw [e]; simp only [factR_succ]; push_cast; ring
  rw [hn_eq, h1, h2]
  have hne1 := factR_ne_zero m
  have hne2 := factR_ne_zero (2 * m + 1)
  have hne3 : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne4 : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  have hne5 : 2 * ((m : ℝ) + 2) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Block 3 and 4 overlaps for `n ≥ 4` (line 315): `t(n, 3) = -n / (4(2n-3))` and `q(n, 3) = 1/2`. -/
theorem tVal_3 (n : ℕ) (hn : 4 ≤ n) :
    tVal n 3 = -(n : ℝ) / (4 * (2 * (n : ℝ) - 3)) := by
  unfold tVal
  set m := n - 3 with hm_def
  have hn_eq : n = m + 3 := by omega
  have h1 : factR (m + 3) = ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m := by
    simp only [factR_succ]; ring
  have h2 : factR (m + 3 + m + 1) = ((2 * m + 4 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ) *
      ((2 * m + 2 : ℕ) : ℝ) * factR (2 * m + 1) := by
    have e : m + 3 + m + 1 = (2 * m + 1) + 3 := by omega
    rw [e]; simp only [factR_succ]; push_cast; ring
  rw [hn_eq, h1, h2]
  have hne1 := factR_ne_zero m
  have hne2 := factR_ne_zero (2 * m + 1)
  have hne3 : ((2 * m + 4 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne4 : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne5 : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff (by positivity [factR_pos]) (by push_cast; linarith)]
  push_cast
  ring

theorem qVal_3 (n : ℕ) (hn : 4 ≤ n) : qVal n 3 = 1 / 2 := by
  unfold qVal
  rw [tVal_3 n hn]
  have hm : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hne1 : 2 * (n : ℝ) - 3 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hne2 : (n : ℝ) ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  push_cast
  rw [hm]
  have hne3 : 4 * (2 * (n : ℝ) - 3) ≠ 0 := mul_ne_zero (by norm_num) hne1
  have hne4 : 2 * (n : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hne2
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hne3 hne4) (by norm_num)]
  ring

/-- Appendix A (line 490): `F^{(5)}_{55} = -n(n-1) / (8(2n-7)(2n-5))` for `n ≥ 5`. -/
theorem recouplingF_5_5 (n : ℕ) (hn : 5 ≤ n) :
    recouplingF n 5 ⟨5, by omega⟩ ⟨5, by omega⟩ =
      -((n : ℝ) * ((n : ℝ) - 1)) / (8 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5)) := by
  rw [recouplingF_kk n 5 hn]
  unfold tVal
  set m := n - 5 with hm_def
  have hn_eq : n = m + 5 := by omega
  have h1 : factR (m + 5) = ((m + 5 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) *
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m := by
    simp only [factR_succ]; ring
  have h2 : factR (m + 5 + m + 1) = ((2 * m + 6 : ℕ) : ℝ) * ((2 * m + 5 : ℕ) : ℝ) *
      ((2 * m + 4 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) * factR (2 * m + 1) := by
    have e : m + 5 + m + 1 = (2 * m + 1) + 5 := by omega
    rw [e]; simp only [factR_succ]; push_cast; ring
  rw [hn_eq, h1, h2]
  have hne1 := factR_ne_zero m
  have hne2 := factR_ne_zero (2 * m + 1)
  rw [div_eq_div_iff (by positivity [factR_pos]) (by
    push_cast
    have h1 : 2 * ((m : ℝ) + 5) - 7 ≠ 0 := by linarith
    have h2 : 2 * ((m : ℝ) + 5) - 5 ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (by norm_num) h1) h2)]
  push_cast
  ring

/-- Appendix A (line 488): `F^{(5)}_{11} = (n-3)(11n-20) / (8(2n-5)(2n-3))` for `n ≥ 5`. -/
theorem recouplingF_5_1 (n : ℕ) (hn : 5 ≤ n) :
    recouplingF n 5 ⟨1, by omega⟩ ⟨1, by omega⟩ =
      (((n : ℝ) - 3) * (11 * (n : ℝ) - 20)) / (8 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3)) := by
  rw [recouplingF_diag_eq]
  dsimp only
  set m := n - 5 with hm_def
  have hn_eq : n = m + 5 := by omega
  rw [racahSum_eq_sum
    (L1 := 2 * n - 1) (L2 := 3 * n - 6) (L3 := 2 * n - 1) (L4 := 3 * n - 6)
    (U1 := 3 * n - 5) (U2 := 3 * n - 2) (U3 := 4 * n - 7)
    (zMin := 3 * n - 6) (zMax := 3 * n - 5)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)]
  have hIcc : Finset.Icc (3 * n - 6) (3 * n - 5) = {3 * n - 6, 3 * n - 5} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIcc, Finset.sum_pair (by omega)]
  rw [triDeltaSq_eq_of_adm (triAdmissible_pair n 1 (by omega)),
      triDeltaSq_eq_of_adm (triAdmissible_triple n 5 1 hn (by omega))]
  unfold racahTerm
  rw [hn_eq]
  rw [show (m + 5 + (m + 5) - 2 * (m + 5 - 1)) / 2 = 1 by omega,
      show (m + 5 + 2 * (m + 5 - 1) - (m + 5)) / 2 = m + 4 by omega,
      show (m + 5 + (m + 5) + 2 * (m + 5 - 1)) / 2 + 1 = 2 * m + 10 by omega,
      show (m + 5 + (3 * (m + 5) - 2 * 5) - 2 * (m + 5 - 1)) / 2 = m + 1 by omega,
      show (m + 5 + 2 * (m + 5 - 1) - (3 * (m + 5) - 2 * 5)) / 2 = 4 by omega,
      show (3 * (m + 5) - 2 * 5 + 2 * (m + 5 - 1) - (m + 5)) / 2 = 2 * m + 4 by omega,
      show (m + 5 + (3 * (m + 5) - 2 * 5) + 2 * (m + 5 - 1)) / 2 + 1 = 3 * m + 10 by omega,
      show 3 * (m + 5) - 6 + 1 = 3 * m + 10 by omega,
      show 3 * (m + 5) - 5 + 1 = 3 * m + 11 by omega,
      show 3 * (m + 5) - 6 - (2 * (m + 5) - 1) = m by omega,
      show 3 * (m + 5) - 6 - (3 * (m + 5) - 6) = 0 by omega,
      show 3 * (m + 5) - 5 - (3 * (m + 5) - 6) = 1 by omega,
      show 3 * (m + 5) - 2 - (3 * (m + 5) - 6) = 4 by omega,
      show 4 * (m + 5) - 7 - (3 * (m + 5) - 6) = m + 4 by omega,
      show 3 * (m + 5) - 5 - (2 * (m + 5) - 1) = m + 1 by omega,
      show 3 * (m + 5) - 5 - (3 * (m + 5) - 5) = 0 by omega,
      show 3 * (m + 5) - 2 - (3 * (m + 5) - 5) = 3 by omega,
      show 4 * (m + 5) - 7 - (3 * (m + 5) - 5) = m + 3 by omega,
      show 2 * (m + 5 - 1) + 1 = 2 * m + 9 by omega]
  have hsign1 : (-1 : ℝ) ^ (3 * (m + 5) - 5) * (-1 : ℝ) ^ (3 * (m + 5) - 6) = -1 := by
    have := neg_one_pow_mul_eq (a := 3 * (m + 5) - 5) (b := 3 * (m + 5) - 6) (c := 1) (by omega)
    simpa using this
  have hsign2 : (-1 : ℝ) ^ (3 * (m + 5) - 5) * (-1 : ℝ) ^ (3 * (m + 5) - 5) = 1 := by
    have := neg_one_pow_mul_eq (a := 3 * (m + 5) - 5) (b := 3 * (m + 5) - 5) (c := 0) (by omega)
    simpa using this
  have hf1 : factR (m + 4) = ((m + 4 : ℕ) : ℝ) * factR (m + 3) := factR_succ (m + 3)
  have hf1b : factR (m + 3) = ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m := by
    simp only [factR_succ]; ring
  have hf2 : factR (m + 1) = ((m + 1 : ℕ) : ℝ) * factR m := factR_succ m
  have hf3 : factR (3 * m + 11) = ((3 * m + 11 : ℕ) : ℝ) * factR (3 * m + 10) := factR_succ (3 * m + 10)
  have hf4 : factR (2 * m + 10) = ((2 * m + 10 : ℕ) : ℝ) * ((2 * m + 9 : ℕ) : ℝ) *
      ((2 * m + 8 : ℕ) : ℝ) * ((2 * m + 7 : ℕ) : ℝ) * ((2 * m + 6 : ℕ) : ℝ) *
      ((2 * m + 5 : ℕ) : ℝ) * factR (2 * m + 4) := by
    have e : 2 * m + 10 = (2 * m + 4) + 6 := by omega
    rw [e]; simp only [factR_succ]; push_cast; ring
  rw [hf1, hf2, hf3, hf4, factR_zero, show factR 1 = 1 by simp [factR],
      show factR 3 = 6 by norm_num [factR, Nat.factorial],
      show factR 4 = 24 by norm_num [factR, Nat.factorial]]
  have hne_m := factR_ne_zero m
  have hne_m3 := factR_ne_zero (m + 3)
  have hne_2m4 := factR_ne_zero (2 * m + 4)
  have hne_3m10 := factR_ne_zero (3 * m + 10)
  rw [mul_add]
  have hmove : ∀ (s a b c d : ℝ), s * a * b * (c * d) = a * b * ((s * c) * d) := fun _ _ _ _ _ => by ring
  -- Pull the sign into each of the two summands
  calc
    (-1 : ℝ) ^ (3 * (m + 5) - 5) * ((2 * m + 9 : ℕ) : ℝ) *
      (1 * (((m + 4 : ℕ) : ℝ) * factR (m + 3)) * (((m + 4 : ℕ) : ℝ) * factR (m + 3)) /
        (((2 * m + 10 : ℕ) : ℝ) * ((2 * m + 9 : ℕ) : ℝ) * ((2 * m + 8 : ℕ) : ℝ) *
         ((2 * m + 7 : ℕ) : ℝ) * ((2 * m + 6 : ℕ) : ℝ) * ((2 * m + 5 : ℕ) : ℝ) *
         factR (2 * m + 4)) *
       ((((m + 1 : ℕ) : ℝ) * factR m) * 24 * factR (2 * m + 4) / factR (3 * m + 10))) *
      ((-1 : ℝ) ^ (3 * (m + 5) - 6) * factR (3 * m + 10) /
          (factR m * 1 * factR m * 1 * 1 * 24 * (((m + 4 : ℕ) : ℝ) * factR (m + 3)))) +
    (-1 : ℝ) ^ (3 * (m + 5) - 5) * ((2 * m + 9 : ℕ) : ℝ) *
      (1 * (((m + 4 : ℕ) : ℝ) * factR (m + 3)) * (((m + 4 : ℕ) : ℝ) * factR (m + 3)) /
        (((2 * m + 10 : ℕ) : ℝ) * ((2 * m + 9 : ℕ) : ℝ) * ((2 * m + 8 : ℕ) : ℝ) *
         ((2 * m + 7 : ℕ) : ℝ) * ((2 * m + 6 : ℕ) : ℝ) * ((2 * m + 5 : ℕ) : ℝ) *
         factR (2 * m + 4)) *
       ((((m + 1 : ℕ) : ℝ) * factR m) * 24 * factR (2 * m + 4) / factR (3 * m + 10))) *
      ((-1 : ℝ) ^ (3 * (m + 5) - 5) * (((3 * m + 11 : ℕ) : ℝ) * factR (3 * m + 10)) /
          ((((m + 1 : ℕ) : ℝ) * factR m) * 1 * (((m + 1 : ℕ) : ℝ) * factR m) * 1 * 1 * 6 *
            factR (m + 3)))
        = ((2 * m + 9 : ℕ) : ℝ) *
          (1 * (((m + 4 : ℕ) : ℝ) * factR (m + 3)) * (((m + 4 : ℕ) : ℝ) * factR (m + 3)) /
            (((2 * m + 10 : ℕ) : ℝ) * ((2 * m + 9 : ℕ) : ℝ) * ((2 * m + 8 : ℕ) : ℝ) *
             ((2 * m + 7 : ℕ) : ℝ) * ((2 * m + 6 : ℕ) : ℝ) * ((2 * m + 5 : ℕ) : ℝ) *
             factR (2 * m + 4)) *
           ((((m + 1 : ℕ) : ℝ) * factR m) * 24 * factR (2 * m + 4) / factR (3 * m + 10))) *
          (((-1 : ℝ) ^ (3 * (m + 5) - 5) * (-1 : ℝ) ^ (3 * (m + 5) - 6)) * factR (3 * m + 10) /
              (factR m * 1 * factR m * 1 * 1 * 24 * (((m + 4 : ℕ) : ℝ) * factR (m + 3))) +
           ((-1 : ℝ) ^ (3 * (m + 5) - 5) * (-1 : ℝ) ^ (3 * (m + 5) - 5)) *
              (((3 * m + 11 : ℕ) : ℝ) * factR (3 * m + 10)) /
              ((((m + 1 : ℕ) : ℝ) * factR m) * 1 * (((m + 1 : ℕ) : ℝ) * factR m) * 1 * 1 * 6 *
                factR (m + 3))) := by ring
    _ = (((m + 5 : ℕ) : ℝ) - 3) * (11 * ((m + 5 : ℕ) : ℝ) - 20) /
          (8 * (2 * ((m + 5 : ℕ) : ℝ) - 5) * (2 * ((m + 5 : ℕ) : ℝ) - 3)) := by
        rw [hsign1, hsign2, hf1b]
        push_cast
        have hp9 : 2 * ((m : ℝ) + 5) - 5 ≠ 0 := by linarith
        have hp10 : 2 * ((m : ℝ) + 5) - 3 ≠ 0 := by linarith
        field_simp
        ring

/-- Appendix A (line 489): `F^{(5)}_{33} = -(5n^2 - 32n + 42) / (4(2n-7)(2n-3))` for `n ≥ 5`. -/
theorem recouplingF_5_3 (n : ℕ) (hn : 5 ≤ n) :
    recouplingF n 5 ⟨3, by omega⟩ ⟨3, by omega⟩ =
      -(5 * (n : ℝ) ^ 2 - 32 * (n : ℝ) + 42) / (4 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 3)) := by
  rw [recouplingF_diag_eq]
  dsimp only
  set m := n - 5 with hm_def
  have hn_eq : n = m + 5 := by omega
  rw [racahSum_eq_sum
    (L1 := 2 * n - 3) (L2 := 3 * n - 8) (L3 := 2 * n - 3) (L4 := 3 * n - 8)
    (U1 := 3 * n - 5) (U2 := 3 * n - 6) (U3 := 4 * n - 11)
    (zMin := 3 * n - 8) (zMax := 3 * n - 6)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)]
  have hIcc : Finset.Icc (3 * n - 8) (3 * n - 6) = {3 * n - 8, 3 * n - 7, 3 * n - 6} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
  rw [triDeltaSq_eq_of_adm (triAdmissible_pair n 3 (by omega)),
      triDeltaSq_eq_of_adm (triAdmissible_triple n 5 3 hn (by omega))]
  unfold racahTerm
  rw [hn_eq]
  rw [show (m + 5 + (m + 5) - 2 * (m + 5 - 3)) / 2 = 3 by omega,
      show (m + 5 + 2 * (m + 5 - 3) - (m + 5)) / 2 = m + 2 by omega,
      show (m + 5 + (m + 5) + 2 * (m + 5 - 3)) / 2 + 1 = 2 * m + 8 by omega,
      show (m + 5 + (3 * (m + 5) - 2 * 5) - 2 * (m + 5 - 3)) / 2 = m + 3 by omega,
      show (m + 5 + 2 * (m + 5 - 3) - (3 * (m + 5) - 2 * 5)) / 2 = 2 by omega,
      show (3 * (m + 5) - 2 * 5 + 2 * (m + 5 - 3) - (m + 5)) / 2 = 2 * m + 2 by omega,
      show (m + 5 + (3 * (m + 5) - 2 * 5) + 2 * (m + 5 - 3)) / 2 + 1 = 3 * m + 8 by omega,
      show 3 * (m + 5) - 8 + 1 = 3 * m + 8 by omega,
      show 3 * (m + 5) - 7 + 1 = 3 * m + 9 by omega,
      show 3 * (m + 5) - 6 + 1 = 3 * m + 10 by omega,
      show 3 * (m + 5) - 8 - (2 * (m + 5) - 3) = m by omega,
      show 3 * (m + 5) - 8 - (3 * (m + 5) - 8) = 0 by omega,
      show 3 * (m + 5) - 5 - (3 * (m + 5) - 8) = 3 by omega,
      show 3 * (m + 5) - 6 - (3 * (m + 5) - 8) = 2 by omega,
      show 4 * (m + 5) - 11 - (3 * (m + 5) - 8) = m + 2 by omega,
      show 3 * (m + 5) - 7 - (2 * (m + 5) - 3) = m + 1 by omega,
      show 3 * (m + 5) - 7 - (3 * (m + 5) - 8) = 1 by omega,
      show 3 * (m + 5) - 5 - (3 * (m + 5) - 7) = 2 by omega,
      show 3 * (m + 5) - 6 - (3 * (m + 5) - 7) = 1 by omega,
      show 4 * (m + 5) - 11 - (3 * (m + 5) - 7) = m + 1 by omega,
      show 3 * (m + 5) - 6 - (2 * (m + 5) - 3) = m + 2 by omega,
      show 3 * (m + 5) - 5 - (3 * (m + 5) - 6) = 1 by omega,
      show 3 * (m + 5) - 6 - (3 * (m + 5) - 6) = 0 by omega,
      show 4 * (m + 5) - 11 - (3 * (m + 5) - 6) = m by omega,
      show 2 * (m + 5 - 3) + 1 = 2 * m + 5 by omega]
  have hsign1 : (-1 : ℝ) ^ (3 * (m + 5) - 5) * (-1 : ℝ) ^ (3 * (m + 5) - 8) = -1 := by
    have := neg_one_pow_mul_eq (a := 3 * (m + 5) - 5) (b := 3 * (m + 5) - 8) (c := 1) (by omega)
    simpa using this
  have hsign2 : (-1 : ℝ) ^ (3 * (m + 5) - 5) * (-1 : ℝ) ^ (3 * (m + 5) - 7) = 1 := by
    have := neg_one_pow_mul_eq (a := 3 * (m + 5) - 5) (b := 3 * (m + 5) - 7) (c := 0) (by omega)
    simpa using this
  have hsign3 : (-1 : ℝ) ^ (3 * (m + 5) - 5) * (-1 : ℝ) ^ (3 * (m + 5) - 6) = -1 := by
    have := neg_one_pow_mul_eq (a := 3 * (m + 5) - 5) (b := 3 * (m + 5) - 6) (c := 1) (by omega)
    simpa using this
  have hfm3 : factR (m + 3) = ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m := by
    simp only [factR_succ]; ring
  have hfm2 : factR (m + 2) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m := by
    simp only [factR_succ]; ring
  have hfm1 : factR (m + 1) = ((m + 1 : ℕ) : ℝ) * factR m := factR_succ m
  have hf3m9 : factR (3 * m + 9) = ((3 * m + 9 : ℕ) : ℝ) * factR (3 * m + 8) := factR_succ (3 * m + 8)
  have hf3m10 : factR (3 * m + 10) = ((3 * m + 10 : ℕ) : ℝ) * ((3 * m + 9 : ℕ) : ℝ) * factR (3 * m + 8) := by
    have e : 3 * m + 10 = (3 * m + 8) + 2 := by omega
    rw [e]; simp only [factR_succ]; push_cast; ring
  have hf2m8 : factR (2 * m + 8) = ((2 * m + 8 : ℕ) : ℝ) * ((2 * m + 7 : ℕ) : ℝ) *
      ((2 * m + 6 : ℕ) : ℝ) * ((2 * m + 5 : ℕ) : ℝ) * ((2 * m + 4 : ℕ) : ℝ) *
      ((2 * m + 3 : ℕ) : ℝ) * factR (2 * m + 2) := by
    have e : 2 * m + 8 = (2 * m + 2) + 6 := by omega
    rw [e]; simp only [factR_succ]; push_cast; ring
  rw [hfm3, hfm2, hfm1, hf3m9, hf3m10, hf2m8, factR_zero,
      show factR 1 = 1 by simp [factR],
      show factR 2 = 2 by norm_num [factR, Nat.factorial],
      show factR 3 = 6 by norm_num [factR, Nat.factorial]]
  have hne_m := factR_ne_zero m
  have hne_2m2 := factR_ne_zero (2 * m + 2)
  have hne_3m8 := factR_ne_zero (3 * m + 8)
  have hdist :
      (-1 : ℝ) ^ (3 * (m + 5) - 5) * ((2 * m + 5 : ℕ) : ℝ) *
      (6 * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m) *
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m) /
        (((2 * m + 8 : ℕ) : ℝ) * ((2 * m + 7 : ℕ) : ℝ) * ((2 * m + 6 : ℕ) : ℝ) *
         ((2 * m + 5 : ℕ) : ℝ) * ((2 * m + 4 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ) *
         factR (2 * m + 2)) *
       ((((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m) * 2 *
         factR (2 * m + 2) / factR (3 * m + 8))) *
      ((-1 : ℝ) ^ (3 * (m + 5) - 8) * factR (3 * m + 8) /
          (factR m * 1 * factR m * 1 * 6 * 2 * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m)) +
       ((-1 : ℝ) ^ (3 * (m + 5) - 7) * (((3 * m + 9 : ℕ) : ℝ) * factR (3 * m + 8)) /
          ((((m + 1 : ℕ) : ℝ) * factR m) * 1 * (((m + 1 : ℕ) : ℝ) * factR m) * 1 * 2 * 1 *
            (((m + 1 : ℕ) : ℝ) * factR m)) +
        (-1 : ℝ) ^ (3 * (m + 5) - 6) * (((3 * m + 10 : ℕ) : ℝ) * ((3 * m + 9 : ℕ) : ℝ) * factR (3 * m + 8)) /
          ((((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m) * 2 *
            (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m) * 2 * 1 * 1 * factR m))) =
      ((2 * m + 5 : ℕ) : ℝ) *
      (6 * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m) *
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m) /
        (((2 * m + 8 : ℕ) : ℝ) * ((2 * m + 7 : ℕ) : ℝ) * ((2 * m + 6 : ℕ) : ℝ) *
         ((2 * m + 5 : ℕ) : ℝ) * ((2 * m + 4 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ) *
         factR (2 * m + 2)) *
       ((((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m) * 2 *
         factR (2 * m + 2) / factR (3 * m + 8))) *
      (((-1 : ℝ) ^ (3 * (m + 5) - 5) * (-1 : ℝ) ^ (3 * (m + 5) - 8)) * factR (3 * m + 8) /
          (factR m * 1 * factR m * 1 * 6 * 2 * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m)) +
       (((-1 : ℝ) ^ (3 * (m + 5) - 5) * (-1 : ℝ) ^ (3 * (m + 5) - 7)) *
          (((3 * m + 9 : ℕ) : ℝ) * factR (3 * m + 8)) /
          ((((m + 1 : ℕ) : ℝ) * factR m) * 1 * (((m + 1 : ℕ) : ℝ) * factR m) * 1 * 2 * 1 *
            (((m + 1 : ℕ) : ℝ) * factR m)) +
        ((-1 : ℝ) ^ (3 * (m + 5) - 5) * (-1 : ℝ) ^ (3 * (m + 5) - 6)) *
          (((3 * m + 10 : ℕ) : ℝ) * ((3 * m + 9 : ℕ) : ℝ) * factR (3 * m + 8)) /
          ((((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m) * 2 *
            (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * factR m) * 2 * 1 * 1 * factR m))) := by ring
  rw [hdist, hsign1, hsign2, hsign3]
  have hp1 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hp2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hp3 : ((2 * m + 8 : ℕ) : ℝ) ≠ 0 := by positivity
  have hp4 : ((2 * m + 7 : ℕ) : ℝ) ≠ 0 := by positivity
  have hp5 : ((2 * m + 6 : ℕ) : ℝ) ≠ 0 := by positivity
  have hp6 : ((2 * m + 5 : ℕ) : ℝ) ≠ 0 := by positivity
  have hp7 : ((2 * m + 4 : ℕ) : ℝ) ≠ 0 := by positivity
  have hp8 : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  have hp9 : 2 * ((m : ℝ) + 5) - 7 ≠ 0 := by linarith
  have hp10 : 2 * ((m : ℝ) + 5) - 3 ≠ 0 := by linarith
  field_simp
  ring

/-- Appendix A (line 491): `F^{(6)}_{33} = -1/2` at `n = 6`. -/
theorem recouplingF_6_3 :
    recouplingF 6 6 ⟨3, by omega⟩ ⟨3, by omega⟩ = -1 / 2 := by
  rw [recouplingF_diag_eq]
  norm_num [triDeltaSq, TriAdmissible, racahSum, Finset.sum_Icc_succ_top, racahTerm, factR, Nat.factorial]

/-- Appendix A (line 494): `F^{(6)}_{66} = 1/7` at `n = 6`. -/
theorem recouplingF_6_6 :
    recouplingF 6 6 ⟨6, by omega⟩ ⟨6, by omega⟩ = 1 / 7 := by
  rw [recouplingF_kk 6 6 le_rfl, tVal_n 6]
  norm_num

/-- Line 409: `(F^{(6)}_{36})^2 = 1/7` at `n = 6`. -/
theorem recouplingF_6_36_sq :
    (recouplingF 6 6 ⟨3, by omega⟩ ⟨6, by omega⟩) ^ 2 = 1 / 7 := by
  rw [recouplingF_last_col_formula 6 6 le_rfl ⟨3, by omega⟩]
  dsimp only
  have hsq :
      ((-1 : ℝ) ^ 3 * Real.sqrt (((2 * (6 - 3) + 1 : ℕ) : ℝ) * ((2 * (6 - 6) + 1 : ℕ) : ℝ)) *
        triDelta 6 6 6 * triDelta 6 6 0 * triDelta 6 6 0 * triDelta 6 6 6 *
        (factR (3 * 6 - 6 - 3 + 1) / (factR (6 - 6) * factR (6 - 3) * factR (6 - 3) * factR 3 * factR (6 - 6)))) ^ 2 =
      ((2 * (6 - 3) + 1 : ℕ) : ℝ) * ((2 * (6 - 6) + 1 : ℕ) : ℝ) *
        (triDeltaSq 6 6 6) ^ 2 * (triDeltaSq 6 6 0) ^ 2 *
        (factR 10 / (factR 0 * factR 3 * factR 3 * factR 3 * factR 0)) ^ 2 := by
    have h1 : (Real.sqrt (((2 * (6 - 3) + 1 : ℕ) : ℝ) * ((2 * (6 - 6) + 1 : ℕ) : ℝ))) ^ 2 =
        ((2 * (6 - 3) + 1 : ℕ) : ℝ) * ((2 * (6 - 6) + 1 : ℕ) : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h2 := triDelta_sq 6 6 6
    have h3 := triDelta_sq 6 6 0
    calc
      _ = ((-1 : ℝ) ^ 3) ^ 2 *
          (Real.sqrt (((2 * (6 - 3) + 1 : ℕ) : ℝ) * ((2 * (6 - 6) + 1 : ℕ) : ℝ))) ^ 2 *
          ((triDelta 6 6 6) ^ 2) ^ 2 * ((triDelta 6 6 0) ^ 2) ^ 2 *
          (factR 10 / (factR 0 * factR 3 * factR 3 * factR 3 * factR 0)) ^ 2 := by ring
      _ = _ := by rw [h1, h2, h3]; norm_num
  rw [hsq]
  norm_num [triDeltaSq, TriAdmissible, factR, Nat.factorial]

/-- Appendix A (line 494): For the `n = 4, J = 1` lower block (`S = 2, J = 1`),
the diagonal recoupling entries `(-1)^7 (2j+1) {2 2 j; 2 1 j}` for `j = 3, 2, 1`
are `1/5, 1/2, 3/10`. -/
def recouplingF_n4_J1_diag (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ 7 * ((2 * j + 1 : ℕ) : ℝ) * wigner6j 4 4 (2 * j) 4 2 (2 * j)

theorem recouplingF_n4_J1_diag_3 : recouplingF_n4_J1_diag 3 = 1 / 5 := by
  unfold recouplingF_n4_J1_diag
  rw [wigner6j_diag_eq]
  norm_num [triDeltaSq, TriAdmissible, racahSum, Finset.sum_Icc_succ_top, racahTerm, factR, Nat.factorial]

theorem recouplingF_n4_J1_diag_2 : recouplingF_n4_J1_diag 2 = 1 / 2 := by
  unfold recouplingF_n4_J1_diag
  rw [wigner6j_diag_eq]
  norm_num [triDeltaSq, TriAdmissible, racahSum, Finset.sum_Icc_succ_top, racahTerm, factR, Nat.factorial]

theorem recouplingF_n4_J1_diag_1 : recouplingF_n4_J1_diag 1 = 3 / 10 := by
  unfold recouplingF_n4_J1_diag
  rw [wigner6j_diag_eq]
  norm_num [triDeltaSq, TriAdmissible, racahSum, Finset.sum_Icc_succ_top, racahTerm, factR, Nat.factorial]

end AllSpin
