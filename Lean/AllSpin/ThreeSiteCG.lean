import AllSpin.Basic
import AllSpin.Racah
import AllSpin.RacahRecurrence
import AllSpin.SU2Rep
import AllSpin.TwoSiteCG
import AllSpin.OrbitBridge
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Concrete Three-Site `SU(2)` Recoupling Bridge (`R01`)

This module constructs the concrete three-site spin-`S` (`n = 2S`) highest-weight multiplicity
space `H_{n, d} = ker(S3p) ∩ ker(S3z - (3n/2 - d))` inside `V_S^{\otimes 3} = Site3 n → ℂ`
for every `0 ≤ d ≤ n`:
- Left-coupled orthonormal basis `e3L n d i` (`i : Fin (d + 1)`) and right-coupled orthonormal
  basis `e3R n d l = reverse3 n *ᵥ e3L n d l`.
- Exact real symmetric involutive physical recoupling matrix
  `F_phys n d i l := (-1)^d * Re ⟨e3L n d i, e3R n d l⟩`.
- Proofs of:
  1. `F_phys_symm` (`(F_phys n d)ᵀ = F_phys n d`) and `F_phys_sq` (`F_phys n d * F_phys n d = 1`),
  2. `F_phys_cycle` (`parityDiag d * (F_phys * parityDiag d * F_phys) * parityDiag d = (-1)^d • F_phys`),
  3. `F_phys_eq_recouplingF` (`F_phys n d = Matrix.of (recouplingF n d)` via the exact tridiagonal
     representation of `embed23 (casimir2 n)` and `RacahRecurrence.tridiag_symm_eq`),
  4. `physicalRC_to_blockRC` (projecting `PhysicalRC n h` on `Site3 n` directly onto
     `BlockRC (Matrix.of (recouplingF n d))` for every `0 ≤ d ≤ n`).
-/

noncomputable section

namespace AllSpin

open Matrix BigOperators Finset

/-! ### 1. Upper-Index Chu-Vandermonde Identity & `hwVec` Norm -/

/-- Hockey-stick identity: `∑_{a=0}^i C(q + a, q) = C(q + i + 1, q + 1)`. -/
lemma sum_choose_hockey (q i : ℕ) :
    ∑ a ∈ Finset.range (i + 1), Nat.choose (q + a) q = Nat.choose (q + i + 1) (q + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.choose_succ_succ (q + i + 1) q
    have h1 : q + (i + 1) + 1 = q + i + 1 + 1 := by omega
    have h2 : q + (i + 1) = q + i + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (q + i + 1) q, add_comm]

/-- Upper-index Chu-Vandermonde identity:
`∑_{a=0}^i C(p + i - a, p) * C(q + a, q) = C(p + q + i + 1, p + q + 1)`. -/
lemma sum_choose_upper (p q i : ℕ) :
    ∑ a ∈ Finset.range (i + 1), Nat.choose (p + i - a) p * Nat.choose (q + a) q =
      Nat.choose (p + q + i + 1) (p + q + 1) := by
  induction p generalizing i with
  | zero =>
    simp only [zero_add, Nat.choose_zero_right, one_mul]
    exact sum_choose_hockey q i
  | succ p ihp =>
    induction i with
    | zero => simp
    | succ i ihi =>
      rw [Finset.sum_range_succ]
      have hlast : Nat.choose (p + 1 + (i + 1) - (i + 1)) (p + 1) = 1 := by
        rw [show p + 1 + (i + 1) - (i + 1) = p + 1 by omega, Nat.choose_self]
      have hsplit :
          ∑ a ∈ Finset.range (i + 1),
            Nat.choose (p + 1 + (i + 1) - a) (p + 1) * Nat.choose (q + a) q =
          (∑ a ∈ Finset.range (i + 1),
            Nat.choose (p + (i + 1) - a) p * Nat.choose (q + a) q) +
          (∑ a ∈ Finset.range (i + 1),
            Nat.choose (p + 1 + i - a) (p + 1) * Nat.choose (q + a) q) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mem_range] at ha
        have hstep : Nat.choose (p + 1 + (i + 1) - a) (p + 1) =
            Nat.choose (p + (i + 1) - a) p + Nat.choose (p + 1 + i - a) (p + 1) := by
          have e1 : p + 1 + (i + 1) - a = (p + 1 + i - a) + 1 := by omega
          have e2 : p + (i + 1) - a = p + 1 + i - a := by omega
          rw [e1, e2, Nat.choose_succ_succ]
        rw [hstep, add_mul]
      rw [hsplit, hlast, one_mul, ihi]
      have hp_full := ihp (i + 1)
      rw [Finset.sum_range_succ] at hp_full
      have hplast : Nat.choose (p + (i + 1) - (i + 1)) p = 1 := by
        rw [show p + (i + 1) - (i + 1) = p by omega, Nat.choose_self]
      rw [hplast, one_mul] at hp_full
      have hgoal :
          (∑ a ∈ Finset.range (i + 1), Nat.choose (p + (i + 1) - a) p * Nat.choose (q + a) q) +
          Nat.choose (p + 1 + q + i + 1) (p + 1 + q + 1) + Nat.choose (q + (i + 1)) q =
          Nat.choose (p + q + (i + 1) + 1) (p + q + 1) +
          Nat.choose (p + 1 + q + i + 1) (p + 1 + q + 1) := by omega
      rw [hgoal]
      have hcc := Nat.choose_succ_succ (p + q + i + 2) (p + q + 1)
      have e1 : p + q + (i + 1) + 1 = p + q + i + 2 := by omega
      have e2 : p + 1 + q + i + 1 = p + q + i + 2 := by omega
      have e3 : p + 1 + q + (i + 1) + 1 = (p + q + i + 2) + 1 := by omega
      have e4 : p + 1 + q + 1 = (p + q + 1) + 1 := by omega
      rw [e1, e2, e3, e4, hcc]

/-- Exact real-valuedness of `hwVec n i`. -/
lemma hwVec_star (n i : ℕ) (p : Site2 n) : star (hwVec n i p) = hwVec n i p := by
  unfold hwVec
  split_ifs <;> simp

/-- Exact squared norm of `TwoSiteCG.hwVec n i`:
`‖hwVec n i‖² = (2n - i + 1)! (n - i)!² / (i! (2n - 2i + 1)!)`. -/
def hwVecNormSq (n i : ℕ) : ℝ :=
  factR (2 * n - i + 1) * (factR (n - i)) ^ 2 / (factR i * factR (2 * n - 2 * i + 1))

lemma hwVecNormSq_pos {n i : ℕ} (hi : i ≤ n) : 0 < hwVecNormSq n i := by
  unfold hwVecNormSq
  have h1 := factR_pos (2 * n - i + 1)
  have h2 := factR_pos (n - i)
  have h3 := factR_pos i
  have h4 := factR_pos (2 * n - 2 * i + 1)
  positivity

lemma hwVec_dot_self (n i : ℕ) (hi : i ≤ n) :
    star (hwVec n i) ⬝ᵥ hwVec n i = (hwVecNormSq n i : ℂ) := by
  have hre : star (hwVec n i) ⬝ᵥ hwVec n i =
      ((∑ a ∈ Finset.range (i + 1),
          (factR (n - a) * factR (n - (i - a))) / (factR a * factR (i - a)) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, hwVec_star, Fintype.sum_prod_type]
    have hinner : ∀ a : Fin (n + 1),
        ∑ b : Fin (n + 1), hwVec n i (a, b) * hwVec n i (a, b) =
        if a.val ≤ i then
          (((factR (n - a.val) * factR (n - (i - a.val))) /
            (factR a.val * factR (i - a.val)) : ℝ) : ℂ)
        else 0 := by
      intro a
      by_cases ha : a.val ≤ i
      · simp only [ha, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨i - a.val, by omega⟩]
        · unfold hwVec
          have hadd : a.val + (i - a.val) = i := by omega
          simp only [hadd, ↓reduceIte]
          have hnn : 0 ≤ (factR (n - a.val) * factR (n - (i - a.val))) /
              (factR a.val * factR (i - a.val)) := by
            have := factR_pos (n - a.val); have := factR_pos (n - (i - a.val))
            have := factR_pos a.val; have := factR_pos (i - a.val); positivity
          have hsq : ((-1 : ℂ) ^ a.val) * ((-1 : ℂ) ^ a.val) = 1 := by
            rw [← mul_pow]; norm_num
          calc ((-1 : ℂ) ^ a.val * (Real.sqrt _ : ℂ)) * ((-1 : ℂ) ^ a.val * (Real.sqrt _ : ℂ))
              = (((-1 : ℂ) ^ a.val) * ((-1 : ℂ) ^ a.val)) *
                ((Real.sqrt _ * Real.sqrt _ : ℝ) : ℂ) := by push_cast; ring
            _ = (((factR (n - a.val) * factR (n - (i - a.val))) /
                  (factR a.val * factR (i - a.val)) : ℝ) : ℂ) := by
                rw [hsq, one_mul]; unfold factR at hnn ⊢; rw [Real.mul_self_sqrt hnn]
        · intro b _ hb
          unfold hwVec
          have hne : a.val + b.val ≠ i := fun h => hb (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [ha, ↓reduceIte]
        apply Finset.sum_eq_zero; intro b _
        unfold hwVec
        have hne : a.val + b.val ≠ i := by omega
        simp [hne]
    simp_rw [hinner]
    push_cast
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij' (fun a => if h : a ≤ n then ⟨a, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.succ_pos n⟩)
      (fun a => a.val) ?_ ?_ ?_ ?_ ?_
    · intro a ha; rw [Finset.mem_range] at ha
      have han : a ≤ n := by omega
      simp [han]; omega
    · intro a ha; simp at ha; rw [Finset.mem_range]; omega
    · intro a ha; rw [Finset.mem_range] at ha
      have han : a ≤ n := by omega
      simp [han]
    · intro a _; simp [Nat.le_of_lt_succ a.isLt]
    · intro a ha; rw [Finset.mem_range] at ha
      have han : a ≤ n := by omega
      simp [han]
  rw [hre]
  congr 1
  -- Evaluate the real sum via `sum_choose_upper (n - i) (n - i) i`!
  have hchu := congrArg (fun m : ℕ => (m : ℝ)) (sum_choose_upper (n - i) (n - i) i)
  push_cast at hchu
  have hterm : ∀ a ∈ Finset.range (i + 1),
      (factR (n - a) * factR (n - (i - a))) / (factR a * factR (i - a)) =
      (factR (n - i)) ^ 2 *
        ((Nat.choose ((n - i) + i - a) (n - i) : ℝ) * (Nat.choose ((n - i) + a) (n - i) : ℝ)) := by
    intro a ha
    rw [Finset.mem_range] at ha
    have h1 : (Nat.choose ((n - i) + i - a) (n - i) : ℝ) =
        factR (n - a) / (factR (n - i) * factR (i - a)) := by
      have e1 : (n - i) + i - a = n - a := by omega
      have e2 : n - a - (n - i) = i - a := by omega
      rw [e1, Nat.cast_choose ℝ (show n - i ≤ n - a by omega), e2]; rfl
    have h2 : (Nat.choose ((n - i) + a) (n - i) : ℝ) =
        factR (n - (i - a)) / (factR (n - i) * factR a) := by
      have e1 : (n - i) + a = n - (i - a) := by omega
      have e2 : n - (i - a) - (n - i) = a := by omega
      rw [e1, Nat.cast_choose ℝ (show n - i ≤ n - (i - a) by omega), e2]; rfl
    rw [h1, h2]
    have hf1 := factR_ne_zero (n - i)
    have hf2 := factR_ne_zero a
    have hf3 := factR_ne_zero (i - a)
    field_simp [hf1, hf2, hf3]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hchu]
  have hrhs : (Nat.choose ((n - i) + (n - i) + i + 1) ((n - i) + (n - i) + 1) : ℝ) =
      factR (2 * n - i + 1) / (factR (2 * n - 2 * i + 1) * factR i) := by
    have e1 : (n - i) + (n - i) + i + 1 = 2 * n - i + 1 := by omega
    have e2 : (n - i) + (n - i) + 1 = 2 * n - 2 * i + 1 := by omega
    have e3 : (2 * n - i + 1) - (2 * n - 2 * i + 1) = i := by omega
    rw [e1, e2, Nat.cast_choose ℝ (show 2 * n - 2 * i + 1 ≤ 2 * n - i + 1 by omega), e3]; rfl
  rw [hrhs]; unfold hwVecNormSq; ring

/-- Normalized real-valued two-site highest-weight vector `e2hw n i`. -/
def e2hw (n i : ℕ) : Site2 n → ℂ :=
  ((Real.sqrt (hwVecNormSq n i))⁻¹ : ℝ) • hwVec n i

lemma e2hw_star (n i : ℕ) (p : Site2 n) : star (e2hw n i p) = e2hw n i p := by
  simp only [e2hw, Pi.smul_apply, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.star_def, hwVec_star]

lemma e2hw_dot_self (n i : ℕ) (hi : i ≤ n) : star (e2hw n i) ⬝ᵥ e2hw n i = 1 := by
  have hpos := hwVecNormSq_pos hi
  have hsq : Real.sqrt (hwVecNormSq n i) * Real.sqrt (hwVecNormSq n i) = hwVecNormSq n i :=
    Real.mul_self_sqrt (le_of_lt hpos)
  have hne : (hwVecNormSq n i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  calc star (e2hw n i) ⬝ᵥ e2hw n i
      = (((Real.sqrt (hwVecNormSq n i))⁻¹ * (Real.sqrt (hwVecNormSq n i))⁻¹ : ℝ) : ℂ) *
        (star (hwVec n i) ⬝ᵥ hwVec n i) := by
          simp only [e2hw, dotProduct, Pi.star_apply, Pi.smul_apply, Complex.real_smul,
            star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _; push_cast; ring
    _ = (((hwVecNormSq n i)⁻¹ : ℝ) : ℂ) * (hwVecNormSq n i : ℂ) := by
          rw [hwVec_dot_self n i hi, ← mul_inv, hsq]
    _ = 1 := by rw [Complex.ofReal_inv, inv_mul_cancel₀ hne]

/-- Exact squared norm of `(S2m n)^r *ᵥ e2hw n i` for `r ≤ 2 * (n - i)`. -/
lemma S2m_pow_e2hw_dot_self (n i r : ℕ) (hi : i ≤ n) (hr : r ≤ 2 * (n - i)) :
    star (((S2m n) ^ r) *ᵥ e2hw n i) ⬝ᵥ (((S2m n) ^ r) *ᵥ e2hw n i) =
      ((factR r * factR (2 * (n - i)) / factR (2 * (n - i) - r) : ℝ) : ℂ) := by
  induction r with
  | zero =>
    simp only [pow_zero, one_mulVec, factR_zero, one_mul, Nat.sub_zero,
      div_self (factR_ne_zero _), Complex.ofReal_one]
    exact e2hw_dot_self n i hi
  | succ r ih =>
    have hstep :
        star (((S2m n) ^ (r + 1)) *ᵥ e2hw n i) ⬝ᵥ (((S2m n) ^ (r + 1)) *ᵥ e2hw n i) =
        star (((S2m n) ^ r) *ᵥ e2hw n i) ⬝ᵥ (S2p n *ᵥ (((S2m n) ^ (r + 1)) *ᵥ e2hw n i)) := by
      have hpow : (S2m n) ^ (r + 1) = S2m n * (S2m n) ^ r := pow_succ' _ _
      rw [hpow, ← mulVec_mulVec]
      -- ⟨S2m v, w⟩ = ⟨v, S2p w⟩ since (S2m n)ᴴ = S2p n
      have hadj : ∀ (v w : Site2 n → ℂ),
          star (S2m n *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (S2p n *ᵥ w) := by
        intro v w
        simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        have hba : star (S2m n b a) = S2p n a b := by
          have := congrFun (congrFun (S2m_conjTranspose n) a) b
          simpa [conjTranspose_apply] using this
        rw [hba]; ring
      rw [hadj]
    have hSp : S2p n *ᵥ (((S2m n) ^ (r + 1)) *ᵥ e2hw n i) =
        ((((r + 1 : ℕ) : ℂ) * ((2 * (n - i) - r : ℕ) : ℂ))) • (((S2m n) ^ r) *ᵥ e2hw n i) := by
      have h := S2p_mulVec_S2m_pow_hw n i r hi
      simp only [e2hw, mulVec_smul]
      rw [h, smul_comm]
      congr 1
      have hcast : (((r + 1 : ℕ) : ℂ) * (2 * ((n : ℂ) - (i : ℂ)) - (r : ℂ))) =
          (((r + 1 : ℕ) : ℂ) * ((2 * (n - i) - r : ℕ) : ℂ)) := by
        congr 1
        rw [Nat.cast_sub (show r ≤ 2 * (n - i) by omega), Nat.cast_mul, Nat.cast_sub hi]
        push_cast; ring
      simpa using hcast
    rw [hstep, hSp, dotProduct_smul, ih (by omega)]
    rw [smul_eq_mul]
    have hfac1 : factR (r + 1) = ((r + 1 : ℕ) : ℝ) * factR r := factR_succ r
    have hfac2 : factR (2 * (n - i) - r) =
        ((2 * (n - i) - r : ℕ) : ℝ) * factR (2 * (n - i) - (r + 1)) := by
      have e : 2 * (n - i) - (r + 1) + 1 = 2 * (n - i) - r := by omega
      rw [← e, factR_succ, e]
    have hf1 := factR_ne_zero (2 * (n - i) - (r + 1))
    have hf2 : ((2 * (n - i) - r : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show 2 * (n - i) - r ≠ 0 by omega)
    have hreal :
        (((r + 1 : ℕ) : ℝ) * ((2 * (n - i) - r : ℕ) : ℝ)) *
          (factR r * factR (2 * (n - i)) / factR (2 * (n - i) - r)) =
        factR (r + 1) * factR (2 * (n - i)) / factR (2 * (n - i) - (r + 1)) := by
      rw [hfac1, hfac2]; field_simp [hf1, hf2]
    exact_mod_cast hreal

/-! ### 2. Three-Site Spin Operators & Spatial Reversal `reverse3` -/

/-- Operator acting on site 3 of `V_S^{\otimes 3}`. -/
def op3 (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Site3 n) (Site3 n) ℂ :=
  Matrix.of fun p q =>
    (if p.1 = q.1 ∧ p.2.1 = q.2.1 then 1 else 0) * A p.2.2 q.2.2

/-- Total `S_3^z = S_1^z + S_2^z + S_3^z`. -/
def S3z (n : ℕ) : Matrix (Site3 n) (Site3 n) ℂ :=
  embed12 n (S2z n) + op3 n (SzMat n)

/-- Total `S_3^+ = S_1^+ + S_2^+ + S_3^+`. -/
def S3p (n : ℕ) : Matrix (Site3 n) (Site3 n) ℂ :=
  embed12 n (S2p n) + op3 n (SpMat n)

/-- Total `S_3^- = S_1^- + S_2^- + S_3^-`. -/
def S3m (n : ℕ) : Matrix (Site3 n) (Site3 n) ℂ :=
  embed12 n (S2m n) + op3 n (SmMat n)

/-- Spatial reversal `reverse3 : (a, b, c) ↦ (c, b, a)` on `V_S^{\otimes 3}`. -/
def reverse3 (n : ℕ) : Matrix (Site3 n) (Site3 n) ℂ :=
  Matrix.of fun p q => if p.1 = q.2.2 ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.1 then 1 else 0

lemma reverse3_mulVec (n : ℕ) (v : Site3 n → ℂ) (a b c : Fin (n + 1)) :
    (reverse3 n *ᵥ v) (a, b, c) = v (c, b, a) := by
  simp only [mulVec, dotProduct, reverse3, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro c' _ hc'; simp [hc', Ne.symm hc']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha'; simp [Ne.symm ha']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma reverse3_sq (n : ℕ) : reverse3 n * reverse3 n = 1 := by
  ext p q
  rcases p with ⟨a, b, c⟩; rcases q with ⟨a', b', c'⟩
  simp only [mul_apply, reverse3, Matrix.of_apply, one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp [Prod.mk.injEq, and_assoc, and_comm]
      · intro k _ hk; simp [hk, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [hk, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma reverse3_conjTranspose (n : ℕ) : (reverse3 n)ᴴ = reverse3 n := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [conjTranspose_apply, reverse3, Matrix.of_apply]
  by_cases h : a = c' ∧ b = b' ∧ c = a'
  · rcases h with ⟨rfl, rfl, rfl⟩; simp
  · have h' : ¬(a' = c ∧ b' = b ∧ c' = a) := by tauto
    simp [h, h']

lemma reverse3_mul_apply (n : ℕ) (M : Matrix (Site3 n) (Site3 n) ℂ)
    (a b c a' b' c' : Fin (n + 1)) :
    (reverse3 n * M) (a, b, c) (a', b', c') = M (c, b, a) (a', b', c') := by
  simp only [mul_apply, reverse3, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hk; simp [hk, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [hk, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk; simp [hk, Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_reverse3_apply (n : ℕ) (M : Matrix (Site3 n) (Site3 n) ℂ)
    (a b c a' b' c' : Fin (n + 1)) :
    (M * reverse3 n) (a, b, c) (a', b', c') = M (a, b, c) (c', b', a') := by
  simp only [mul_apply, reverse3, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c']
  · rw [Finset.sum_eq_single b']
    · rw [Finset.sum_eq_single a']
      · simp
      · intro k _ hk; simp [hk, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [hk, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk; simp [hk, Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma reverse3_mul_embed12_mul_reverse3 (n : ℕ) (A : Matrix (Site2 n) (Site2 n) ℂ)
    (hswap : comm (swapOp n) A = 0) :
    reverse3 n * embed12 n A * reverse3 n = embed23 n A := by
  have hA_swap : ∀ a b a' b', A (b, a) (b', a') = A (a, b) (a', b') := by
    intro a b a' b'
    have h1 : (swapOp n * A) (a, b) (b', a') = (A * swapOp n) (a, b) (b', a') :=
      sub_eq_zero.mp (congrFun (congrFun hswap (a, b)) (b', a'))
    simp only [mul_apply, swapOp, Matrix.of_apply, Fintype.sum_prod_type] at h1
    rw [Finset.sum_eq_single b] at h1
    · rw [Finset.sum_eq_single a] at h1
      · simp only [↓reduceIte, one_mul] at h1
        rw [Finset.sum_eq_single a'] at h1
        · rw [Finset.sum_eq_single b'] at h1
          · simpa using h1
          · intro k _ hk; simp [hk, Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk; simp [hk, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hk, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [hk, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  rw [mul_reverse3_apply, reverse3_mul_apply]
  simp only [embed12, embed23, Matrix.of_apply]
  by_cases ha : a = a'
  · subst ha; simp [hA_swap b c b' c']
  · simp [ha]

lemma swap12_mul_swap23_mul_swap12 (n : ℕ) :
    embed12 n (swapOp n) * embed23 n (swapOp n) * embed12 n (swapOp n) = reverse3 n := by
  apply Matrix.ext_of_mulVec_single
  intro ⟨a', b', c'⟩
  ext ⟨a, b, c⟩
  simp only [← mulVec_mulVec, reverse3_mulVec]
  have h12 : ∀ (v : Site3 n → ℂ) (x y z : Fin (n + 1)),
      (embed12 n (swapOp n) *ᵥ v) (x, y, z) = v (y, x, z) := by
    intro v x y z
    simp only [mulVec, dotProduct, embed12, swapOp, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single z]
        · simp
        · intro k _ hk; simp [hk, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hk, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [hk, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h23 : ∀ (v : Site3 n → ℂ) (x y z : Fin (n + 1)),
      (embed23 n (swapOp n) *ᵥ v) (x, y, z) = v (x, z, y) := by
    intro v x y z
    simp only [mulVec, dotProduct, embed23, swapOp, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro k _ hk; simp [hk, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hk, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [hk, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h12, h23, h12]

lemma reverse3_mul_S3p (n : ℕ) : reverse3 n * S3p n = S3p n * reverse3 n := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  rw [reverse3_mul_apply, mul_reverse3_apply]
  simp only [S3p, embed12, op3, S2p, kron, Matrix.add_apply, Matrix.of_apply, one_apply]
  by_cases h1 : c = a' <;> by_cases h2 : b = b' <;> by_cases h3 : a = c' <;>
    simp [h1, h2, h3] <;> ring

lemma reverse3_mul_S3z (n : ℕ) : reverse3 n * S3z n = S3z n * reverse3 n := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  rw [reverse3_mul_apply, mul_reverse3_apply]
  simp only [S3z, embed12, op3, S2z, kron, SzMat, diagonal_apply, Matrix.add_apply,
    Matrix.of_apply, one_apply]
  by_cases h1 : c = a' <;> by_cases h2 : b = b' <;> by_cases h3 : a = c' <;>
    simp [h1, h2, h3] <;> ring

/-! ### 3. Concrete Left-Coupled 3-Site Highest-Weight Basis `v3L`, `e3L`, `e3R` -/

/-- Exact real Clebsch-Gordan coefficient `c_r` in `v3L n d i = ∑_r c_r ((S2m)^r e2hw_i) ⊗ |d-i-r⟩`. -/
def coeff3L (n d i r : ℕ) : ℝ :=
  (-1 : ℝ) ^ r *
    Real.sqrt ((factR (d - i) * factR (n - (d - i) + r)) /
               (factR (d - i - r) * factR (n - (d - i)))) /
    (factR r * factR (2 * (n - i)) / factR (2 * (n - i) - r))

lemma coeff3L_zero (n d i : ℕ) : coeff3L n d i 0 = 1 := by
  unfold coeff3L
  simp only [pow_zero, one_mul, add_zero, Nat.sub_zero, factR_zero,
    div_self (mul_ne_zero (factR_ne_zero _) (factR_ne_zero _)), Real.sqrt_one,
    div_self (factR_ne_zero _), div_one]

/-- Exact squared norm of `v3L n d i`: `(3n - d - i + 1)! (2n - d - i)! / ((3n - 2d + 1)! (2n - 2i)!)`. -/
def v3LNormSq (n d i : ℕ) : ℝ :=
  factR (3 * n - d - i + 1) * factR (2 * n - d - i) /
    (factR (3 * n - 2 * d + 1) * factR (2 * (n - i)))

lemma v3LNormSq_pos {n d i : ℕ} : 0 < v3LNormSq n d i := by
  unfold v3LNormSq
  have := factR_pos (3 * n - d - i + 1)
  have := factR_pos (2 * n - d - i)
  have := factR_pos (3 * n - 2 * d + 1)
  have := factR_pos (2 * (n - i))
  positivity

/-- Unnormalized left-coupled highest-weight vector `v3L n d i ∈ V_S^{\otimes 3}` (`i ≤ d ≤ n`). -/
def v3L (n d i : ℕ) : Site3 n → ℂ := fun p =>
  if p.2.2.val ≤ d - i then
    (coeff3L n d i (d - i - p.2.2.val) : ℂ) *
      (((S2m n) ^ (d - i - p.2.2.val)) *ᵥ e2hw n i) (p.1, p.2.1)
  else 0

/-- Normalized left-coupled orthonormal basis vector `e3L n d i ∈ V_S^{\otimes 3}`. -/
def e3L (n d i : ℕ) : Site3 n → ℂ :=
  ((Real.sqrt (v3LNormSq n d i))⁻¹ : ℝ) • v3L n d i

/-- Normalized right-coupled orthonormal basis vector `e3R n d l = reverse3 *ᵥ e3L n d l`. -/
def e3R (n d l : ℕ) : Site3 n → ℂ :=
  reverse3 n *ᵥ e3L n d l

/-- Helper: `S2m n` has real entries, so `((S2m n)^r *ᵥ e2hw n i)` is real-valued. -/
lemma S2m_star_apply (n : ℕ) (p q : Site2 n) : star (S2m n p q) = S2m n p q := by
  simp only [S2m, kron, SmMat, SpMat, transpose_apply, Matrix.add_apply, Matrix.of_apply, one_apply]
  split_ifs <;> simp

lemma S2m_pow_e2hw_star (n i r : ℕ) (p : Site2 n) :
    star ((((S2m n) ^ r) *ᵥ e2hw n i) p) = (((S2m n) ^ r) *ᵥ e2hw n i) p := by
  induction r generalizing p with
  | zero => simp [e2hw_star]
  | succ r ih =>
    rw [pow_succ', ← mulVec_mulVec]
    change star (∑ q : Site2 n, S2m n p q * ((S2m n ^ r) *ᵥ e2hw n i) q) = _
    rw [star_sum]
    apply Finset.sum_congr rfl; intro q _
    rw [star_mul', S2m_star_apply, ih]

lemma v3L_star (n d i : ℕ) (p : Site3 n) : star (v3L n d i p) = v3L n d i p := by
  unfold v3L
  split_ifs
  · simp [S2m_pow_e2hw_star]
  · simp

lemma e3L_star (n d i : ℕ) (p : Site3 n) : star (e3L n d i p) = e3L n d i p := by
  simp only [e3L, Pi.smul_apply, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.star_def, v3L_star]

lemma e3R_star (n d l : ℕ) (p : Site3 n) : star (e3R n d l p) = e3R n d l p := by
  rcases p with ⟨a, b, c⟩
  simp only [e3R, reverse3_mulVec, e3L_star]

/-- Action of `embed12 A` on `v3L n d i` acts fiberwise on `(a, b)`. -/
lemma embed12_mulVec_apply (n : ℕ) (A : Matrix (Site2 n) (Site2 n) ℂ) (v : Site3 n → ℂ)
    (a b c : Fin (n + 1)) :
    (embed12 n A *ᵥ v) (a, b, c) =
      (A *ᵥ (fun p : Site2 n => v (p.1, p.2, c))) (a, b) := by
  simp only [mulVec, dotProduct, embed12, Matrix.of_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.sum_eq_single c]
  · simp
  · intro z _ hz; simp [hz, Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `op3 A` on `v` acts fiberwise on `c`. -/
lemma op3_mulVec_apply (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (v : Site3 n → ℂ)
    (a b c : Fin (n + 1)) :
    (op3 n A *ᵥ v) (a, b, c) =
      ∑ c' : Fin (n + 1), A c c' * v (a, b, c') := by
  simp only [mulVec, dotProduct, op3, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `v3L n d i` is an eigenvector of `S3z n` with eigenvalue `3n/2 - d`. -/
lemma S3z_mulVec_v3L (n d i : ℕ) (hd : d ≤ n) (hi : i ≤ d) :
    S3z n *ᵥ v3L n d i = (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) • v3L n d i := by
  ext ⟨a, b, c⟩
  simp only [S3z, add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    embed12_mulVec_apply, op3_mulVec_apply]
  have hop3 : ∑ c' : Fin (n + 1), SzMat n c c' * v3L n d i (a, b, c') =
      (spinWeight n c : ℂ) * v3L n d i (a, b, c) := by
    rw [Finset.sum_eq_single c]
    · simp [SzMat, diagonal_apply]
    · intro c' _ hc'; simp [SzMat, diagonal_apply, Ne.symm hc']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hop3]
  by_cases hc : c.val ≤ d - i
  · have hslice : (fun p : Site2 n => v3L n d i (p.1, p.2, c)) =
        (coeff3L n d i (d - i - c.val) : ℂ) • (((S2m n) ^ (d - i - c.val)) *ᵥ e2hw n i) := by
      ext ⟨x, y⟩; dsimp only [v3L]; rw [if_pos hc]; rfl
    rw [hslice, mulVec_smul]
    have hS2z_e2 : S2z n *ᵥ e2hw n i = (((n - i : ℕ) : ℂ)) • e2hw n i := by
      dsimp only [e2hw]; rw [mulVec_smul, S2z_mulVec_hwVec n i (by omega), smul_comm]
    have hS2z_pow := S2z_mulVec_S2m_pow n (d - i - c.val) (e2hw n i) ((n - i : ℕ) : ℂ) hS2z_e2
    rw [hS2z_pow]
    simp only [Pi.smul_apply, smul_eq_mul, spinWeight]
    dsimp only [v3L]; rw [if_pos hc]
    have hni : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
    have hdic : ((d - i - c.val : ℕ) : ℝ) = (d : ℝ) - (i : ℝ) - (c.val : ℝ) := by
      rw [Nat.cast_sub hc, Nat.cast_sub hi]
    have hwt : (((n - i : ℕ) : ℂ) - ((d - i - c.val : ℕ) : ℂ)) +
        (((n : ℝ) / 2 - (c.val : ℝ) : ℝ) : ℂ) =
        (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) := by
      have : ((n - i : ℕ) : ℝ) - ((d - i - c.val : ℕ) : ℝ) + ((n : ℝ) / 2 - (c.val : ℝ)) =
          3 * (n : ℝ) / 2 - (d : ℝ) := by rw [hni, hdic]; ring
      exact_mod_cast this
    linear_combination (coeff3L n d i (d - i - c.val) : ℂ) *
      (((S2m n) ^ (d - i - c.val)) *ᵥ e2hw n i) (a, b) * hwt
  · have hv0 : ∀ x y, v3L n d i (x, y, c) = 0 := fun x y => if_neg hc
    have hslice : (fun p : Site2 n => v3L n d i (p.1, p.2, c)) = 0 := by
      ext ⟨x, y⟩; exact hv0 x y
    rw [hslice, mulVec_zero, Pi.zero_apply, hv0 a b, mul_zero, mul_zero, add_zero]

/-- `v3L n d i` is annihilated by `S3p n`. -/
lemma S3p_mulVec_v3L (n d i : ℕ) (hd : d ≤ n) (hi : i ≤ d) :
    S3p n *ᵥ v3L n d i = 0 := by
  ext ⟨a, b, c⟩
  simp only [S3p, add_mulVec, Pi.add_apply, Pi.zero_apply, embed12_mulVec_apply, op3_mulVec_apply]
  -- Evaluate site-3 raising operator term:
  have hterm3 : ∑ c' : Fin (n + 1), SpMat n c c' * v3L n d i (a, b, c') =
      if hc1 : c.val + 1 ≤ d - i then
        (Real.sqrt (((c.val : ℝ) + 1) * ((n : ℝ) - (c.val : ℝ))) : ℂ) *
          (coeff3L n d i (d - i - (c.val + 1)) : ℂ) *
          (((S2m n) ^ (d - i - (c.val + 1))) *ᵥ e2hw n i) (a, b)
      else 0 := by
    by_cases hcn : c.val < n
    · rw [Finset.sum_eq_single ⟨c.val + 1, by omega⟩]
      · simp only [SpMat, Matrix.of_apply, ↓reduceIte, v3L]
        by_cases hc1 : c.val + 1 ≤ d - i
        · simp [hc1, mul_assoc]
        · simp [hc1]
      · intro c' _ hc'
        have hne : c.val + 1 ≠ c'.val := fun h => hc' (Fin.ext h.symm)
        simp [SpMat, Matrix.of_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hnot : ¬(c.val + 1 ≤ d - i) := by omega
      simp only [hnot, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro c' _
      have hne : c.val + 1 ≠ c'.val := by omega
      simp [SpMat, Matrix.of_apply, hne]
  rw [hterm3]
  by_cases hc : c.val ≤ d - i
  · have hslice : (fun p : Site2 n => v3L n d i (p.1, p.2, c)) =
        (coeff3L n d i (d - i - c.val) : ℂ) • (((S2m n) ^ (d - i - c.val)) *ᵥ e2hw n i) := by
      ext ⟨x, y⟩; dsimp only [v3L]; rw [if_pos hc]; rfl
    rw [hslice, mulVec_smul]
    by_cases hc1 : c.val + 1 ≤ d - i
    · simp only [hc1, ↓reduceDIte]
      set r := d - i - (c.val + 1)
      have hr1 : d - i - c.val = r + 1 := by omega
      rw [hr1]
      have hSp : S2p n *ᵥ (((S2m n) ^ (r + 1)) *ᵥ e2hw n i) =
          (((r + 1 : ℕ) : ℂ) * ((2 * (n - i) - r : ℕ) : ℂ)) • (((S2m n) ^ r) *ᵥ e2hw n i) := by
        simp only [e2hw, mulVec_smul]
        rw [S2p_mulVec_S2m_pow_hw n i r (by omega), smul_comm]
        congr 1
        have hcast : (((r + 1 : ℕ) : ℂ) * (2 * ((n : ℂ) - (i : ℂ)) - (r : ℂ))) =
            (((r + 1 : ℕ) : ℂ) * ((2 * (n - i) - r : ℕ) : ℂ)) := by
          congr 1
          rw [Nat.cast_sub (show r ≤ 2 * (n - i) by omega), Nat.cast_mul, Nat.cast_sub (show i ≤ n by omega)]
          push_cast; ring
        simpa using hcast
      rw [hSp]
      simp only [Pi.smul_apply, smul_eq_mul]
      -- Show the real coefficient sum vanishes identically!
      have hcancel :
          coeff3L n d i (r + 1) * (((r + 1 : ℕ) : ℝ) * ((2 * (n - i) - r : ℕ) : ℝ)) +
          Real.sqrt (((c.val : ℝ) + 1) * ((n : ℝ) - (c.val : ℝ))) * coeff3L n d i r = 0 := by
        unfold coeff3L
        have he1 : d - i - r = c.val + 1 := by omega
        have he2 : d - i - (r + 1) = c.val := by omega
        have he3 : n - (d - i) + (r + 1) = n - c.val := by omega
        have he4 : n - (d - i) + r = n - c.val - 1 := by omega
        have he5 : 2 * (n - i) - (r + 1) + 1 = 2 * (n - i) - r := by omega
        have hs1 : factR (c.val + 1) = (((c.val : ℝ) + 1)) * factR c.val := by
          rw [factR_succ]; push_cast; ring
        have hs2 : factR (n - c.val) = ((n : ℝ) - (c.val : ℝ)) * factR (n - c.val - 1) := by
          have hsub : n - c.val - 1 + 1 = n - c.val := by omega
          conv_lhs => rw [← hsub]
          rw [factR_succ, hsub, Nat.cast_sub (by omega)]
        have hs3 : factR (r + 1) = ((r + 1 : ℕ) : ℝ) * factR r := factR_succ r
        have hs4 : factR (2 * (n - i) - r) =
            ((2 * (n - i) - r : ℕ) : ℝ) * factR (2 * (n - i) - (r + 1)) := by
          rw [← he5, factR_succ, he5]
        rw [he1, he2, he3, he4, pow_succ, hs1, hs2, hs3, hs4]
        have hpos_c1 : 0 < (c.val : ℝ) + 1 := by positivity
        have hpos_nc : 0 < (n : ℝ) - (c.val : ℝ) := by
          have : (c.val : ℝ) < (n : ℝ) := by exact_mod_cast (show c.val < n by omega)
          linarith
        have hsqrt_step :
            Real.sqrt ((factR (d - i) * (((n : ℝ) - (c.val : ℝ)) * factR (n - c.val - 1))) /
              (factR c.val * factR (n - (d - i)))) =
            Real.sqrt (((c.val : ℝ) + 1) * ((n : ℝ) - (c.val : ℝ))) *
            Real.sqrt ((factR (d - i) * factR (n - c.val - 1)) /
              ((((c.val : ℝ) + 1) * factR c.val) * factR (n - (d - i)))) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1
          have h1 : (c.val : ℝ) + 1 ≠ 0 := ne_of_gt hpos_c1
          have h2 := factR_ne_zero c.val
          have h3 := factR_ne_zero (n - (d - i))
          field_simp [h1, h2, h3]
        rw [hsqrt_step]
        have h1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((2 * (n - i) - r : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (show 2 * (n - i) - r ≠ 0 by omega)
        have h3 := factR_ne_zero r
        have h4 := factR_ne_zero (2 * (n - i))
        have h5 := factR_ne_zero (2 * (n - i) - (r + 1))
        field_simp [h1, h2, h3, h4, h5]
        ring
      have hcancelC :
          ((coeff3L n d i (r + 1) : ℂ) * (((r + 1 : ℕ) : ℂ) * ((2 * (n - i) - r : ℕ) : ℂ)) +
          (Real.sqrt (((c.val : ℝ) + 1) * ((n : ℝ) - (c.val : ℝ))) : ℂ) *
            (coeff3L n d i r : ℂ)) = 0 := by exact_mod_cast hcancel
      linear_combination (((S2m n) ^ r) *ᵥ e2hw n i) (a, b) * hcancelC
    · -- Case `c.val = d - i`: `r = 0`, so `S2p n *ᵥ e2hw n i = 0`!
      have hce : d - i - c.val = 0 := by omega
      simp only [hc1, ↓reduceDIte, hce, pow_zero, one_mulVec, add_zero]
      have hSp0 : S2p n *ᵥ e2hw n i = 0 := by
        simp only [e2hw, mulVec_smul, S2p_mulVec_hwVec n i (by omega), smul_zero]
      rw [hSp0]; simp
  · have hc1 : ¬(c.val + 1 ≤ d - i) := by omega
    have hslice : (fun p : Site2 n => v3L n d i (p.1, p.2, c)) = 0 := by
      ext ⟨x, y⟩; simp [v3L, hc]
    simp [hc1, hslice]

/-- Exact norm squared of `v3L n d i` equals `v3LNormSq n d i`. -/
lemma v3L_dot_self (n d i : ℕ) (hd : d ≤ n) (hi : i ≤ d) :
    star (v3L n d i) ⬝ᵥ v3L n d i = (v3LNormSq n d i : ℂ) := by
  set m := d - i
  have hsum_c : star (v3L n d i) ⬝ᵥ v3L n d i =
      ∑ r ∈ Finset.range (m + 1),
        (((coeff3L n d i r) ^ 2 : ℝ) : ℂ) *
          (star (((S2m n) ^ r) *ᵥ e2hw n i) ⬝ᵥ (((S2m n) ^ r) *ᵥ e2hw n i)) := by
    simp only [dotProduct, Pi.star_apply, v3L_star, Fintype.sum_prod_type]
    -- Reorder ∑ a, ∑ b, ∑ c to ∑ c, ∑ a, ∑ b
    have hreord :
        (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
          v3L n d i (a, b, c) * v3L n d i (a, b, c)) =
        ∑ c : Fin (n + 1), ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          v3L n d i (a, b, c) * v3L n d i (a, b, c) := by
      calc (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
              v3L n d i (a, b, c) * v3L n d i (a, b, c))
          = ∑ a : Fin (n + 1), ∑ c : Fin (n + 1), ∑ b : Fin (n + 1),
              v3L n d i (a, b, c) * v3L n d i (a, b, c) := by
            apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
        _ = ∑ c : Fin (n + 1), ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
              v3L n d i (a, b, c) * v3L n d i (a, b, c) := Finset.sum_comm
    rw [hreord]
    have hslice : ∀ c : Fin (n + 1),
        (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), v3L n d i (a, b, c) * v3L n d i (a, b, c)) =
        if c.val ≤ m then
          (((coeff3L n d i (m - c.val)) ^ 2 : ℝ) : ℂ) *
            (star (((S2m n) ^ (m - c.val)) *ᵥ e2hw n i) ⬝ᵥ (((S2m n) ^ (m - c.val)) *ᵥ e2hw n i))
        else 0 := by
      intro c
      by_cases hc : c.val ≤ m
      · simp only [hc, ↓reduceIte, dotProduct, Pi.star_apply, S2m_pow_e2hw_star, Fintype.sum_prod_type,
          Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        simp only [v3L, show c.val ≤ d - i from hc, ↓reduceIte, m]; push_cast; ring
      · simp only [hc, ↓reduceIte]
        apply Finset.sum_eq_zero; intro a _
        apply Finset.sum_eq_zero; intro b _
        simp only [v3L, show ¬(c.val ≤ d - i) from hc, ↓reduceIte, mul_zero]
    simp_rw [hslice]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij'
      (fun r => if h : m - r ≤ n then ⟨m - r, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.succ_pos n⟩)
      (fun c => m - c.val) ?_ ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_range] at hr
      have hmr : m - r ≤ n := by omega
      simp [hmr]
    · intro c hc; simp at hc; rw [Finset.mem_range]; omega
    · intro r hr; rw [Finset.mem_range] at hr
      have hmr : m - r ≤ n := by omega
      simp [hmr]; omega
    · intro c hc; simp at hc
      have hle : m - (m - c.val) ≤ n := by omega
      simp [hle]; exact Fin.ext (by dsimp; omega)
    · intro r hr; rw [Finset.mem_range] at hr
      have hmr : m - r ≤ n := by omega
      have hmr' : m - (m - r) = r := by omega
      simp only [hmr, ↓reduceDIte, Fin.val_mk, hmr', dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  rw [hsum_c]
  have hterm : ∀ r ∈ Finset.range (m + 1),
      (((coeff3L n d i r) ^ 2 : ℝ) : ℂ) *
        (star (((S2m n) ^ r) *ᵥ e2hw n i) ⬝ᵥ (((S2m n) ^ r) *ᵥ e2hw n i)) =
      ((factR m * factR (2 * (n - i) - m) / factR (2 * (n - i)) *
        ((Nat.choose ((2 * (n - i) - m) + m - r) (2 * (n - i) - m) : ℝ) *
         (Nat.choose ((n - m) + r) (n - m) : ℝ)) : ℝ) : ℂ) := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [S2m_pow_e2hw_dot_self n i r (by omega) (by omega)]
    rw [← Complex.ofReal_mul]
    congr 1
    unfold coeff3L
    have hnn : 0 ≤ (factR (d - i) * factR (n - (d - i) + r)) /
        (factR (d - i - r) * factR (n - (d - i))) := by
      have := factR_pos (d - i); have := factR_pos (n - (d - i) + r)
      have := factR_pos (d - i - r); have := factR_pos (n - (d - i)); positivity
    have hsq1 : ((-1 : ℝ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_pow, mul_pow, hsq1, one_mul, Real.sq_sqrt hnn]
    have hch1 : (Nat.choose ((2 * (n - i) - m) + m - r) (2 * (n - i) - m) : ℝ) =
        factR (2 * (n - i) - r) / (factR (2 * (n - i) - m) * factR (m - r)) := by
      have e1 : (2 * (n - i) - m) + m - r = 2 * (n - i) - r := by omega
      have e2 : 2 * (n - i) - r - (2 * (n - i) - m) = m - r := by omega
      rw [e1, Nat.cast_choose ℝ (show 2 * (n - i) - m ≤ 2 * (n - i) - r by omega), e2]; rfl
    have hch2 : (Nat.choose ((n - m) + r) (n - m) : ℝ) =
        factR (n - m + r) / (factR (n - m) * factR r) := by
      have e2 : (n - m) + r - (n - m) = r := by omega
      rw [Nat.cast_choose ℝ (show n - m ≤ n - m + r by omega), e2]; rfl
    rw [hch1, hch2]
    have hf1 := factR_ne_zero (m - r)
    have hf2 := factR_ne_zero (n - m)
    have hf3 := factR_ne_zero r
    have hf4 := factR_ne_zero (2 * (n - i))
    have hf5 := factR_ne_zero (2 * (n - i) - r)
    have hf6 := factR_ne_zero (2 * (n - i) - m)
    change _ = _
    generalize factR m = Fm, factR (n - m + r) = Fnmr, factR (m - r) = Fmr,
      factR (n - m) = Fnm, factR r = Fr, factR (2 * (n - i)) = F2ni,
      factR (2 * (n - i) - r) = F2nir, factR (2 * (n - i) - m) = F2nim at hf1 hf2 hf3 hf4 hf5 hf6 ⊢
    field_simp [hf1, hf2, hf3, hf4, hf5, hf6]
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum]
  congr 1
  rw [← Finset.mul_sum]
  have hchu := congrArg (fun k : ℕ => (k : ℝ)) (sum_choose_upper (2 * (n - i) - m) (n - m) m)
  push_cast at hchu
  rw [hchu]
  have hrhs :
      (Nat.choose ((2 * (n - i) - m) + (n - m) + m + 1) ((2 * (n - i) - m) + (n - m) + 1) : ℝ) =
      factR (3 * n - d - i + 1) / (factR (3 * n - 2 * d + 1) * factR m) := by
    have e1 : (2 * (n - i) - m) + (n - m) + m + 1 = 3 * n - d - i + 1 := by omega
    have e2 : (2 * (n - i) - m) + (n - m) + 1 = 3 * n - 2 * d + 1 := by omega
    have e3 : (3 * n - d - i + 1) - (3 * n - 2 * d + 1) = m := by omega
    rw [e1, e2, Nat.cast_choose ℝ (show 3 * n - 2 * d + 1 ≤ 3 * n - d - i + 1 by omega), e3]; rfl
  rw [hrhs]
  unfold v3LNormSq
  have e4 : 2 * (n - i) - m = 2 * n - d - i := by omega
  rw [e4]
  have hf1 := factR_ne_zero m
  have hf2 := factR_ne_zero (2 * (n - i))
  have hf3 := factR_ne_zero (3 * n - 2 * d + 1)
  field_simp [hf1, hf2, hf3]

end AllSpin
