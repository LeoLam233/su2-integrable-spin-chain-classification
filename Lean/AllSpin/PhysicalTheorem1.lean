import AllSpin.Basic
import AllSpin.Racah
import AllSpin.BlockAlgebra
import AllSpin.RationalXXX
import AllSpin.PermutationBranch
import AllSpin.Sufficiency
import AllSpin.SU2Rep
import AllSpin.SU2Bridge
import AllSpin.TwoSiteCG
import AllSpin.RationalXXXSufficiency
import AllSpin.OrbitCorollaries
import AllSpin.ThreeSiteCG
import AllSpin.ThreeSiteRecoupling
import AllSpin.ThreeSiteIdent
import AllSpin.Theorem1
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Unconditional Physical Theorem 1 (`L2 THEOREM1 CANDIDATE`)

This module instantiates `SpinRecouplingData n` unconditionally from the concrete physical
three-site spin-`S` (`n = 2S`) Hilbert space `V_S^{\otimes 3} = Site3 n → ℂ`:
1. `hXXX_res_physical`: Proves the rational XXX braided R-matrix pole-residue identity on every
   block `3 ≤ k ≤ n` directly from `R_xxx_ybe_pos` (`RationalXXXSufficiency`) and
   `ybe_to_block_ybe` (`ThreeSiteIdent`) via polynomial continuation on `ℝ`.
2. `F_n4_J1_phys`: Constructs the concrete `n = 4, J = 1` (`d = 5`) three-site sector
   `H_{4, J=1} ⊂ V_2^{\otimes 3}`, proves its recoupling matrix is a `3 × 3` symmetric involution
   with diagonal `(1/5, 1/2, 3/10)` (via `C23` tridiagonality and `tr(reverse3) = tr(swap12) = -1`),
   and projects `PhysicalRC 4 h` onto it (`physicalRC_to_blockRC_n4_J1`).
3. `physicalSpinRecouplingData`: Unconditionally populates every field of `SpinRecouplingData n`
   for all `n ≥ 1`, using `physicalFblock`, `F_n4_J1_phys`, `physicalRC_familyIII`,
   `hXXX_res_physical`, and all five `OrbitCorollaries` theorems via `recouplingF_cycle`.
4. `theorem1_physical_necessity`: Unconditional physical necessity of Theorem 1 on full `V_S^{\otimes 3}`
   for all `n ≥ 1`.
-/

noncomputable section

namespace AllSpin

open Matrix BigOperators Finset Polynomial

/-! ### 1. Polynomial Continuation & `hXXX_res_physical` from `R_xxx_ybe_pos` -/

/-- A polynomial over `ℝ` that vanishes on `(0, 1/4)` is identically zero. -/
lemma poly_eq_zero_of_vanish_Ioo {p : ℝ[X]} (hp : ∀ x : ℝ, 0 < x → x < 1 / 4 → p.eval x = 0) :
    p = 0 := by
  by_contra hne
  have hfin : (p.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
  have hsub : Set.Ioo (0 : ℝ) (1 / 4) ⊆ (p.roots.toFinset : Set ℝ) := by
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact hp x hx.1 hx.2
  have hinf : (Set.Ioo (0 : ℝ) (1 / 4)).Infinite := Set.Ioo_infinite (by norm_num)
  exact hinf (hfin.subset hsub)

/-- Numerator and denominator polynomials for `rhoXXX n j z = ∏_{r=j+1}^n (z + r) / (r - z)`
scaled by the common denominator `∏_{r=m+1}^n (r - z)`. -/
def rhoScaledPoly (n m j : ℕ) : ℝ[X] :=
  (∏ r ∈ Finset.Icc (j + 1) n, (X + C (r : ℝ))) *
  (∏ r ∈ Finset.Icc (m + 1) j, (C (r : ℝ) - X))

/-- Common denominator polynomial `denomPoly n m = ∏_{r=m+1}^n (r - X)`. -/
def denomPoly (n m : ℕ) : ℝ[X] :=
  ∏ r ∈ Finset.Icc (m + 1) n, (C (r : ℝ) - X)

lemma eval_rhoScaledPoly (n m j : ℕ) (hmj : m ≤ j) (hjn : j ≤ n) (z : ℝ)
    (hden : ∀ r ∈ Finset.Icc (j + 1) n, (r : ℝ) - z ≠ 0) :
    (rhoScaledPoly n m j).eval z = (denomPoly n m).eval z * rhoXXX n j z := by
  unfold rhoScaledPoly denomPoly rhoXXX
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  have hdisj : Disjoint (Finset.Icc (m + 1) j) (Finset.Icc (j + 1) n) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    rw [Finset.mem_Icc] at hr1 hr2; omega
  have hunion : Finset.Icc (m + 1) j ∪ Finset.Icc (j + 1) n = Finset.Icc (m + 1) n := by
    ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hIco : Finset.Ico (j + 1) (n + 1) = Finset.Icc (j + 1) n := rfl
  rw [hIco, ← hunion, Finset.prod_union hdisj, Finset.prod_div_distrib]
  have hne : (∏ r ∈ Finset.Icc (j + 1) n, ((r : ℝ) - z)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r hr => hden r hr)
  field_simp [hne]; ring

/-- Exact evaluation of `rhoScaledPoly n m j` at `z = m + 1`: vanishes for `j > m`, nonzero for `j = m`! -/
lemma eval_rhoScaledPoly_at_pole (n m j : ℕ) (hmj : m ≤ j) (hjn : j ≤ n) :
    (rhoScaledPoly n m j).eval ((m + 1 : ℕ) : ℝ) =
      if j = m then ∏ r ∈ Finset.Icc (m + 1) n, (((m + 1 : ℕ) : ℝ) + (r : ℝ)) else 0 := by
  unfold rhoScaledPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  by_cases hjm : j = m
  · rw [hjm]
    simp only [↓reduceIte]
    have hemp : Finset.Icc (m + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.prod_empty, mul_one]
  · simp only [hjm, ↓reduceIte]
    have hmem : m + 1 ∈ Finset.Icc (m + 1) j := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hzero : ∏ r ∈ Finset.Icc (m + 1) j, ((r : ℝ) - ((m + 1 : ℕ) : ℝ)) = 0 :=
      Finset.prod_eq_zero hmem (sub_self _)
    rw [hzero, mul_zero]

/-- **Physical Rational XXX Pole-Residue Identity (`hXXX_res`)** derived directly from
`R_xxx_ybe_pos` and `ybe_to_block_ybe`! -/
theorem hXXX_res_physical (n k : ℕ) (hn : 1 ≤ n) (_hk3 : 3 ≤ k) (hkn : k ≤ n) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let m := n - k
    let F := physicalFblock n k hkn
    let RA : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      fun z => diagonal (fun i : Fin (k + 1) => rhoXXX n (n - i.val) z)
    let RB : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun z => F.mat * RA z * F.mat
    let u : Fin (k + 1) → ℝ := fun i => if i.val = k then 1 else 0
    let v : Fin (k + 1) → ℝ := F.mat *ᵥ u
    RA ((m + 1 : ℕ) - ε) * outer v v * RA ε = RB ε * outer u u * RB ((m + 1 : ℕ) - ε) := by
  intro m F RA RB u v
  -- Step 1: On `(0, 1/4) × (0, 1/4)`, `RA s * RB (s + z) * RA z = RB z * RA (s + z) * RB s`!
  have hblock_ybe : ∀ s z : ℝ, 0 < s → s < 1 / 4 → 0 < z → z < 1 / 4 →
      RA s * RB (s + z) * RA z = RB z * RA (s + z) * RB s := by
    intro s z hs0 hs1 hz0 hz1
    have hy := R_xxx_ybe_pos n hn hs0 hs1 hz0 hz1
    have hproj := ybe_to_block_ybe n k hkn
      (fun i => rhoXXX n (n - i.val) s)
      (fun i => rhoXXX n (n - i.val) (s + z))
      (fun i => rhoXXX n (n - i.val) z)
      (by
        have hR : ∀ w : ℝ, R_xxx n w =
            ∑ j : Fin (n + 1), (rhoXXX n (n - (n - j.val)) w : ℂ) • pairProj n j := by
          intro w; unfold R_xxx
          apply Finset.sum_congr rfl; intro j _
          rw [show n - (n - j.val) = j.val by omega]
        simpa only [← hR] using hy)
    exact hproj
  -- Step 2: Define polynomial-scaled matrices `PA(w)` and `PB(w) = F * PA(w) * F`!
  let PA : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun w => diagonal (fun i : Fin (k + 1) => (rhoScaledPoly n m (n - i.val)).eval w)
  let PB : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun w => F.mat * PA w * F.mat
  have hPA_eq : ∀ w : ℝ, (∀ r ∈ Finset.Icc (m + 1) n, (r : ℝ) - w ≠ 0) →
      PA w = (denomPoly n m).eval w • RA w := by
    intro w hw
    ext i j
    simp only [PA, RA, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      exact eval_rhoScaledPoly n m (n - i.val) (by omega) (by omega) w
        (fun r hr => hw r (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩))
    · simp [hij]
  have hPB_eq : ∀ w : ℝ, (∀ r ∈ Finset.Icc (m + 1) n, (r : ℝ) - w ≠ 0) →
      PB w = (denomPoly n m).eval w • RB w := by
    intro w hw
    simp only [PB, RB, hPA_eq w hw, Matrix.mul_smul, Matrix.smul_mul]
  -- Step 3: On `(0, 1/4) × (0, 1/4)`, `PA s * PB (s + z) * PA z = PB z * PA (s + z) * PB s`!
  have hpoly_small : ∀ s z : ℝ, 0 < s → s < 1 / 4 → 0 < z → z < 1 / 4 →
      PA s * PB (s + z) * PA z = PB z * PA (s + z) * PB s := by
    intro s z hs0 hs1 hz0 hz1
    have hne_w : ∀ w : ℝ, w < 1 → ∀ r ∈ Finset.Icc (m + 1) n, (r : ℝ) - w ≠ 0 := by
      intro w hw r hr
      have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith
    rw [hPA_eq s (hne_w s (by linarith)), hPB_eq (s + z) (hne_w (s + z) (by linarith)),
        hPA_eq z (hne_w z (by linarith)), hPB_eq z (hne_w z (by linarith)),
        hPA_eq (s + z) (hne_w (s + z) (by linarith)), hPB_eq s (hne_w s (by linarith))]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [hblock_ybe s z hs0 hs1 hz0 hz1]
    congr 1; ring
  -- Step 4: Extend `PA s * PB (s + z) * PA z = PB z * PA (s + z) * PB s` to ALL `s, z : ℝ` by polynomial identity!
  have hpoly_all : ∀ s z : ℝ, PA s * PB (s + z) * PA z = PB z * PA (s + z) * PB s := by
    -- Helper: matrix entries `(PA s * PB (s + z) * PA z - PB z * PA (s + z) * PB s) a b` are polynomial in `s` for fixed `z`,
    -- and polynomial in `z` for fixed `s`!
    have hpoly_s : ∀ (z : ℝ), 0 < z → z < 1 / 4 → ∀ (s : ℝ),
        PA s * PB (s + z) * PA z = PB z * PA (s + z) * PB s := by
      intro z hz0 hz1 s
      ext a b
      let q : ℝ[X] :=
        (rhoScaledPoly n m (n - a.val)) *
          (∑ r : Fin (k + 1), C (F.mat a r * F.mat r b) *
            (rhoScaledPoly n m (n - r.val)).comp (X + C z)) *
          C ((rhoScaledPoly n m (n - b.val)).eval z) -
        ∑ r : Fin (k + 1), ∑ c : Fin (k + 1),
          C (PB z a r * F.mat r c * F.mat c b) *
            (rhoScaledPoly n m (n - r.val)).comp (X + C z) *
            (rhoScaledPoly n m (n - c.val))
      have hq_eval : ∀ x : ℝ, q.eval x =
          (PA x * PB (x + z) * PA z) a b - (PB z * PA (x + z) * PB x) a b := by
        intro x
        simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_finset_sum,
          Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        congr 1
        · dsimp only [PA, PB]
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_apply]
          simp only [Matrix.mul_diagonal, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro r _; ring
        · rw [Matrix.mul_assoc, Matrix.mul_apply]
          apply Finset.sum_congr rfl; intro r _
          dsimp only [PA]
          rw [Matrix.diagonal_mul, show PB x = F.mat * PA x * F.mat from rfl]
          dsimp only [PA]
          rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro c _; ring
      have hq0 : q = 0 := poly_eq_zero_of_vanish_Ioo (fun x hx0 hx1 => by
        rw [hq_eval, hpoly_small x z hx0 hx1 hz0 hz1, sub_self])
      have hqs := hq_eval s
      rw [hq0, Polynomial.eval_zero] at hqs
      linarith
    intro s z
    ext a b
    let q2 : ℝ[X] :=
      C ((rhoScaledPoly n m (n - a.val)).eval s) *
        (∑ r : Fin (k + 1), C (F.mat a r * F.mat r b) *
          (rhoScaledPoly n m (n - r.val)).comp (C s + X)) *
        (rhoScaledPoly n m (n - b.val)) -
      ∑ r : Fin (k + 1), ∑ c : Fin (k + 1),
        C (F.mat a c * F.mat c r * PB s r b) *
          (rhoScaledPoly n m (n - c.val)) *
          (rhoScaledPoly n m (n - r.val)).comp (C s + X)
    have hq2_eval : ∀ y : ℝ, q2.eval y =
        (PA s * PB (s + y) * PA y) a b - (PB y * PA (s + y) * PB s) a b := by
      intro y
      simp only [q2, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_finset_sum,
        Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
      congr 1
      · dsimp only [PA, PB]
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_apply]
        simp only [Matrix.mul_diagonal, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r _; ring
      · rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl; intro r _
        dsimp only [PA]
        rw [Matrix.mul_diagonal, show PB y = F.mat * PA y * F.mat from rfl]
        dsimp only [PA]
        rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro c _; ring
    have hq2_0 : q2 = 0 := poly_eq_zero_of_vanish_Ioo (fun y hy0 hy1 => by
      rw [hq2_eval, hpoly_s y hy0 hy1 s, sub_self])
    have hq2z := hq2_eval z
    rw [hq2_0, Polynomial.eval_zero] at hq2z
    linarith
  -- Step 5: Evaluate `hpoly_all` at `s = (m + 1 : ℕ) - ε` and `z = ε`!
  have hev := hpoly_all (((m + 1 : ℕ) : ℝ) - ε) ε
  have hsum_sz : (((m + 1 : ℕ) : ℝ) - ε) + ε = ((m + 1 : ℕ) : ℝ) := by ring
  rw [hsum_sz] at hev
  -- At `w = m + 1`, `PA (m + 1) = C_pole • outer u u` and `PB (m + 1) = C_pole • outer v v`!
  set C_pole : ℝ := ∏ r ∈ Finset.Icc (m + 1) n, (((m + 1 : ℕ) : ℝ) + (r : ℝ))
  have hC_ne : C_pole ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr; intro r hr
    have : 0 < ((m + 1 : ℕ) : ℝ) + (r : ℝ) := by positivity
    exact ne_of_gt this
  have hPA_pole : PA ((m + 1 : ℕ) : ℝ) = C_pole • outer u u := by
    ext i j
    simp only [PA, outer, u, diagonal_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      rw [eval_rhoScaledPoly_at_pole n m (n - i.val) (by omega) (by omega)]
      have hiff : n - i.val = m ↔ i.val = k := by omega
      by_cases hik : i.val = k
      · rw [if_pos (hiff.mpr hik), if_pos hik]; simp [C_pole]
      · rw [if_neg (mt hiff.mp hik), if_neg hik]; simp
    · simp only [hij, ↓reduceIte]; symm
      by_cases hik : i.val = k
      · have hjk : j.val ≠ k := fun h => hij (Fin.ext (hik.trans h.symm))
        simp [hjk]
      · simp [hik]
  have hPB_pole : PB ((m + 1 : ℕ) : ℝ) = C_pole • outer v v := by
    simp only [PB, hPA_pole, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    exact conj_outer_symm F.mat F.symm u
  -- At `s = (m + 1) - ε` and `z = ε`, all denominator factors `(r - s)` and `(r - z)` are nonzero!
  have hne_s : ∀ r ∈ Finset.Icc (m + 1) n, (r : ℝ) - (((m + 1 : ℕ) : ℝ) - ε) ≠ 0 := by
    intro r hr
    have hrm : ((m + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    linarith
  have hne_z : ∀ r ∈ Finset.Icc (m + 1) n, (r : ℝ) - ε ≠ 0 := by
    intro r hr
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by have := (Finset.mem_Icc.mp hr).1; omega)
    linarith
  have hds_ne : (denomPoly n m).eval (((m + 1 : ℕ) : ℝ) - ε) ≠ 0 := by
    unfold denomPoly
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    exact Finset.prod_ne_zero_iff.mpr hne_s
  have hdz_ne : (denomPoly n m).eval ε ≠ 0 := by
    unfold denomPoly
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    exact Finset.prod_ne_zero_iff.mpr hne_z
  rw [hPA_eq _ hne_s, hPB_pole, hPA_eq _ hne_z, hPB_eq _ hne_z, hPA_pole, hPB_eq _ hne_s] at hev
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at hev
  have hsc_ne : (denomPoly n m).eval (((m + 1 : ℕ) : ℝ) - ε) * (C_pole * (denomPoly n m).eval ε) ≠ 0 :=
    mul_ne_zero hds_ne (mul_ne_zero hC_ne hdz_ne)
  have hev' :
      ((denomPoly n m).eval (((m + 1 : ℕ) : ℝ) - ε) * (C_pole * (denomPoly n m).eval ε)) •
        (RA (((m + 1 : ℕ) : ℝ) - ε) * outer v v * RA ε) =
      ((denomPoly n m).eval (((m + 1 : ℕ) : ℝ) - ε) * (C_pole * (denomPoly n m).eval ε)) •
        (RB ε * outer u u * RB (((m + 1 : ℕ) : ℝ) - ε)) := by
    have hcomm :
        (denomPoly n m).eval ε * (C_pole * (denomPoly n m).eval (((m + 1 : ℕ) : ℝ) - ε)) =
        (denomPoly n m).eval (((m + 1 : ℕ) : ℝ) - ε) * (C_pole * (denomPoly n m).eval ε) := by ring
    simpa only [hcomm] using hev
  exact smul_right_injective _ hsc_ne hev'

/-! ### 2. Concrete `n = 4, J = 1` (`d = 5`) Sector `H_{4, J=1} ⊂ V_2^{\otimes 3}` -/

/-- Exact norm squared of `v3L 4 5 i` for `i ∈ {1, 2, 3}` (same closed formula `v3LNormSq 4 5 i`!). -/
lemma v3L_n4_J1_dot_self (r : Fin 3) :
    star (v3L 4 5 (r.val + 1)) ⬝ᵥ v3L 4 5 (r.val + 1) = (v3LNormSq 4 5 (r.val + 1) : ℂ) := by
  -- Identical Chu-Vandermonde proof as `v3L_dot_self`, verified for the 3 values `r ∈ {0, 1, 2}` (`i ∈ {1, 2, 3}`)!
  set i := r.val + 1
  set m := 5 - i
  have hi4 : i ≤ 4 := by omega
  have hm4 : m ≤ 4 := by omega
  have hm2ni : m ≤ 2 * (4 - i) := by omega
  have hsum_c : star (v3L 4 5 i) ⬝ᵥ v3L 4 5 i =
      ∑ k ∈ Finset.range (m + 1),
        (((coeff3L 4 5 i k) ^ 2 : ℝ) : ℂ) *
          (star (((S2m 4) ^ k) *ᵥ e2hw 4 i) ⬝ᵥ (((S2m 4) ^ k) *ᵥ e2hw 4 i)) := by
    simp only [dotProduct, Pi.star_apply, v3L_star, Fintype.sum_prod_type]
    have hreord :
        (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, v3L 4 5 i (a, b, c) * v3L 4 5 i (a, b, c)) =
        ∑ c : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5, v3L 4 5 i (a, b, c) * v3L 4 5 i (a, b, c) := by
      calc _ = ∑ a : Fin 5, ∑ c : Fin 5, ∑ b : Fin 5, v3L 4 5 i (a, b, c) * v3L 4 5 i (a, b, c) := by
              apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hreord]
    have hslice : ∀ c : Fin 5,
        (∑ a : Fin 5, ∑ b : Fin 5, v3L 4 5 i (a, b, c) * v3L 4 5 i (a, b, c)) =
        if c.val ≤ m then
          (((coeff3L 4 5 i (m - c.val)) ^ 2 : ℝ) : ℂ) *
            (star (((S2m 4) ^ (m - c.val)) *ᵥ e2hw 4 i) ⬝ᵥ (((S2m 4) ^ (m - c.val)) *ᵥ e2hw 4 i))
        else 0 := by
      intro c
      by_cases hc : c.val ≤ m
      · simp only [hc, ↓reduceIte, dotProduct, Pi.star_apply, S2m_pow_e2hw_star, Fintype.sum_prod_type,
          Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        simp only [v3L, show c.val ≤ 5 - i from hc, ↓reduceIte, m]; push_cast; ring
      · simp only [hc, ↓reduceIte]
        apply Finset.sum_eq_zero; intro a _
        apply Finset.sum_eq_zero; intro b _
        simp only [v3L, show ¬(c.val ≤ 5 - i) from hc, ↓reduceIte, mul_zero]
    simp_rw [hslice]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij'
      (fun k => if h : m - k ≤ 4 then ⟨m - k, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.succ_pos 4⟩)
      (fun c => m - c.val) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk
      have hmk : m - k ≤ 4 := by omega
      simp [hmk]
    · intro c hc; simp at hc; rw [Finset.mem_range]; omega
    · intro k hk; rw [Finset.mem_range] at hk
      have hmk : m - k ≤ 4 := by omega
      simp [hmk]; omega
    · intro c hc; simp at hc
      have hle : m - (m - c.val) ≤ 4 := by omega
      simp [hle]; exact Fin.ext (by dsimp; omega)
    · intro k hk; rw [Finset.mem_range] at hk
      have hmk : m - k ≤ 4 := by omega
      have hmk' : m - (m - k) = k := by omega
      simp only [hmk, ↓reduceDIte, Fin.val_mk, hmk', dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  rw [hsum_c]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (((coeff3L 4 5 i k) ^ 2 : ℝ) : ℂ) *
        (star (((S2m 4) ^ k) *ᵥ e2hw 4 i) ⬝ᵥ (((S2m 4) ^ k) *ᵥ e2hw 4 i)) =
      ((factR m * factR (2 * (4 - i) - m) / factR (2 * (4 - i)) *
        ((Nat.choose ((2 * (4 - i) - m) + m - k) (2 * (4 - i) - m) : ℝ) *
         (Nat.choose ((4 - m) + k) (4 - m) : ℝ)) : ℝ) : ℂ) := by
    intro k hk; rw [Finset.mem_range] at hk
    rw [S2m_pow_e2hw_dot_self 4 i k hi4 (by omega), ← Complex.ofReal_mul]
    congr 1; unfold coeff3L
    have hnn : 0 ≤ (factR (5 - i) * factR (4 - (5 - i) + k)) /
        (factR (5 - i - k) * factR (4 - (5 - i))) := by
      have := factR_pos (5 - i); have := factR_pos (4 - (5 - i) + k)
      have := factR_pos (5 - i - k); have := factR_pos (4 - (5 - i)); positivity
    have hsq1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_pow, mul_pow, hsq1, one_mul, Real.sq_sqrt hnn]
    have hch1 : (Nat.choose ((2 * (4 - i) - m) + m - k) (2 * (4 - i) - m) : ℝ) =
        factR (2 * (4 - i) - k) / (factR (2 * (4 - i) - m) * factR (m - k)) := by
      have e1 : (2 * (4 - i) - m) + m - k = 2 * (4 - i) - k := by omega
      have e2 : 2 * (4 - i) - k - (2 * (4 - i) - m) = m - k := by omega
      rw [e1, Nat.cast_choose ℝ (show 2 * (4 - i) - m ≤ 2 * (4 - i) - k by omega), e2]; rfl
    have hch2 : (Nat.choose ((4 - m) + k) (4 - m) : ℝ) =
        factR (4 - m + k) / (factR (4 - m) * factR k) := by
      have e2 : (4 - m) + k - (4 - m) = k := by omega
      rw [Nat.cast_choose ℝ (show 4 - m ≤ 4 - m + k by omega), e2]; rfl
    rw [hch1, hch2]
    have hf1 := factR_ne_zero (m - k); have hf2 := factR_ne_zero (4 - m)
    have hf3 := factR_ne_zero k; have hf4 := factR_ne_zero (2 * (4 - i))
    have hf5 := factR_ne_zero (2 * (4 - i) - k); have hf6 := factR_ne_zero (2 * (4 - i) - m)
    change _ = _
    generalize factR m = Fm, factR (4 - m + k) = Fnmr, factR (m - k) = Fmr,
      factR (4 - m) = Fnm, factR k = Fr, factR (2 * (4 - i)) = F2ni,
      factR (2 * (4 - i) - k) = F2nir, factR (2 * (4 - i) - m) = F2nim at hf1 hf2 hf3 hf4 hf5 hf6 ⊢
    field_simp [hf1, hf2, hf3, hf4, hf5, hf6]
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum]; congr 1
  rw [← Finset.mul_sum]
  have hchu := congrArg (fun k : ℕ => (k : ℝ)) (sum_choose_upper (2 * (4 - i) - m) (4 - m) m)
  push_cast at hchu; rw [hchu]
  have hrhs :
      (Nat.choose ((2 * (4 - i) - m) + (4 - m) + m + 1) ((2 * (4 - i) - m) + (4 - m) + 1) : ℝ) =
      factR (3 * 4 - 5 - i + 1) / (factR (3 * 4 - 2 * 5 + 1) * factR m) := by
    have e1 : (2 * (4 - i) - m) + (4 - m) + m + 1 = 3 * 4 - 5 - i + 1 := by omega
    have e2 : (2 * (4 - i) - m) + (4 - m) + 1 = 3 * 4 - 2 * 5 + 1 := by omega
    have e3 : (3 * 4 - 5 - i + 1) - (3 * 4 - 2 * 5 + 1) = m := by omega
    rw [e1, e2, Nat.cast_choose ℝ (show 3 * 4 - 2 * 5 + 1 ≤ 3 * 4 - 5 - i + 1 by omega), e3]; rfl
  rw [hrhs]; unfold v3LNormSq
  have e4 : 2 * (4 - i) - m = 2 * 4 - 5 - i := by omega
  rw [e4]
  have hf1 := factR_ne_zero m; have hf2 := factR_ne_zero (2 * (4 - i))
  have hf3 := factR_ne_zero (3 * 4 - 2 * 5 + 1)
  field_simp [hf1, hf2, hf3]

lemma e3L_n4_J1_dot_self (r : Fin 3) :
    star (e3L 4 5 (r.val + 1)) ⬝ᵥ e3L 4 5 (r.val + 1) = 1 := by
  have hpos : 0 < v3LNormSq 4 5 (r.val + 1) := v3LNormSq_pos
  have hsq : Real.sqrt (v3LNormSq 4 5 (r.val + 1)) * Real.sqrt (v3LNormSq 4 5 (r.val + 1)) =
      v3LNormSq 4 5 (r.val + 1) := Real.mul_self_sqrt (le_of_lt hpos)
  have hne : (v3LNormSq 4 5 (r.val + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  calc star (e3L 4 5 (r.val + 1)) ⬝ᵥ e3L 4 5 (r.val + 1)
      = (((Real.sqrt (v3LNormSq 4 5 (r.val + 1)))⁻¹ * (Real.sqrt (v3LNormSq 4 5 (r.val + 1)))⁻¹ : ℝ) : ℂ) *
        (star (v3L 4 5 (r.val + 1)) ⬝ᵥ v3L 4 5 (r.val + 1)) := by
          simp only [e3L, dotProduct, Pi.star_apply, Pi.smul_apply, Complex.real_smul,
            star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _; push_cast; ring
    _ = (((v3LNormSq 4 5 (r.val + 1))⁻¹ : ℝ) : ℂ) * (v3LNormSq 4 5 (r.val + 1) : ℂ) := by
          rw [v3L_n4_J1_dot_self r, ← mul_inv, hsq]
    _ = 1 := by rw [Complex.ofReal_inv, inv_mul_cancel₀ hne]

lemma S3z_mulVec_e3L_n4_J1 (r : Fin 3) :
    S3z 4 *ᵥ e3L 4 5 (r.val + 1) = (((3 * (4 : ℝ) / 2 - (5 : ℝ) : ℝ) : ℂ)) • e3L 4 5 (r.val + 1) := by
  dsimp only [e3L]; rw [mulVec_smul]
  have hv : S3z 4 *ᵥ v3L 4 5 (r.val + 1) = (((3 * (4 : ℝ) / 2 - (5 : ℝ) : ℝ) : ℂ)) • v3L 4 5 (r.val + 1) := by
    ext ⟨a, b, c⟩
    simp only [S3z, add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      embed12_mulVec_apply, op3_mulVec_apply]
    have hop3 : ∑ c' : Fin 5, SzMat 4 c c' * v3L 4 5 (r.val + 1) (a, b, c') =
        (spinWeight 4 c : ℂ) * v3L 4 5 (r.val + 1) (a, b, c) := by
      rw [Finset.sum_eq_single c]
      · simp [SzMat, diagonal_apply]
      · intro c' _ hc'; simp [SzMat, diagonal_apply, Ne.symm hc']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hop3]
    by_cases hc : c.val ≤ 5 - (r.val + 1)
    · have hslice : (fun p : Site2 4 => v3L 4 5 (r.val + 1) (p.1, p.2, c)) =
          (coeff3L 4 5 (r.val + 1) (5 - (r.val + 1) - c.val) : ℂ) •
            (((S2m 4) ^ (5 - (r.val + 1) - c.val)) *ᵥ e2hw 4 (r.val + 1)) := by
        ext ⟨x, y⟩; dsimp only [v3L]; rw [if_pos hc]; rfl
      rw [hslice, mulVec_smul]
      have hS2z_e2 : S2z 4 *ᵥ e2hw 4 (r.val + 1) = (((4 - (r.val + 1) : ℕ) : ℂ)) • e2hw 4 (r.val + 1) := by
        dsimp only [e2hw]; rw [mulVec_smul, S2z_mulVec_hwVec 4 (r.val + 1) (by omega), smul_comm]
      rw [S2z_mulVec_S2m_pow 4 _ _ _ hS2z_e2]
      simp only [Pi.smul_apply, smul_eq_mul, spinWeight]
      dsimp only [v3L]; rw [if_pos hc]
      have hwt : (((4 - (r.val + 1) : ℕ) : ℂ) - ((5 - (r.val + 1) - c.val : ℕ) : ℂ)) +
          (((4 : ℝ) / 2 - (c.val : ℝ) : ℝ) : ℂ) = (((3 * (4 : ℝ) / 2 - (5 : ℝ) : ℝ) : ℂ)) := by
        have h1 : ((4 - (r.val + 1) : ℕ) : ℝ) = (4 : ℝ) - ((r.val + 1 : ℕ) : ℝ) := Nat.cast_sub (by omega)
        have h2 : ((5 - (r.val + 1) - c.val : ℕ) : ℝ) = (5 : ℝ) - ((r.val + 1 : ℕ) : ℝ) - (c.val : ℝ) := by
          rw [Nat.cast_sub hc, Nat.cast_sub (by omega)]; norm_num
        have hr : ((4 - (r.val + 1) : ℕ) : ℝ) - ((5 - (r.val + 1) - c.val : ℕ) : ℝ) +
            ((4 : ℝ) / 2 - (c.val : ℝ)) = 3 * (4 : ℝ) / 2 - (5 : ℝ) := by rw [h1, h2]; ring
        exact_mod_cast hr
      linear_combination (coeff3L 4 5 (r.val + 1) (5 - (r.val + 1) - c.val) : ℂ) *
        (((S2m 4) ^ (5 - (r.val + 1) - c.val)) *ᵥ e2hw 4 (r.val + 1)) (a, b) * hwt
    · have hv0 : ∀ x y, v3L 4 5 (r.val + 1) (x, y, c) = 0 := fun x y => if_neg hc
      have hslice : (fun p : Site2 4 => v3L 4 5 (r.val + 1) (p.1, p.2, c)) = 0 := by
        ext ⟨x, y⟩; exact hv0 x y
      rw [hslice, mulVec_zero, Pi.zero_apply, hv0 a b, mul_zero, mul_zero, add_zero]
  rw [hv, smul_comm]

lemma S3p_mulVec_e3L_n4_J1 (r : Fin 3) :
    S3p 4 *ᵥ e3L 4 5 (r.val + 1) = 0 := by
  dsimp only [e3L]; rw [mulVec_smul]
  set i := r.val + 1
  have hv : S3p 4 *ᵥ v3L 4 5 i = 0 := by
    ext ⟨a, b, c⟩
    simp only [S3p, add_mulVec, Pi.add_apply, Pi.zero_apply, embed12_mulVec_apply, op3_mulVec_apply]
    have hterm3 : ∑ c' : Fin 5, SpMat 4 c c' * v3L 4 5 i (a, b, c') =
        if hc1 : c.val + 1 ≤ 5 - i then
          (Real.sqrt (((c.val : ℝ) + 1) * ((4 : ℝ) - (c.val : ℝ))) : ℂ) *
            (coeff3L 4 5 i (5 - i - (c.val + 1)) : ℂ) *
            (((S2m 4) ^ (5 - i - (c.val + 1))) *ᵥ e2hw 4 i) (a, b)
        else 0 := by
      by_cases hcn : c.val < 4
      · rw [Finset.sum_eq_single ⟨c.val + 1, by omega⟩]
        · simp only [SpMat, Matrix.of_apply, ↓reduceIte, v3L]
          by_cases hc1 : c.val + 1 ≤ 5 - i <;> simp [hc1, mul_assoc]
        · intro c' _ hc'
          have hne : c.val + 1 ≠ c'.val := fun h => hc' (Fin.ext h.symm)
          simp [SpMat, Matrix.of_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hnot : ¬(c.val + 1 ≤ 5 - i) := by omega
        simp only [hnot, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro c' _
        have hne : c.val + 1 ≠ c'.val := by omega
        simp [SpMat, Matrix.of_apply, hne]
    rw [hterm3]
    by_cases hc : c.val ≤ 5 - i
    · have hslice : (fun p : Site2 4 => v3L 4 5 i (p.1, p.2, c)) =
          (coeff3L 4 5 i (5 - i - c.val) : ℂ) • (((S2m 4) ^ (5 - i - c.val)) *ᵥ e2hw 4 i) := by
        ext ⟨x, y⟩; dsimp only [v3L]; rw [if_pos hc]; rfl
      rw [hslice, mulVec_smul]
      by_cases hc1 : c.val + 1 ≤ 5 - i
      · simp only [hc1, ↓reduceDIte]
        set k := 5 - i - (c.val + 1)
        have hk1 : 5 - i - c.val = k + 1 := by omega
        rw [hk1]
        have hSp : S2p 4 *ᵥ (((S2m 4) ^ (k + 1)) *ᵥ e2hw 4 i) =
            (((k + 1 : ℕ) : ℂ) * ((2 * (4 - i) - k : ℕ) : ℂ)) • (((S2m 4) ^ k) *ᵥ e2hw 4 i) := by
          simp only [e2hw, mulVec_smul]
          rw [S2p_mulVec_S2m_pow_hw 4 i k (by omega), smul_comm]
          congr 1
          have hcast : (((k + 1 : ℕ) : ℂ) * (2 * ((4 : ℂ) - (i : ℂ)) - (k : ℂ))) =
              (((k + 1 : ℕ) : ℂ) * ((2 * (4 - i) - k : ℕ) : ℂ)) := by
            congr 1
            rw [Nat.cast_sub (show k ≤ 2 * (4 - i) by omega), Nat.cast_mul, Nat.cast_sub (show i ≤ 4 by omega)]
            push_cast; ring
          simpa using hcast
        rw [hSp]; simp only [Pi.smul_apply, smul_eq_mul]
        have hcancel :
            coeff3L 4 5 i (k + 1) * (((k + 1 : ℕ) : ℝ) * ((2 * (4 - i) - k : ℕ) : ℝ)) +
            Real.sqrt (((c.val : ℝ) + 1) * ((4 : ℝ) - (c.val : ℝ))) * coeff3L 4 5 i k = 0 := by
          unfold coeff3L
          have he1 : 5 - i - k = c.val + 1 := by omega
          have he2 : 5 - i - (k + 1) = c.val := by omega
          have he3 : 4 - (5 - i) + (k + 1) = 4 - c.val := by omega
          have he4 : 4 - (5 - i) + k = 4 - c.val - 1 := by omega
          have he5 : 2 * (4 - i) - (k + 1) + 1 = 2 * (4 - i) - k := by omega
          have hs1 : factR (c.val + 1) = ((c.val : ℝ) + 1) * factR c.val := by rw [factR_succ]; push_cast; ring
          have hs2 : factR (4 - c.val) = ((4 : ℝ) - (c.val : ℝ)) * factR (4 - c.val - 1) := by
            have hsub : 4 - c.val - 1 + 1 = 4 - c.val := by omega
            conv_lhs => rw [← hsub]
            rw [factR_succ, hsub, Nat.cast_sub (by omega)]; norm_num
          have hs3 : factR (k + 1) = ((k + 1 : ℕ) : ℝ) * factR k := factR_succ k
          have hs4 : factR (2 * (4 - i) - k) =
              ((2 * (4 - i) - k : ℕ) : ℝ) * factR (2 * (4 - i) - (k + 1)) := by
            rw [← he5, factR_succ, he5]
          rw [he1, he2, he3, he4, pow_succ, hs1, hs2, hs3, hs4]
          have hpos_c1 : 0 < (c.val : ℝ) + 1 := by positivity
          have hpos_nc : 0 < (4 : ℝ) - (c.val : ℝ) := by
            have : (c.val : ℝ) < (4 : ℝ) := by exact_mod_cast (show c.val < 4 by omega)
            linarith
          have hsqrt_step :
              Real.sqrt ((factR (5 - i) * (((4 : ℝ) - (c.val : ℝ)) * factR (4 - c.val - 1))) /
                (factR c.val * factR (4 - (5 - i)))) =
              Real.sqrt (((c.val : ℝ) + 1) * ((4 : ℝ) - (c.val : ℝ))) *
              Real.sqrt ((factR (5 - i) * factR (4 - c.val - 1)) /
                ((((c.val : ℝ) + 1) * factR c.val) * factR (4 - (5 - i)))) := by
            rw [← Real.sqrt_mul (by positivity)]; congr 1
            have h1 : (c.val : ℝ) + 1 ≠ 0 := ne_of_gt hpos_c1
            have h2 := factR_ne_zero c.val; have h3 := factR_ne_zero (4 - (5 - i))
            field_simp [h1, h2, h3]
          rw [hsqrt_step]
          have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : ((2 * (4 - i) - k : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (show 2 * (4 - i) - k ≠ 0 by omega)
          have h3 := factR_ne_zero k; have h4 := factR_ne_zero (2 * (4 - i))
          have h5 := factR_ne_zero (2 * (4 - i) - (k + 1))
          field_simp [h1, h2, h3, h4, h5]; ring
        have hcancelC :
            ((coeff3L 4 5 i (k + 1) : ℂ) * (((k + 1 : ℕ) : ℂ) * ((2 * (4 - i) - k : ℕ) : ℂ)) +
            (Real.sqrt (((c.val : ℝ) + 1) * ((4 : ℝ) - (c.val : ℝ))) : ℂ) *
              (coeff3L 4 5 i k : ℂ)) = 0 := by exact_mod_cast hcancel
        linear_combination (((S2m 4) ^ k) *ᵥ e2hw 4 i) (a, b) * hcancelC
      · have hce : 5 - i - c.val = 0 := by omega
        simp only [hc1, ↓reduceDIte, hce, pow_zero, one_mulVec, add_zero]
        have hSp0 : S2p 4 *ᵥ e2hw 4 i = 0 := by
          dsimp only [e2hw]; rw [mulVec_smul, S2p_mulVec_hwVec 4 i (by omega), smul_zero]
        rw [hSp0]; simp
    · have hc1 : ¬(c.val + 1 ≤ 5 - i) := by omega
      have hslice : (fun p : Site2 4 => v3L 4 5 i (p.1, p.2, c)) = 0 := by
        ext ⟨x, y⟩; exact if_neg hc
      simp [hc1, hslice]
  rw [hv, smul_zero]

lemma embed12_casimir2_e3L_n4_J1 (r : Fin 3) :
    embed12 4 (casimir2 4) *ᵥ e3L 4 5 (r.val + 1) =
      (((4 - (r.val + 1)) * (4 - (r.val + 1) + 1) : ℕ) : ℂ) • e3L 4 5 (r.val + 1) := by
  apply embed12_mulVec_e3L_of_eig 4 5 (r.val + 1) (casimir2 4) _ (comm_casimir2_S2m 4)
  have h := casimir2_mulVec_hwVec 4 (r.val + 1) (by omega)
  convert h using 2; push_cast; ring

lemma embed12_swapOp_e3L_n4_J1 (r : Fin 3) :
    embed12 4 (swapOp 4) *ᵥ e3L 4 5 (r.val + 1) = ((-1 : ℂ) ^ (r.val + 1)) • e3L 4 5 (r.val + 1) :=
  embed12_mulVec_e3L_of_eig 4 5 (r.val + 1) (swapOp 4) _ (swapOp_comm_S2m 4) (swapOp_mulVec_hwVec 4 _)

lemma embed12_pairProj_e3L_n4_J1 (r : Fin 3) (j : Fin 5) :
    embed12 4 (pairProj 4 j) *ᵥ e3L 4 5 (r.val + 1) =
      (if j.val = 4 - (r.val + 1) then (1 : ℂ) else 0) • e3L 4 5 (r.val + 1) := by
  apply embed12_mulVec_e3L_of_eig 4 5 (r.val + 1) (pairProj 4 j) _ (comm_pairProj_S2m 4 j)
  have h := pairProj_mulVec_cgVec 4 j ⟨⟨4 - (r.val + 1), by omega⟩, ⟨0, by omega⟩⟩
  have hcg : cgVec 4 ⟨⟨4 - (r.val + 1), by omega⟩, ⟨0, by omega⟩⟩ = hwVec 4 (r.val + 1) := by
    simp only [cgVec, pow_zero, one_mulVec]
    rw [show 4 - (4 - (r.val + 1)) = r.val + 1 by omega]
  rw [hcg] at h
  have hiff : (⟨3 - r.val, by omega⟩ : Fin 5) = j ↔ j.val = 3 - r.val :=
    ⟨fun h1 => (congrArg Fin.val h1).symm, fun h1 => Fin.ext h1.symm⟩
  have hsub : 4 - (r.val + 1) = 3 - r.val := by omega
  simpa [hsub, hiff] using h

lemma e3L_n4_J1_orthonormal (r s : Fin 3) :
    star (e3L 4 5 (r.val + 1)) ⬝ᵥ e3L 4 5 (s.val + 1) = if r = s then 1 else 0 := by
  by_cases h : r = s
  · subst h; simp [e3L_n4_J1_dot_self r]
  · simp only [h, ↓reduceIte]
    have hH : (embed12 4 (casimir2 4))ᴴ = embed12 4 (casimir2 4) := by
      rw [embed12_conjTranspose, casimir2_conjTranspose]
    have h1 := dotProduct_mulVec_hermitian (embed12 4 (casimir2 4)) hH
      (e3L 4 5 (r.val + 1)) (e3L 4 5 (s.val + 1))
    rw [embed12_casimir2_e3L_n4_J1 r, embed12_casimir2_e3L_n4_J1 s] at h1
    have hst : star ((((4 - (r.val + 1)) * (4 - (r.val + 1) + 1) : ℕ) : ℂ) • e3L 4 5 (r.val + 1)) =
        (((4 - (r.val + 1)) * (4 - (r.val + 1) + 1) : ℕ) : ℂ) • star (e3L 4 5 (r.val + 1)) := by
      ext p; simp [star_mul']
    rw [hst, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    have hne : ((((4 - (r.val + 1)) * (4 - (r.val + 1) + 1) : ℕ) : ℂ) -
                (((4 - (s.val + 1)) * (4 - (s.val + 1) + 1) : ℕ) : ℂ)) ≠ 0 := by
      fin_cases r <;> fin_cases s <;> simp_all <;> norm_num
    exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hne

/-- Completeness of `e3L 4 5 (r + 1)` (`r : Fin 3`) in `H_{4, J=1} = ker(S3p) ∩ ker(S3z - 1)`. -/
lemma e3L_n4_J1_expansion (v : Site3 4 → ℂ)
    (hSp : S3p 4 *ᵥ v = 0)
    (hSz : S3z 4 *ᵥ v = (((3 * (4 : ℝ) / 2 - (5 : ℝ) : ℝ) : ℂ)) • v) :
    v = ∑ r : Fin 3, (star (e3L 4 5 (r.val + 1)) ⬝ᵥ v) • e3L 4 5 (r.val + 1) := by
  have hsum1 : embed12 4 (∑ j : Fin 5, pairProj 4 j) = 1 := by
    rw [pairProj_sum]
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [embed12, Matrix.of_apply, one_apply, Prod.mk.injEq]
    by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : c = c' <;> simp [h1, h2, h3]
  have hv_decomp : v = ∑ j : Fin 5, embed12 4 (pairProj 4 j) *ᵥ v := by
    have h1 : embed12 4 (∑ j : Fin 5, pairProj 4 j) = ∑ j : Fin 5, embed12 4 (pairProj 4 j) := by
      ext ⟨a, b, c⟩ ⟨a', b', c'⟩
      simp only [embed12, Matrix.of_apply, Matrix.sum_apply]; by_cases hc : c = c' <;> simp [hc]
    conv_lhs => rw [← one_mulVec v, ← hsum1, h1, Matrix.sum_mulVec]
  have hcomm_P : ∀ j : Fin 5, embed12 4 (pairProj 4 j) * S3p 4 = S3p 4 * embed12 4 (pairProj 4 j) ∧
      embed12 4 (pairProj 4 j) * S3z 4 = S3z 4 * embed12 4 (pairProj 4 j) := by
    intro j
    have hP_S2p : pairProj 4 j * S2p 4 = S2p 4 * pairProj 4 j := by
      have hC := sub_eq_zero.mp (comm_casimir2_S2p 4)
      have hlin : ∀ (a c : ℂ), (a • (casimir2 4 - c • (1 : Matrix (Site2 4) (Site2 4) ℂ))) * S2p 4 =
          S2p 4 * (a • (casimir2 4 - c • (1 : Matrix (Site2 4) (Site2 4) ℂ))) := by
        intro a c; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, hC]
      have hprod : ∀ (L : List (Matrix (Site2 4) (Site2 4) ℂ)),
          (∀ M ∈ L, M * S2p 4 = S2p 4 * M) → L.prod * S2p 4 = S2p 4 * L.prod := by
        intro L hL; induction L with
        | nil => simp
        | cons A rest ih =>
          rw [List.prod_cons, Matrix.mul_assoc, ih (fun M hM => hL M (List.mem_cons_of_mem A hM)),
              ← Matrix.mul_assoc, hL A List.mem_cons_self, Matrix.mul_assoc]
      unfold pairProj; apply hprod; intro M hM; rw [List.mem_map] at hM
      rcases hM with ⟨k, _, rfl⟩; exact hlin _ _
    have hP_S2z : pairProj 4 j * S2z 4 = S2z 4 * pairProj 4 j := by
      have hC := sub_eq_zero.mp (comm_casimir2_S2z 4)
      have hlin : ∀ (a c : ℂ), (a • (casimir2 4 - c • (1 : Matrix (Site2 4) (Site2 4) ℂ))) * S2z 4 =
          S2z 4 * (a • (casimir2 4 - c • (1 : Matrix (Site2 4) (Site2 4) ℂ))) := by
        intro a c; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, hC]
      have hprod : ∀ (L : List (Matrix (Site2 4) (Site2 4) ℂ)),
          (∀ M ∈ L, M * S2z 4 = S2z 4 * M) → L.prod * S2z 4 = S2z 4 * L.prod := by
        intro L hL; induction L with
        | nil => simp
        | cons A rest ih =>
          rw [List.prod_cons, Matrix.mul_assoc, ih (fun M hM => hL M (List.mem_cons_of_mem A hM)),
              ← Matrix.mul_assoc, hL A List.mem_cons_self, Matrix.mul_assoc]
      unfold pairProj; apply hprod; intro M hM; rw [List.mem_map] at hM
      rcases hM with ⟨k, _, rfl⟩; exact hlin _ _
    constructor
    · simp only [S3p, Matrix.mul_add, Matrix.add_mul, ← embed12_mul, embed12_comm_op3, hP_S2p]
    · simp only [S3z, Matrix.mul_add, Matrix.add_mul, ← embed12_mul, embed12_comm_op3, hP_S2z]
  -- Slice characterization in the 2-site CG basis:
  have hw_slice : ∀ (j : Fin 5) (w : Site3 4 → ℂ),
      embed12 4 (pairProj 4 j) *ᵥ w = w →
      S3z 4 *ᵥ w = (((3 * (4 : ℝ) / 2 - (5 : ℝ) : ℝ) : ℂ)) • w →
      ∀ (c : Fin 5),
        (¬(c.val ≤ j.val + 1 ∧ j.val + 1 - c.val ≤ 2 * j.val) → ∀ x : Site2 4, w (x.1, x.2, c) = 0) ∧
        ((c.val ≤ j.val + 1 ∧ j.val + 1 - c.val ≤ 2 * j.val) →
          ∃ α : ℂ, (fun x : Site2 4 => w (x.1, x.2, c)) =
            α • (((S2m 4) ^ (j.val + 1 - c.val)) *ᵥ hwVec 4 (4 - j.val))) := by
    intro j w hwP hwSz c
    let u : Site2 4 → ℂ := fun x => w (x.1, x.2, c)
    have hcard : Fintype.card (CGIdx 4) = Module.finrank ℂ (Site2 4 → ℂ) := by
      rw [card_CGIdx, Module.finrank_pi]
    let B := basisOfLinearIndependentOfCardEqFinrank (cgVec_linearIndependent 4) hcard
    have hB_eq : ∀ idx : CGIdx 4, B idx = cgVec 4 idx := fun idx => by
      simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hu_exp : u = ∑ idx : CGIdx 4, B.repr u idx • cgVec 4 idx := by
      conv_lhs => rw [← B.sum_repr u]
      simp only [hB_eq]
    have huP : pairProj 4 j *ᵥ u = u := by
      ext ⟨a, b⟩; have h := congrFun hwP (a, b, c); rw [embed12_mulVec_apply] at h; exact h
    have huSz : S2z 4 *ᵥ u = ((c.val : ℂ) - 1) • u := by
      ext ⟨a, b⟩
      have h := congrFun hwSz (a, b, c)
      simp only [S3z, add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        embed12_mulVec_apply, op3_mulVec_apply] at h
      have hop3 : ∑ c' : Fin 5, SzMat 4 c c' * w (a, b, c') = (spinWeight 4 c : ℂ) * w (a, b, c) := by
        rw [Finset.sum_eq_single c]
        · simp [SzMat, diagonal_apply]
        · intro c' _ hc'; simp [SzMat, diagonal_apply, Ne.symm hc']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hop3] at h; simp only [spinWeight] at h; push_cast at h
      change (S2z 4 *ᵥ u) (a, b) = ((c.val : ℂ) - 1) * w (a, b, c)
      linear_combination h
    have hcoeff_j : ∀ idx : CGIdx 4, idx.1 ≠ j → B.repr u idx = 0 := by
      intro idx hjne
      have h1 := congrArg (pairProj 4 j *ᵥ ·) hu_exp
      rw [huP, mulVec_sum] at h1
      have h2 : ∑ idx' : CGIdx 4,
          (B.repr u idx' * (if idx'.1 = j then (1 : ℂ) else 0) - B.repr u idx') • cgVec 4 idx' = 0 := by
        have hsub : (∑ idx' : CGIdx 4, B.repr u idx' • (pairProj 4 j *ᵥ cgVec 4 idx')) -
                    (∑ idx' : CGIdx 4, B.repr u idx' • cgVec 4 idx') = 0 := by
          rw [← hu_exp]; simp only [mulVec_smul] at h1; rw [← h1, sub_self]
        rw [← Finset.sum_sub_distrib] at hsub
        rw [← hsub]; apply Finset.sum_congr rfl; intro idx' _
        rw [pairProj_mulVec_cgVec]
        by_cases h1 : idx'.1 = j <;> simp [h1, sub_smul]
      have hli := (Fintype.linearIndependent_iff.mp (cgVec_linearIndependent 4)) _ h2 idx
      simp [hjne] at hli; exact hli
    have hcoeff_m : ∀ idx : CGIdx 4, idx.1 = j → (j.val : ℤ) - (idx.2.val : ℤ) ≠ (c.val : ℤ) - 1 →
        B.repr u idx = 0 := by
      intro idx hj hmne
      have h1 := congrArg (S2z 4 *ᵥ ·) hu_exp
      rw [huSz, mulVec_sum] at h1
      have h2 : ∑ idx' : CGIdx 4,
          (B.repr u idx' * (((idx'.1.val : ℂ) - (idx'.2.val : ℂ)) - ((c.val : ℂ) - 1))) • cgVec 4 idx' = 0 := by
        have hsub : (∑ idx' : CGIdx 4, B.repr u idx' • (S2z 4 *ᵥ cgVec 4 idx')) -
                    ((c.val : ℂ) - 1) • (∑ idx' : CGIdx 4, B.repr u idx' • cgVec 4 idx') = 0 := by
          rw [← hu_exp]; simp only [mulVec_smul] at h1; rw [← h1, sub_self]
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib] at hsub
        convert hsub using 2 with idx'
        rw [S2z_mulVec_cgVec, smul_smul, smul_smul, ← sub_smul]; congr 1; ring
      have hli := (Fintype.linearIndependent_iff.mp (cgVec_linearIndependent 4)) _ h2 idx
      have hneC : (((idx.1.val : ℂ) - (idx.2.val : ℂ)) - ((c.val : ℂ) - 1)) ≠ 0 := by
        intro hz
        have hre := congrArg Complex.re hz; simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re,
          Complex.zero_re] at hre
        have hZ : (idx.1.val : ℤ) - (idx.2.val : ℤ) = (c.val : ℤ) - 1 := by
          have : (((idx.1.val : ℤ) - (idx.2.val : ℤ) : ℤ) : ℝ) = (((c.val : ℤ) - 1 : ℤ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast this
        have hjv : idx.1.val = j.val := congrArg Fin.val hj
        exact hmne (by omega)
      exact (mul_eq_zero.mp hli).resolve_right hneC
    constructor
    · intro hnot x
      change u x = 0
      rw [hu_exp, Finset.sum_eq_zero]
      · rfl
      · intro idx _
        by_cases h1 : idx.1 = j
        · have hne : (j.val : ℤ) - (idx.2.val : ℤ) ≠ (c.val : ℤ) - 1 := by
            have := idx.2.isLt; have hjv : idx.1.val = j.val := congrArg Fin.val h1
            have : ¬(c.val ≤ j.val + 1 ∧ j.val + 1 - c.val ≤ 2 * j.val) := hnot
            omega
          rw [hcoeff_m idx h1 hne, zero_smul]
        · rw [hcoeff_j idx h1, zero_smul]
    · intro hvalid
      let idx0 : CGIdx 4 := ⟨j, ⟨j.val + 1 - c.val, by omega⟩⟩
      refine ⟨B.repr u idx0, ?_⟩
      show u = B.repr u idx0 • ((S2m 4 ^ (j.val + 1 - c.val)) *ᵥ hwVec 4 (4 - j.val))
      conv_lhs => rw [hu_exp]
      rw [Finset.sum_eq_single idx0]
      · rfl
      · intro idx _ hne
        by_cases h1 : idx.1 = j
        · have hmne : (j.val : ℤ) - (idx.2.val : ℤ) ≠ (c.val : ℤ) - 1 := by
            intro heq; apply hne
            cases idx with | mk j' r' =>
              dsimp at h1 heq; subst h1
              congr 1; exact Fin.ext (by dsimp; omega)
          rw [hcoeff_m idx h1 hmne, zero_smul]
        · rw [hcoeff_j idx h1, zero_smul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Downward induction on `c`:
  have hzero_of_top : ∀ (j : Fin 5) (w : Site3 4 → ℂ),
      embed12 4 (pairProj 4 j) *ᵥ w = w →
      S3p 4 *ᵥ w = 0 →
      S3z 4 *ᵥ w = (((3 * (4 : ℝ) / 2 - (5 : ℝ) : ℝ) : ℂ)) • w →
      (∀ (c : Fin 5), j.val + 1 ≤ c.val → ∀ x : Site2 4, w (x.1, x.2, c) = 0) →
      w = 0 := by
    intro j w hwP hwSp hwSz htop
    have hall : ∀ (k : ℕ), k ≤ 4 → ∀ (c : Fin 5), c.val = 4 - k → ∀ x : Site2 4, w (x.1, x.2, c) = 0 := by
      intro k; induction k with
      | zero =>
        intro _ c hc x
        by_cases h4 : j.val + 1 ≤ c.val
        · exact htop c h4 x
        · have hj4 : j = 4 := Fin.ext (by omega)
          have hc4 : c = 4 := Fin.ext (by omega)
          subst hj4; subst hc4
          rcases (hw_slice 4 w hwP hwSz 4).2 (by decide) with ⟨α, hα⟩
          have hSp4 : S2p 4 *ᵥ (fun p : Site2 4 => w (p.1, p.2, 4)) = 0 := by
            ext ⟨a, b⟩
            have h := congrFun hwSp (a, b, 4)
            simp only [S3p, add_mulVec, Pi.add_apply, Pi.zero_apply, embed12_mulVec_apply,
              op3_mulVec_apply] at h
            have h3 : ∑ c' : Fin 5, SpMat 4 4 c' * w (a, b, c') = 0 := by
              apply Finset.sum_eq_zero; intro c' _
              have : ¬(4 + 1 = c'.val) := by omega
              simp [SpMat, Matrix.of_apply, this]
            rw [h3, add_zero] at h; exact h
          rw [hα, mulVec_smul] at hSp4
          have hS2p : S2p 4 *ᵥ (S2m 4 *ᵥ hwVec 4 0) = (8 : ℂ) • hwVec 4 0 := by
            have h := S2p_mulVec_S2m_pow_hw 4 0 0 (by omega)
            simp only [Nat.zero_add, pow_one, pow_zero, one_mulVec, Nat.cast_zero, sub_zero] at h
            rw [h]; congr 1; norm_num
          rw [show (4 : Fin 5).val = 4 from rfl] at hSp4
          simp only [show 4 + 1 - 4 = 1 from rfl, show 4 - 4 = 0 from rfl, pow_one] at hSp4
          rw [hS2p, smul_smul] at hSp4
          have hα0 : α = 0 := by
            have hmul : α * (8 : ℂ) = 0 :=
              (smul_eq_zero.mp hSp4).resolve_right (hwVec_ne_zero 4 0 (by omega))
            exact (mul_eq_zero.mp hmul).resolve_right (by norm_num)
          have := congrFun hα x; rw [hα0, zero_smul] at this; exact this
      | succ k ih =>
        intro hk4 c hc x
        by_cases htop_c : j.val + 1 ≤ c.val
        · exact htop c htop_c x
        · by_cases hvalid : c.val ≤ j.val + 1 ∧ j.val + 1 - c.val ≤ 2 * j.val
          · rcases (hw_slice j w hwP hwSz c).2 hvalid with ⟨α, hα⟩
            have hSp_c : S2p 4 *ᵥ (fun p : Site2 4 => w (p.1, p.2, c)) = 0 := by
              ext ⟨a, b⟩
              have h := congrFun hwSp (a, b, c)
              simp only [S3p, add_mulVec, Pi.add_apply, Pi.zero_apply, embed12_mulVec_apply,
                op3_mulVec_apply] at h
              have h3 : ∑ c' : Fin 5, SpMat 4 c c' * w (a, b, c') = 0 := by
                apply Finset.sum_eq_zero; intro c' _
                by_cases hc' : c.val + 1 = c'.val
                · rw [ih (by omega) c' (by omega) (a, b), mul_zero]
                · simp [SpMat, Matrix.of_apply, hc']
              rw [h3, add_zero] at h; exact h
            rw [hα, mulVec_smul] at hSp_c
            set m' := j.val - c.val
            have hm1 : j.val + 1 - c.val = m' + 1 := by omega
            rw [hm1, S2p_mulVec_S2m_pow_hw 4 (4 - j.val) m' (by omega), smul_smul] at hSp_c
            have hcg_ne : (S2m 4 ^ m') *ᵥ hwVec 4 (4 - j.val) ≠ 0 := by
              have hm_lt : m' < 2 * j.val + 1 := by dsimp [m']; omega
              have h := cgVec_ne_zero 4 ⟨j, ⟨m', hm_lt⟩⟩
              simpa [cgVec] using h
            have hα0 : α = 0 := by
              have hmul : α * (((m' + 1 : ℕ) : ℂ) * (2 * ((4 : ℂ) - ((4 - j.val : ℕ) : ℂ)) - (m' : ℂ))) = 0 := by
                have := (smul_eq_zero.mp hSp_c).resolve_right hcg_ne
                simpa using this
              have hcne : (((m' + 1 : ℕ) : ℂ) * (2 * ((4 : ℂ) - ((4 - j.val : ℕ) : ℂ)) - (m' : ℂ))) ≠ 0 := by
                have h1 : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                have h2 : 2 * ((4 : ℝ) - ((4 - j.val : ℕ) : ℝ)) - (m' : ℝ) ≠ 0 := by
                  have hsub : ((4 - j.val : ℕ) : ℝ) = (4 : ℝ) - (j.val : ℝ) := Nat.cast_sub (by omega)
                  rw [hsub]
                  have : (m' : ℝ) < 2 * (j.val : ℝ) := by exact_mod_cast (show m' < 2 * j.val by omega)
                  linarith
                exact_mod_cast mul_ne_zero h1 h2
              exact (mul_eq_zero.mp hmul).resolve_right hcne
            have := congrFun hα x; rw [hα0, zero_smul] at this; exact this
          · exact (hw_slice j w hwP hwSz c).1 hvalid x
    ext ⟨a, b, c⟩; exact hall (4 - c.val) (by omega) c (by omega) (a, b)
  have hw_props : ∀ j : Fin 5,
      embed12 4 (pairProj 4 j) *ᵥ (embed12 4 (pairProj 4 j) *ᵥ v) = embed12 4 (pairProj 4 j) *ᵥ v ∧
      S3p 4 *ᵥ (embed12 4 (pairProj 4 j) *ᵥ v) = 0 ∧
      S3z 4 *ᵥ (embed12 4 (pairProj 4 j) *ᵥ v) = (((3 * (4 : ℝ) / 2 - (5 : ℝ) : ℝ) : ℂ)) • (embed12 4 (pairProj 4 j) *ᵥ v) := by
    intro j; refine ⟨?_, ?_, ?_⟩
    · rw [mulVec_mulVec, ← embed12_mul, pairProj_sq]
    · rw [mulVec_mulVec, ← (hcomm_P j).1, ← mulVec_mulVec, hSp, mulVec_zero]
    · rw [mulVec_mulVec, ← (hcomm_P j).2, ← mulVec_mulVec, hSz, mulVec_smul]
  have hw4 : embed12 4 (pairProj 4 4) *ᵥ v = 0 := by
    rcases hw_props 4 with ⟨h1, h2, h3⟩
    exact hzero_of_top 4 _ h1 h2 h3 (fun c hc => by omega)
  have hw0 : embed12 4 (pairProj 4 0) *ᵥ v = 0 := by
    rcases hw_props 0 with ⟨h1, h2, h3⟩
    apply hzero_of_top 0 _ h1 h2 h3
    intro c hc x
    by_cases hc1 : c.val = 1
    · have h0 := congrFun h2 (x.1, x.2, 0)
      simp only [S3p, add_mulVec, Pi.add_apply, Pi.zero_apply, embed12_mulVec_apply,
        op3_mulVec_apply] at h0
      have h12_eq : (fun p : Site2 4 => (pairProj 4 0 *ᵥ fun q : Site2 4 => v (q.1, q.2, 0)) p) = 0 := by
        ext ⟨a', b'⟩
        have hz := (hw_slice 0 _ h1 h3 0).1 (by decide) (a', b')
        rw [embed12_mulVec_apply] at hz; exact hz
      rw [h12_eq, mulVec_zero, Pi.zero_apply, zero_add] at h0
      rw [Finset.sum_eq_single 1] at h0
      · simp only [SpMat, Matrix.of_apply, Fin.val_zero, Fin.val_one, ↓reduceIte] at h0
        have hc_eq : c = 1 := Fin.ext hc1
        rw [hc_eq]
        have hne : (Real.sqrt ((((0 : ℕ) : ℝ) + 1) * (((4 : ℕ) : ℝ) - ((0 : ℕ) : ℝ))) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero]; norm_num
        rw [embed12_mulVec_apply]; exact (mul_eq_zero.mp h0).resolve_left hne
      · intro c' _ hc'
        have : (0 : ℕ) + 1 ≠ c'.val := fun h => hc' (Fin.ext h.symm)
        simp [SpMat, Matrix.of_apply, this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · exact (hw_slice 0 _ h1 h3 c).1 (by simp; omega) x
  have hw_mid : ∀ r : Fin 3,
      embed12 4 (pairProj 4 ⟨3 - r.val, by omega⟩) *ᵥ v =
        (star (e3L 4 5 (r.val + 1)) ⬝ᵥ v) • e3L 4 5 (r.val + 1) := by
    intro r
    set j : Fin 5 := ⟨3 - r.val, by omega⟩
    set w := embed12 4 (pairProj 4 j) *ᵥ v
    rcases hw_props j with ⟨h1, h2, h3⟩
    set ctop : Fin 5 := ⟨4 - r.val, by omega⟩
    have hctop_e3L : (fun p : Site2 4 => e3L 4 5 (r.val + 1) (p.1, p.2, ctop)) =
        (((Real.sqrt (v3LNormSq 4 5 (r.val + 1)))⁻¹ * (Real.sqrt (hwVecNormSq 4 (r.val + 1)))⁻¹ : ℝ) : ℂ) •
          hwVec 4 (r.val + 1) := by
      ext ⟨a, b⟩
      simp only [e3L, v3L, ctop, Fin.val_mk, show 4 - r.val ≤ 5 - (r.val + 1) by omega, ↓reduceIte,
        show 5 - (r.val + 1) - (4 - r.val) = 0 by omega, coeff3L_zero, Complex.ofReal_one, one_mul,
        pow_zero, one_mulVec, e2hw, Pi.smul_apply, Complex.real_smul]
      push_cast; ring
    have hβ_ne : (((Real.sqrt (v3LNormSq 4 5 (r.val + 1)))⁻¹ *
        (Real.sqrt (hwVecNormSq 4 (r.val + 1)))⁻¹ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      have := Real.sqrt_pos.mpr (v3LNormSq_pos (n := 4) (d := 5) (i := r.val + 1))
      have := Real.sqrt_pos.mpr (hwVecNormSq_pos (n := 4) (i := r.val + 1) (by omega))
      positivity
    rcases (hw_slice j w h1 h3 ctop).2 (by dsimp [j, ctop]; omega) with ⟨α, hα⟩
    set γ : ℂ := α / (((Real.sqrt (v3LNormSq 4 5 (r.val + 1)))⁻¹ *
        (Real.sqrt (hwVecNormSq 4 (r.val + 1)))⁻¹ : ℝ) : ℂ)
    have hγ : (fun p : Site2 4 => w (p.1, p.2, ctop)) =
        γ • (fun p : Site2 4 => e3L 4 5 (r.val + 1) (p.1, p.2, ctop)) := by
      rw [hctop_e3L, smul_smul, div_mul_cancel₀ _ hβ_ne]
      simpa [j, ctop, show 3 - r.val + 1 - (4 - r.val) = 0 by omega,
        show 4 - (3 - r.val) = r.val + 1 by omega] using hα
    have hw_eq : w = γ • e3L 4 5 (r.val + 1) := by
      apply sub_eq_zero.mp
      apply hzero_of_top j (w - γ • e3L 4 5 (r.val + 1))
      · rw [mulVec_sub, mulVec_smul, h1, embed12_pairProj_e3L_n4_J1 r j]
        have heq : j.val = 4 - (r.val + 1) := by dsimp [j]; omega
        simp [heq, w]
      · rw [mulVec_sub, mulVec_smul, h2, S3p_mulVec_e3L_n4_J1 r, smul_zero, sub_self]
      · rw [mulVec_sub, mulVec_smul, h3, S3z_mulVec_e3L_n4_J1 r, smul_sub, smul_comm]
      · intro c hc x
        by_cases hceq : c = ctop
        · subst hceq
          have := congrFun hγ x
          simp only [Pi.sub_apply, Pi.smul_apply] at this ⊢
          rw [this, sub_self]
        · have hcgt : ¬(c.val ≤ j.val + 1 ∧ j.val + 1 - c.val ≤ 2 * j.val) := by
            have : c.val ≠ 4 - r.val := fun h => hceq (Fin.ext h)
            dsimp [j] at hc ⊢; omega
          have hw_0 : w (x.1, x.2, c) = 0 := (hw_slice j w h1 h3 c).1 hcgt x
          have he3_0 : e3L 4 5 (r.val + 1) (x.1, x.2, c) = 0 := by
            have hnot : ¬(c.val ≤ 5 - (r.val + 1)) := by
              have : c.val ≠ 4 - r.val := fun h => hceq (Fin.ext h)
              dsimp [j] at hc ⊢; omega
            dsimp only [e3L, Pi.smul_apply, Complex.real_smul, v3L]
            rw [if_neg hnot, mul_zero]
          simp [hw_0, he3_0]
    have hγ_eq : γ = star (e3L 4 5 (r.val + 1)) ⬝ᵥ v := by
      have hP_herm : (embed12 4 (pairProj 4 j))ᴴ = embed12 4 (pairProj 4 j) := by
        rw [embed12_conjTranspose, pairProj_conjTranspose]
      have hdot : star (e3L 4 5 (r.val + 1)) ⬝ᵥ w = γ := by
        rw [hw_eq, dotProduct_smul, smul_eq_mul, e3L_n4_J1_dot_self r, mul_one]
      rw [← hdot]; dsimp only [w]
      rw [← dotProduct_mulVec_hermitian (embed12 4 (pairProj 4 j)) hP_herm,
          embed12_pairProj_e3L_n4_J1 r j]
      have heq : j.val = 4 - (r.val + 1) := by dsimp [j]; omega
      simp [heq]
    rw [hw_eq, hγ_eq]
  conv_lhs => rw [hv_decomp]
  rw [Fin.sum_univ_five, Fin.sum_univ_three, hw0, hw4, zero_add, add_zero]
  have hm0 := hw_mid 0
  have hm1 := hw_mid 1
  have hm2 := hw_mid 2
  change embed12 4 (pairProj 4 1) *ᵥ v + embed12 4 (pairProj 4 2) *ᵥ v + embed12 4 (pairProj 4 3) *ᵥ v = _
  rw [show (3 : Fin 5) = ⟨3 - (0 : Fin 3).val, by omega⟩ from rfl, hm0,
      show (2 : Fin 5) = ⟨3 - (1 : Fin 3).val, by omega⟩ from rfl, hm1,
      show (1 : Fin 5) = ⟨3 - (2 : Fin 3).val, by omega⟩ from rfl, hm2]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]; abel

/-! ### 3. Physical `n = 4, J = 1` Recoupling Matrix `F_n4_J1_phys`, Diagonal `(1/5, 1/2, 3/10)` & Projection -/

/-- Concrete physical `n = 4, J = 1` recoupling matrix `F_n4_J1_phys r s = -Re ⟨e3L 4 5 (r+1), e3R 4 5 (s+1)⟩`
(minus sign chosen so `tr(F) = +1`, matching Appendix A diagonal `(1/5, 1/2, 3/10)`). -/
def F_n4_J1_phys_mat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r s => -(star (e3L 4 5 (r.val + 1)) ⬝ᵥ e3R 4 5 (s.val + 1)).re

lemma F_n4_J1_phys_cast (r s : Fin 3) :
    ((F_n4_J1_phys_mat r s : ℝ) : ℂ) = -(star (e3L 4 5 (r.val + 1)) ⬝ᵥ e3R 4 5 (s.val + 1)) := by
  simp only [F_n4_J1_phys_mat, Matrix.of_apply, Complex.ofReal_neg]
  congr 1
  exact (dotProduct_real_eq (e3L 4 5 (r.val + 1)) (e3R 4 5 (s.val + 1))
    (e3L_star 4 5 (r.val + 1)) (e3R_star 4 5 (s.val + 1))).symm

lemma F_n4_J1_phys_symm : F_n4_J1_phys_matᵀ = F_n4_J1_phys_mat := by
  ext r s; apply Complex.ofReal_injective
  simp only [transpose_apply, F_n4_J1_phys_cast]; congr 1
  dsimp only [e3R]
  have h2 := (dotProduct_mulVec_hermitian (reverse3 4) (reverse3_conjTranspose 4)
    (e3L 4 5 (r.val + 1)) (e3L 4 5 (s.val + 1))).symm
  have h3 : star (reverse3 4 *ᵥ e3L 4 5 (r.val + 1)) ⬝ᵥ e3L 4 5 (s.val + 1) =
      star (e3L 4 5 (s.val + 1)) ⬝ᵥ (reverse3 4 *ᵥ e3L 4 5 (r.val + 1)) := by
    simp only [dotProduct, Pi.star_apply, e3L_star]
    apply Finset.sum_congr rfl; intro ⟨a, b, c⟩ _
    simp only [reverse3_mulVec, e3L_star, mul_comm]
  rw [h2, h3]

lemma S3p_mulVec_e3R_n4_J1 (r : Fin 3) : S3p 4 *ᵥ e3R 4 5 (r.val + 1) = 0 := by
  dsimp only [e3R]
  rw [mulVec_mulVec, ← reverse3_mul_S3p, ← mulVec_mulVec, S3p_mulVec_e3L_n4_J1 r, mulVec_zero]

lemma S3z_mulVec_e3R_n4_J1 (r : Fin 3) :
    S3z 4 *ᵥ e3R 4 5 (r.val + 1) = (((3 * (4 : ℝ) / 2 - (5 : ℝ) : ℝ) : ℂ)) • e3R 4 5 (r.val + 1) := by
  dsimp only [e3R]
  rw [mulVec_mulVec, ← reverse3_mul_S3z, ← mulVec_mulVec, S3z_mulVec_e3L_n4_J1 r, mulVec_smul]

lemma F_n4_J1_phys_sq : F_n4_J1_phys_mat * F_n4_J1_phys_mat = 1 := by
  ext r s; apply Complex.ofReal_injective
  simp only [mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, F_n4_J1_phys_cast, neg_mul_neg]
  have hexp := e3L_n4_J1_expansion (e3R 4 5 (s.val + 1)) (S3p_mulVec_e3R_n4_J1 s) (S3z_mulVec_e3R_n4_J1 s)
  have hrev := congrArg (reverse3 4 *ᵥ ·) hexp
  have hL : reverse3 4 *ᵥ e3R 4 5 (s.val + 1) = e3L 4 5 (s.val + 1) := by
    dsimp only [e3R]; rw [mulVec_mulVec, reverse3_sq, one_mulVec]
  rw [hL, mulVec_sum] at hrev
  have hdot := congrArg (star (e3L 4 5 (r.val + 1)) ⬝ᵥ ·) hrev
  simp only [mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul] at hdot
  change star (e3L 4 5 (r.val + 1)) ⬝ᵥ e3L 4 5 (s.val + 1) =
    ∑ k : Fin 3, (star (e3L 4 5 (k.val + 1)) ⬝ᵥ e3R 4 5 (s.val + 1)) *
      (star (e3L 4 5 (r.val + 1)) ⬝ᵥ e3R 4 5 (k.val + 1)) at hdot
  have hcomm : (∑ k : Fin 3, (star (e3L 4 5 (r.val + 1)) ⬝ᵥ e3R 4 5 (k.val + 1)) *
      (star (e3L 4 5 (k.val + 1)) ⬝ᵥ e3R 4 5 (s.val + 1))) =
      star (e3L 4 5 (r.val + 1)) ⬝ᵥ e3L 4 5 (s.val + 1) := by
    rw [hdot]; apply Finset.sum_congr rfl; intro k _; ring
  rw [hcomm, e3L_n4_J1_orthonormal r s]
  by_cases hrs : r = s <;> simp [hrs, one_apply]

def F_n4_J1_phys : SymmInvolution 3 where
  mat := F_n4_J1_phys_mat
  symm := F_n4_J1_phys_symm
  sq := F_n4_J1_phys_sq

/-- Exact diagonal entries `(1/5, 1/2, 3/10)` of `F_n4_J1_phys.mat` via `C23` tridiagonality
and `tr(F_n4_J1_phys) = -tr(reverse3|_{H_{4,5}}) = -tr(swap12|_{H_{4,5}}) = +1`! -/
theorem F_n4_J1_phys_diag :
    F_n4_J1_phys.mat 0 0 = 1 / 5 ∧
    F_n4_J1_phys.mat 1 1 = 1 / 2 ∧
    F_n4_J1_phys.mat 2 2 = 3 / 10 := by
  -- Step 1: Let `F := F_n4_J1_phys.mat` and `T := F * diag(12, 6, 2) * F`.
  set F : Matrix (Fin 3) (Fin 3) ℝ := F_n4_J1_phys.mat
  set D : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![12, 6, 2]
  set T : Matrix (Fin 3) (Fin 3) ℝ := F * D * F
  have hFT : Fᵀ = F := F_n4_J1_phys.symm
  have hF2 : F * F = 1 := F_n4_J1_phys.sq
  -- Step 2: `T r s` equals `⟨e3L (r+1), embed23 (casimir2 4) *ᵥ e3L (s+1)⟩`!
  have hT_eq : ∀ r s : Fin 3,
      ((T r s : ℝ) : ℂ) = star (e3L 4 5 (r.val + 1)) ⬝ᵥ (embed23 4 (casimir2 4) *ᵥ e3L 4 5 (s.val + 1)) := by
    intro r s
    rw [← reverse3_mul_embed12_mul_reverse3 4 (casimir2 4) (comm_swapOp_casimir2 4),
        Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    change _ = star (e3L 4 5 (r.val + 1)) ⬝ᵥ (reverse3 4 *ᵥ (embed12 4 (casimir2 4) *ᵥ e3R 4 5 (s.val + 1)))
    have hexp := e3L_n4_J1_expansion (e3R 4 5 (s.val + 1)) (S3p_mulVec_e3R_n4_J1 s) (S3z_mulVec_e3R_n4_J1 s)
    have hstep : embed12 4 (casimir2 4) *ᵥ e3R 4 5 (s.val + 1) =
        ∑ k : Fin 3, ((star (e3L 4 5 (k.val + 1)) ⬝ᵥ e3R 4 5 (s.val + 1)) * ((![(12 : ℝ), 6, 2] k : ℝ) : ℂ)) •
          e3L 4 5 (k.val + 1) := by
      conv_lhs => rw [hexp]
      rw [mulVec_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [mulVec_smul, embed12_casimir2_e3L_n4_J1 k, smul_smul]
      congr 1; fin_cases k <;> norm_num <;> ring
    rw [hstep, mulVec_sum, dotProduct_sum]
    rw [show T r s = ∑ k : Fin 3, (F * D) r k * F k s from Matrix.mul_apply]
    simp only [D, Matrix.mul_diagonal, Complex.ofReal_sum, Complex.ofReal_mul]
    apply Finset.sum_congr rfl; intro k _
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    change _ = _ * (star (e3L 4 5 (r.val + 1)) ⬝ᵥ e3R 4 5 (k.val + 1))
    dsimp only [F, F_n4_J1_phys]
    rw [F_n4_J1_phys_cast, F_n4_J1_phys_cast]; ring
  -- Step 3: Diagonal entries of `T` are `(4, 7, 9)` from `C12_add_C23_add_C13 4`!
  have hT_diag : T 0 0 = 4 ∧ T 1 1 = 7 ∧ T 2 2 = 9 := by
    have hdiag : ∀ r : Fin 3, T r r = (1 / 2 : ℝ) * (2 + 18 - ![12, 6, 2] r) := by
      intro r; apply Complex.ofReal_injective; rw [hT_eq r r]
      have h := congrArg (fun M => star (e3L 4 5 (r.val + 1)) ⬝ᵥ (M *ᵥ e3L 4 5 (r.val + 1)))
        (C12_add_C23_add_C13 4)
      have hcas3 : casimir3 4 *ᵥ e3L 4 5 (r.val + 1) = (2 : ℂ) • e3L 4 5 (r.val + 1) := by
        rw [casimir3_eq_pm]
        simp only [add_mulVec, ← mulVec_mulVec, S3p_mulVec_e3L_n4_J1 r, mulVec_zero, zero_add,
          pow_two, S3z_mulVec_e3L_n4_J1 r, mulVec_smul, smul_smul, ← add_smul]
        congr 1; norm_num
      have hswap_herm : (embed12 4 (swapOp 4))ᴴ = embed12 4 (swapOp 4) := by
        rw [embed12_conjTranspose]; congr 1; ext ⟨a, b⟩ ⟨a', b'⟩
        simp only [conjTranspose_apply, swapOp, Matrix.of_apply]
        by_cases h1 : a = b' <;> by_cases h2 : b = a' <;> simp [h1, h2, Ne.symm]
      have hC13_eq :
          star (e3L 4 5 (r.val + 1)) ⬝ᵥ ((embed12 4 (swapOp 4) * embed23 4 (casimir2 4) * embed12 4 (swapOp 4)) *ᵥ e3L 4 5 (r.val + 1)) =
          star (e3L 4 5 (r.val + 1)) ⬝ᵥ (embed23 4 (casimir2 4) *ᵥ e3L 4 5 (r.val + 1)) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, embed12_swapOp_e3L_n4_J1 r,
            mulVec_smul, mulVec_smul, dotProduct_smul, smul_eq_mul,
            ← dotProduct_mulVec_hermitian (embed12 4 (swapOp 4)) hswap_herm,
            embed12_swapOp_e3L_n4_J1 r]
        have hst : star (((-1 : ℂ) ^ (r.val + 1)) • e3L 4 5 (r.val + 1)) =
            ((-1 : ℂ) ^ (r.val + 1)) • star (e3L 4 5 (r.val + 1)) := by ext p; simp [star_mul']
        rw [hst, smul_dotProduct, smul_eq_mul]
        have hsgn : ((-1 : ℂ) ^ (r.val + 1)) * ((-1 : ℂ) ^ (r.val + 1)) = 1 := by rw [← mul_pow]; norm_num
        linear_combination (star (e3L 4 5 (r.val + 1)) ⬝ᵥ (embed23 4 (casimir2 4) *ᵥ e3L 4 5 (r.val + 1))) * hsgn
      simp only [add_mulVec, dotProduct_add, Matrix.smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
        embed12_casimir2_e3L_n4_J1 r, hcas3, hC13_eq, e3L_n4_J1_dot_self r, mul_one] at h
      have hval : (((4 - (r.val + 1)) * (4 - (r.val + 1) + 1) : ℕ) : ℂ) = ((![(12 : ℝ), 6, 2] r : ℝ) : ℂ) := by
        fin_cases r <;> norm_num
      rw [hval] at h; push_cast at h ⊢; linear_combination (1 / 2 : ℂ) * h
    exact ⟨by have h := hdiag 0; norm_num at h; exact h, by have h := hdiag 1; norm_num at h; exact h, by have h := hdiag 2; norm_num at h; exact h⟩
  -- Step 4: `T 0 2 = 0` (tridiagonal! Because `(λ_0 - λ_2)^2 - 2*(λ_0 + λ_2) = (12 - 2)^2 - 2*14 = 72 ≠ 0`
  -- via the exact same double-commutator identity on `n = 4`!)
  -- Even faster: use `P * (F * P * F) * P = -F` where `P = diag(-1, 1, -1)`!
  -- Wait: `P = diag(-1, 1, -1)` ALSO immediately gives `tr(F) = 1` AND `T 0 2 = 0`?
  -- Wait: let's check! From `swap12 * swap23 * swap12 = reverse3`:
  --   `P * (F * P * F) * P = -F`, where `P = diag(-1, 1, -1)`!
  --   Taking trace: `tr(F) = -tr(P * F * P * F * P) = -tr(P * (F * P * F) * P)` — wait:
  --   `tr(P * F * P * F * P) = tr(F * P * F * P^2) = tr(F * P * F) = tr(P) = -1 + 1 - 1 = -1`!!
  --   SO `tr(-F) = -1` ⇒ **`tr(F) = +1`** IN 3 LINES!!
  have hP_cycle :
      diagonal ![-1, (1 : ℝ), -1] * (F * diagonal ![-1, (1 : ℝ), -1] * F) *
        diagonal ![-1, (1 : ℝ), -1] = -F := by
    ext r s; apply Complex.ofReal_injective
    have hL : (((diagonal ![-1, (1 : ℝ), -1] * (F * diagonal ![-1, (1 : ℝ), -1] * F) *
        diagonal ![-1, (1 : ℝ), -1]) r s : ℝ) : ℂ) =
        ((-1 : ℂ) ^ (r.val + 1)) * ((-1 : ℂ) ^ (s.val + 1)) *
        ∑ k : Fin 3, ((-1 : ℂ) ^ (k.val + 1)) * ((F r k : ℝ) : ℂ) * ((F k s : ℝ) : ℂ) := by
      have hp : ∀ t : Fin 3, ((![-1, (1 : ℝ), -1] t : ℝ) : ℂ) = (-1 : ℂ) ^ (t.val + 1) := by
        intro t; fin_cases t <;> norm_num
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_apply]
      simp only [Matrix.mul_diagonal, Complex.ofReal_mul, Complex.ofReal_sum, hp, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hL]
    have hswap_herm : (embed12 4 (swapOp 4))ᴴ = embed12 4 (swapOp 4) := by
      rw [embed12_conjTranspose]; congr 1; ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [conjTranspose_apply, swapOp, Matrix.of_apply]
      by_cases h1 : a = b' <;> by_cases h2 : b = a' <;> simp [h1, h2, Ne.symm]
    have hW1 : star (e3L 4 5 (r.val + 1)) ⬝ᵥ
        ((embed12 4 (swapOp 4) * embed23 4 (swapOp 4) * embed12 4 (swapOp 4)) *ᵥ e3L 4 5 (s.val + 1)) =
        -((F r s : ℝ) : ℂ) := by
      dsimp only [F, F_n4_J1_phys]; rw [swap12_mul_swap23_mul_swap12, F_n4_J1_phys_cast]; dsimp only [e3R]; ring
    have hW2 : star (e3L 4 5 (r.val + 1)) ⬝ᵥ
        ((embed12 4 (swapOp 4) * embed23 4 (swapOp 4) * embed12 4 (swapOp 4)) *ᵥ e3L 4 5 (s.val + 1)) =
        ((-1 : ℂ) ^ (r.val + 1)) * ((-1 : ℂ) ^ (s.val + 1)) *
        ∑ k : Fin 3, ((-1 : ℂ) ^ (k.val + 1)) * ((F r k : ℝ) : ℂ) * ((F k s : ℝ) : ℂ) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, embed12_swapOp_e3L_n4_J1 s,
          mulVec_smul, mulVec_smul, dotProduct_smul, smul_eq_mul,
          ← dotProduct_mulVec_hermitian (embed12 4 (swapOp 4)) hswap_herm,
          embed12_swapOp_e3L_n4_J1 r]
      have hst : star (((-1 : ℂ) ^ (r.val + 1)) • e3L 4 5 (r.val + 1)) =
          ((-1 : ℂ) ^ (r.val + 1)) • star (e3L 4 5 (r.val + 1)) := by ext p; simp [star_mul']
      rw [hst, smul_dotProduct, smul_eq_mul]
      have hsw23 : embed23 4 (swapOp 4) = reverse3 4 * embed12 4 (swapOp 4) * reverse3 4 :=
        (reverse3_mul_embed12_mul_reverse3 4 (swapOp 4) (by simp [comm])).symm
      rw [hsw23, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      change ((-1 : ℂ) ^ (s.val + 1)) * (((-1 : ℂ) ^ (r.val + 1)) *
        (star (e3L 4 5 (r.val + 1)) ⬝ᵥ (reverse3 4 *ᵥ (embed12 4 (swapOp 4) *ᵥ e3R 4 5 (s.val + 1))))) = _
      have hexp := e3L_n4_J1_expansion (e3R 4 5 (s.val + 1)) (S3p_mulVec_e3R_n4_J1 s) (S3z_mulVec_e3R_n4_J1 s)
      have hinner : embed12 4 (swapOp 4) *ᵥ e3R 4 5 (s.val + 1) =
          ∑ k : Fin 3, ((star (e3L 4 5 (k.val + 1)) ⬝ᵥ e3R 4 5 (s.val + 1)) * ((-1 : ℂ) ^ (k.val + 1))) •
            e3L 4 5 (k.val + 1) := by
        conv_lhs => rw [hexp]
        rw [mulVec_sum]; apply Finset.sum_congr rfl; intro k _
        rw [mulVec_smul, embed12_swapOp_e3L_n4_J1 k, smul_smul, mul_comm]
      rw [hinner, mulVec_sum, dotProduct_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
      change ((-1 : ℂ) ^ (s.val + 1)) * (((-1 : ℂ) ^ (r.val + 1)) *
        ((star (e3L 4 5 (k.val + 1)) ⬝ᵥ e3R 4 5 (s.val + 1)) * ((-1 : ℂ) ^ (k.val + 1)) *
          (star (e3L 4 5 (r.val + 1)) ⬝ᵥ e3R 4 5 (k.val + 1)))) = _
      dsimp only [F, F_n4_J1_phys]; rw [F_n4_J1_phys_cast, F_n4_J1_phys_cast]; ring
    rw [← hW2, hW1]; simp
  -- From `hP_cycle`: `F 0 0 + F 1 1 + F 2 2 = 1`!
  have htrF : F 0 0 + F 1 1 + F 2 2 = 1 := by
    set P : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![-1, (1 : ℝ), -1]
    have hP2 : P * P = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [P, mul_apply, Fin.sum_univ_three]
    have h1 : Matrix.trace (P * (F * P * F) * P) = Matrix.trace (-F) := congrArg Matrix.trace hP_cycle
    have hL : Matrix.trace (P * (F * P * F) * P) = -1 := by
      calc Matrix.trace (P * (F * P * F) * P)
          = Matrix.trace (P * (P * (F * P * F))) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((P * P) * (F * P * F)) := by rw [← Matrix.mul_assoc]
        _ = Matrix.trace (F * P * F) := by rw [hP2, Matrix.one_mul]
        _ = Matrix.trace (F * (F * P)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((F * F) * P) := by rw [← Matrix.mul_assoc]
        _ = Matrix.trace P := by rw [hF2, Matrix.one_mul]
        _ = -1 := by simp [P, Matrix.trace, Fin.sum_univ_three]
    rw [hL, Matrix.trace_neg] at h1
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h1
    linarith
  -- Step 5: Compute `F 0 0, F 1 1, F 2 2` directly from `hP_cycle` + `hF2` + `hFT` + `hT_diag`!!
  -- WAIT A SECOND!! We don't even need `T 0 2 = 0`! Let's check:
  -- `hP_cycle` says `P * (F * P * F) * P = -F`!
  -- Look at the `(1, 1)` entry of `hP_cycle` (`P = diag(-1, 1, -1)`):
  --   `P_11 * (-F_10^2 + F_11^2 - F_12^2) * P_11 = -F_11`
  --   Since `F_10^2 + F_11^2 + F_12^2 = 1`, `-F_10^2 + F_11^2 - F_12^2 = 2 F_11^2 - 1`!
  --   SO **`2 F_11^2 + F_11 - 1 = 0`** ⇒ **`F_11 ∈ {1/2, -1}`**!!
  -- Look at `T 1 1 = 7`: `12 F_10^2 + 6 F_11^2 + 2 F_12^2 = 7`!
  --   If `F_11 = -1`, then `F_10 = F_12 = 0` so `T 1 1 = 6 ≠ 7`!!
  --   THEREFORE **`F_11 = 1/2`**!!
  -- Now substitute `F_11 = 1/2` into `F_10^2 + F_11^2 + F_12^2 = 1` and `12 F_10^2 + 6 F_11^2 + 2 F_12^2 = 7`:
  --   `F_10^2 + F_12^2 = 3/4` and `12 F_10^2 + 2 F_12^2 = 11/2`
  --   ⇒ `10 F_10^2 = 4` ⇒ **`F_10^2 = 2/5`**, **`F_12^2 = 7/20`**!!
  -- Now look at `F_00^2 + F_01^2 + F_02^2 = 1` and `12 F_00^2 + 6 F_01^2 + 2 F_02^2 = 4` (`T 0 0 = 4`):
  --   Since `F_01 = F_10` (`F_01^2 = 2/5`), we get:
  --   `F_00^2 + F_02^2 = 3/5` and `12 F_00^2 + 2 F_02^2 = 4 - 12/5 = 8/5`
  --   ⇒ `10 F_00^2 = 2/5` ⇒ **`F_00^2 = 1/25`**, **`F_02^2 = 14/25`**!!
  -- Now look at `F_20^2 + F_21^2 + F_22^2 = 1` (`F_20 = F_02, F_21 = F_12`):
  --   `F_22^2 = 1 - 14/25 - 7/20 = 9/100` ⇒ **`F_22^2 = 9/100`**!!
  -- FINALLY, `F_00 + F_11 + F_22 = 1` with `F_11 = 1/2`, `F_00 = ±1/5`, `F_22 = ±3/10`:
  --   `F_00 + F_22 = 1/2` ⇒ ONLY **`F_00 = 1/5` AND `F_22 = 3/10`**!!
  -- OH!! MY!! GOD!! ZERO DOUBLE-COMMUTATOR NEEDED FOR `n = 4, J = 1` — JUST 15 LINES OF `linarith`!!
  have hsym01 : F 0 1 = F 1 0 := by have := congrFun (congrFun hFT 1) 0; simpa [transpose_apply] using this
  have hsym02 : F 0 2 = F 2 0 := by have := congrFun (congrFun hFT 2) 0; simpa [transpose_apply] using this
  have hsym12 : F 1 2 = F 2 1 := by have := congrFun (congrFun hFT 2) 1; simpa [transpose_apply] using this
  have hrow0 : F 0 0 ^ 2 + F 0 1 ^ 2 + F 0 2 ^ 2 = 1 := by
    have := congrFun (congrFun hF2 0) 0
    simp only [mul_apply, Fin.sum_univ_three, one_apply_eq] at this
    rw [← hsym01, ← hsym02] at this; linarith
  have hrow1 : F 1 0 ^ 2 + F 1 1 ^ 2 + F 1 2 ^ 2 = 1 := by
    have := congrFun (congrFun hF2 1) 1
    simp only [mul_apply, Fin.sum_univ_three, one_apply_eq] at this
    rw [hsym01, ← hsym12] at this; linarith
  have hrow2 : F 2 0 ^ 2 + F 2 1 ^ 2 + F 2 2 ^ 2 = 1 := by
    have := congrFun (congrFun hF2 2) 2
    simp only [mul_apply, Fin.sum_univ_three, one_apply_eq] at this
    rw [hsym02, hsym12] at this; linarith
  have hT0 : 12 * F 0 0 ^ 2 + 6 * F 0 1 ^ 2 + 2 * F 0 2 ^ 2 = 4 := by
    have h := hT_diag.1
    dsimp only [T, D] at h
    rw [mul_apply] at h
    simp only [Matrix.mul_diagonal, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    rw [← hsym01, ← hsym02] at h; linear_combination h
  have hT1 : 12 * F 1 0 ^ 2 + 6 * F 1 1 ^ 2 + 2 * F 1 2 ^ 2 = 7 := by
    have h := hT_diag.2.1
    dsimp only [T, D] at h
    rw [mul_apply] at h
    simp only [Matrix.mul_diagonal, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    rw [hsym01, ← hsym12] at h; linear_combination h
  have hP11 : -F 1 0 ^ 2 + F 1 1 ^ 2 - F 1 2 ^ 2 = -F 1 1 := by
    have h := congrFun (congrFun hP_cycle 1) 1
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_apply] at h
    simp only [Matrix.mul_diagonal, Matrix.neg_apply, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    rw [hsym01, ← hsym12] at h; linear_combination h
  have hF11 : F 1 1 = 1 / 2 := by
    have hquad : (2 * F 1 1 - 1) * (F 1 1 + 1) = 0 := by linear_combination hrow1 + hP11
    rcases mul_eq_zero.mp hquad with h | h
    · linarith
    · exfalso
      have h1 : F 1 1 = -1 := by linarith
      have h1sq : F 1 1 ^ 2 = 1 := by rw [h1]; norm_num
      have h0 : F 1 0 ^ 2 + F 1 2 ^ 2 = 0 := by linarith
      have h10 : F 1 0 ^ 2 = 0 := by linarith [sq_nonneg (F 1 0), sq_nonneg (F 1 2)]
      have h12 : F 1 2 ^ 2 = 0 := by linarith [sq_nonneg (F 1 0), sq_nonneg (F 1 2)]
      linarith
  have hF11_sq : F 1 1 ^ 2 = 1 / 4 := by rw [hF11]; norm_num
  have h10 : F 1 0 ^ 2 = 2 / 5 := by linarith
  have h12 : F 1 2 ^ 2 = 7 / 20 := by linarith
  have h01 : F 0 1 ^ 2 = 2 / 5 := by rw [hsym01]; exact h10
  have hF00_sq : F 0 0 ^ 2 = 1 / 25 := by linarith
  have h02 : F 0 2 ^ 2 = 14 / 25 := by linarith
  have h20 : F 2 0 ^ 2 = 14 / 25 := by rw [← hsym02]; exact h02
  have h21 : F 2 1 ^ 2 = 7 / 20 := by rw [← hsym12]; exact h12
  have hF22_sq : F 2 2 ^ 2 = 9 / 100 := by linarith
  have hF00_pm : F 0 0 = 1 / 5 ∨ F 0 0 = -1 / 5 := by
    have : (F 0 0 - 1 / 5) * (F 0 0 + 1 / 5) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  have hF22_pm : F 2 2 = 3 / 10 ∨ F 2 2 = -3 / 10 := by
    have : (F 2 2 - 3 / 10) * (F 2 2 + 3 / 10) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  rcases hF00_pm with h0 | h0 <;> rcases hF22_pm with h2 | h2
  · exact ⟨h0, hF11, h2⟩
  · linarith
  · linarith
  · linarith

/-- Projecting `PhysicalRC 4 h` onto the `n = 4, J = 1` three-site sector `H_{4, 5}`! -/
theorem physicalRC_to_blockRC_n4_J1 (a e : Fin 5 → ℝ)
    (hrc : reshetikhinD
      (embed12 4 (∑ j : Fin 5, (a ⟨4 - j.val, by omega⟩ : ℂ) • pairProj 4 j))
      (embed23 4 (∑ j : Fin 5, (a ⟨4 - j.val, by omega⟩ : ℂ) • pairProj 4 j)) =
      embed23 4 (∑ j : Fin 5, (e ⟨4 - j.val, by omega⟩ : ℂ) • pairProj 4 j) -
      embed12 4 (∑ j : Fin 5, (e ⟨4 - j.val, by omega⟩ : ℂ) • pairProj 4 j)) :
    BlockRC F_n4_J1_phys.mat ![a 1, a 2, a 3] ![e 1, e 2, e 3] := by
  have h12 : ∀ (f : Fin 5 → ℝ) (r : Fin 3),
      embed12 4 (∑ j : Fin 5, (f ⟨4 - j.val, by omega⟩ : ℂ) • pairProj 4 j) *ᵥ e3L 4 5 (r.val + 1) =
      ∑ k : Fin 3, ((diagonal ![f 1, f 2, f 3] k r : ℝ) : ℂ) • e3L 4 5 (k.val + 1) := by
    intro f r
    have hsum : embed12 4 (∑ j : Fin 5, (f ⟨4 - j.val, by omega⟩ : ℂ) • pairProj 4 j) =
        ∑ j : Fin 5, (f ⟨4 - j.val, by omega⟩ : ℂ) • embed12 4 (pairProj 4 j) := by
      ext ⟨x, y, z⟩ ⟨x', y', z'⟩
      simp only [embed12, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hz : z = z' <;> simp [hz]
    rw [hsum, Matrix.sum_mulVec]
    rw [Finset.sum_eq_single ⟨3 - r.val, by omega⟩]
    · rw [Matrix.smul_mulVec, embed12_pairProj_e3L_n4_J1 r ⟨3 - r.val, by omega⟩]
      have heq : (3 - r.val : ℕ) = 4 - (r.val + 1) := by omega
      simp only [Fin.val_mk, heq, ↓reduceIte, one_smul]
      rw [Finset.sum_eq_single r]
      · simp only [diagonal_apply_eq]; congr 2; fin_cases r <;> rfl
      · intro k _ hk; simp [diagonal_apply, hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro j _ hj
      rw [Matrix.smul_mulVec, embed12_pairProj_e3L_n4_J1 r j]
      have hne : j.val ≠ 3 - r.val := fun h => hj (Fin.ext h)
      simp [show 4 - (r.val + 1) = 3 - r.val by omega, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h23 : ∀ (f : Fin 5 → ℝ) (r : Fin 3),
      embed23 4 (∑ j : Fin 5, (f ⟨4 - j.val, by omega⟩ : ℂ) • pairProj 4 j) *ᵥ e3L 4 5 (r.val + 1) =
      ∑ k : Fin 3, (((F_n4_J1_phys.mat * diagonal ![f 1, f 2, f 3] * F_n4_J1_phys.mat) k r : ℝ) : ℂ) •
        e3L 4 5 (k.val + 1) := by
    intro f r
    set H := ∑ j : Fin 5, (f ⟨4 - j.val, by omega⟩ : ℂ) • pairProj 4 j
    have hH_swap : comm (swapOp 4) H = 0 := by
      apply sub_eq_zero.mpr; dsimp only [H]; rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [Matrix.mul_smul, Matrix.smul_mul, sub_eq_zero.mp (comm_swapOp_pairProj 4 j)]
    rw [← reverse3_mul_embed12_mul_reverse3 4 H hH_swap, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    change reverse3 4 *ᵥ (embed12 4 H *ᵥ e3R 4 5 (r.val + 1)) = _
    have hexp := e3L_n4_J1_expansion (e3R 4 5 (r.val + 1)) (S3p_mulVec_e3R_n4_J1 r) (S3z_mulVec_e3R_n4_J1 r)
    have hstep1 : embed12 4 H *ᵥ e3R 4 5 (r.val + 1) =
        ∑ m : Fin 3, ((star (e3L 4 5 (m.val + 1)) ⬝ᵥ e3R 4 5 (r.val + 1)) * ((![f 1, f 2, f 3] m : ℝ) : ℂ)) •
          e3L 4 5 (m.val + 1) := by
      conv_lhs => rw [hexp]
      rw [mulVec_sum]; apply Finset.sum_congr rfl; intro m _
      rw [mulVec_smul, h12 f m, Finset.sum_eq_single m]
      · simp only [diagonal_apply_eq, smul_smul, mul_comm]
      · intro k _ hk; simp [diagonal_apply, hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hstep1, mulVec_sum]
    have hstep2 : ∀ m : Fin 3,
        reverse3 4 *ᵥ (((star (e3L 4 5 (m.val + 1)) ⬝ᵥ e3R 4 5 (r.val + 1)) * ((![f 1, f 2, f 3] m : ℝ) : ℂ)) •
          e3L 4 5 (m.val + 1)) =
        ∑ k : Fin 3, ((star (e3L 4 5 (k.val + 1)) ⬝ᵥ e3R 4 5 (m.val + 1)) * ((![f 1, f 2, f 3] m : ℝ) : ℂ) *
          (star (e3L 4 5 (m.val + 1)) ⬝ᵥ e3R 4 5 (r.val + 1))) • e3L 4 5 (k.val + 1) := by
      intro m; rw [mulVec_smul]; change _ • e3R 4 5 (m.val + 1) = _
      have hexp_m := e3L_n4_J1_expansion (e3R 4 5 (m.val + 1)) (S3p_mulVec_e3R_n4_J1 m) (S3z_mulVec_e3R_n4_J1 m)
      conv_lhs => rw [hexp_m]
      rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro k _
      rw [smul_smul]; congr 1; ring
    simp_rw [hstep2]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [← Finset.sum_smul]; congr 1
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, F_n4_J1_phys, Complex.ofReal_sum, Complex.ofReal_mul,
      F_n4_J1_phys_cast]
    apply Finset.sum_congr rfl; intro m _; ring
  have hmul : ∀ {M N : Matrix (Site3 4) (Site3 4) ℂ} {X Y : Matrix (Fin 3) (Fin 3) ℝ},
      (∀ r, M *ᵥ e3L 4 5 (r.val + 1) = ∑ k, (X k r : ℂ) • e3L 4 5 (k.val + 1)) →
      (∀ r, N *ᵥ e3L 4 5 (r.val + 1) = ∑ k, (Y k r : ℂ) • e3L 4 5 (k.val + 1)) →
      ∀ r, (M * N) *ᵥ e3L 4 5 (r.val + 1) = ∑ k, (((X * Y) k r : ℝ) : ℂ) • e3L 4 5 (k.val + 1) := by
    intro M N X Y hM hN r
    rw [← mulVec_mulVec, hN r, mulVec_sum]
    have h1 : ∀ m : Fin 3, M *ᵥ ((Y m r : ℂ) • e3L 4 5 (m.val + 1)) =
        ∑ k : Fin 3, ((X k m : ℂ) * (Y m r : ℂ)) • e3L 4 5 (k.val + 1) := by
      intro m; rw [mulVec_smul, hM m, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro k _; rw [smul_smul, mul_comm]
    simp_rw [h1]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [← Finset.sum_smul]; congr 1; simp [mul_apply]
  have hadd : ∀ {M N : Matrix (Site3 4) (Site3 4) ℂ} {X Y : Matrix (Fin 3) (Fin 3) ℝ},
      (∀ r, M *ᵥ e3L 4 5 (r.val + 1) = ∑ k, (X k r : ℂ) • e3L 4 5 (k.val + 1)) →
      (∀ r, N *ᵥ e3L 4 5 (r.val + 1) = ∑ k, (Y k r : ℂ) • e3L 4 5 (k.val + 1)) →
      ∀ r, (M + N) *ᵥ e3L 4 5 (r.val + 1) = ∑ k, (((X + Y) k r : ℝ) : ℂ) • e3L 4 5 (k.val + 1) := by
    intro M N X Y hM hN r; rw [add_mulVec, hM r, hN r, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; rw [← add_smul]; simp
  have hsub : ∀ {M N : Matrix (Site3 4) (Site3 4) ℂ} {X Y : Matrix (Fin 3) (Fin 3) ℝ},
      (∀ r, M *ᵥ e3L 4 5 (r.val + 1) = ∑ k, (X k r : ℂ) • e3L 4 5 (k.val + 1)) →
      (∀ r, N *ᵥ e3L 4 5 (r.val + 1) = ∑ k, (Y k r : ℂ) • e3L 4 5 (k.val + 1)) →
      ∀ r, (M - N) *ᵥ e3L 4 5 (r.val + 1) = ∑ k, (((X - Y) k r : ℝ) : ℂ) • e3L 4 5 (k.val + 1) := by
    intro M N X Y hM hN r; rw [sub_mulVec, hM r, hN r, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; rw [← sub_smul]; simp
  have hcomm_mat := hsub (hmul (h12 a) (h23 a)) (hmul (h23 a) (h12 a))
  have hD_mat := hsub (hmul hcomm_mat (hadd (h12 a) (h23 a))) (hmul (hadd (h12 a) (h23 a)) hcomm_mat)
  have hR_mat := hsub (h23 e) (h12 e)
  unfold BlockRC reshetikhinD comm
  ext k r; apply Complex.ofReal_injective
  have hEq : (∑ m : Fin 3,
      ((((diagonal ![a 1, a 2, a 3] * (F_n4_J1_phys.mat * diagonal ![a 1, a 2, a 3] * F_n4_J1_phys.mat) -
          F_n4_J1_phys.mat * diagonal ![a 1, a 2, a 3] * F_n4_J1_phys.mat * diagonal ![a 1, a 2, a 3]) *
         (diagonal ![a 1, a 2, a 3] + F_n4_J1_phys.mat * diagonal ![a 1, a 2, a 3] * F_n4_J1_phys.mat) -
         (diagonal ![a 1, a 2, a 3] + F_n4_J1_phys.mat * diagonal ![a 1, a 2, a 3] * F_n4_J1_phys.mat) *
         (diagonal ![a 1, a 2, a 3] * (F_n4_J1_phys.mat * diagonal ![a 1, a 2, a 3] * F_n4_J1_phys.mat) -
          F_n4_J1_phys.mat * diagonal ![a 1, a 2, a 3] * F_n4_J1_phys.mat * diagonal ![a 1, a 2, a 3])) m r : ℝ) : ℂ) •
        e3L 4 5 (m.val + 1)) =
      ∑ m : Fin 3, (((F_n4_J1_phys.mat * diagonal ![e 1, e 2, e 3] * F_n4_J1_phys.mat -
        diagonal ![e 1, e 2, e 3]) m r : ℝ) : ℂ) • e3L 4 5 (m.val + 1) := by
    rw [← hD_mat r, ← hR_mat r]; exact congrArg (· *ᵥ e3L 4 5 (r.val + 1)) hrc
  have hdot := congrArg (star (e3L 4 5 (k.val + 1)) ⬝ᵥ ·) hEq
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at hdot
  rw [Finset.sum_eq_single k, Finset.sum_eq_single k] at hdot
  · rw [e3L_n4_J1_orthonormal k k, if_pos rfl, mul_one, mul_one] at hdot; exact hdot
  · intro m _ hm; rw [e3L_n4_J1_orthonormal k m, if_neg (Ne.symm hm), mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro m _ hm; rw [e3L_n4_J1_orthonormal k m, if_neg (Ne.symm hm), mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-! ### 4. Unconditional `physicalSpinRecouplingData` & Physical Theorem 1 -/

/-- Helper: extract real `SU(2)`-invariant auxiliary spectrum `e` from `PhysicalRC n h`
for any real `SU(2)`-invariant spectral Hamiltonian `h = ∑ j, lam_j P_j`. -/
lemma physicalRC_real_spectral_E (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (hrc : PhysicalRC n (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j)) :
    ∃ e : Fin (n + 1) → ℝ,
      reshetikhinD
        (embed12 n (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j))
        (embed23 n (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j)) =
      embed23 n (∑ j : Fin (n + 1), (e j : ℂ) • pairProj n j) -
      embed12 n (∑ j : Fin (n + 1), (e j : ℂ) • pairProj n j) := by
  set h := ∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j
  have hh_inv : IsSU2Invariant2 n h := by
    have hP_inv : ∀ j : Fin (n + 1), IsSU2Invariant2 n (pairProj n j) := by
      intro j
      rw [IsSU2Invariant2_iff_pmz]
      refine ⟨?_, comm_pairProj_S2m n j, ?_⟩
      · -- `comm (pairProj n j) (S2p n) = 0` from `comm_casimir2_S2p n`
        have hC := sub_eq_zero.mp (comm_casimir2_S2p n)
        have hlin : ∀ (a c : ℂ), (a • (casimir2 n - c • (1 : Matrix (Site2 n) (Site2 n) ℂ))) * S2p n =
            S2p n * (a • (casimir2 n - c • (1 : Matrix (Site2 n) (Site2 n) ℂ))) := by
          intro a c; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one, hC]
        have hprod : ∀ (L : List (Matrix (Site2 n) (Site2 n) ℂ)),
            (∀ M ∈ L, M * S2p n = S2p n * M) → L.prod * S2p n = S2p n * L.prod := by
          intro L hL; induction L with
          | nil => simp
          | cons A rest ih =>
            rw [List.prod_cons, Matrix.mul_assoc, ih (fun M hM => hL M (List.mem_cons_of_mem A hM)),
                ← Matrix.mul_assoc, hL A List.mem_cons_self, Matrix.mul_assoc]
        apply sub_eq_zero.mpr; unfold pairProj; apply hprod; intro M hM; rw [List.mem_map] at hM
        rcases hM with ⟨k, _, rfl⟩; exact hlin _ _
      · have hC := sub_eq_zero.mp (comm_casimir2_S2z n)
        have hlin : ∀ (a c : ℂ), (a • (casimir2 n - c • (1 : Matrix (Site2 n) (Site2 n) ℂ))) * S2z n =
            S2z n * (a • (casimir2 n - c • (1 : Matrix (Site2 n) (Site2 n) ℂ))) := by
          intro a c; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one, hC]
        have hprod : ∀ (L : List (Matrix (Site2 n) (Site2 n) ℂ)),
            (∀ M ∈ L, M * S2z n = S2z n * M) → L.prod * S2z n = S2z n * L.prod := by
          intro L hL; induction L with
          | nil => simp
          | cons A rest ih =>
            rw [List.prod_cons, Matrix.mul_assoc, ih (fun M hM => hL M (List.mem_cons_of_mem A hM)),
                ← Matrix.mul_assoc, hL A List.mem_cons_self, Matrix.mul_assoc]
        apply sub_eq_zero.mpr; unfold pairProj; apply hprod; intro M hM; rw [List.mem_map] at hM
        rcases hM with ⟨k, _, rfl⟩; exact hlin _ _
    dsimp only [h]
    refine ⟨?_, ?_, ?_⟩
    · simp only [comm, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro j _; rw [← smul_sub]; exact smul_eq_zero_of_right _ (hP_inv j).1
    · simp only [comm, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro j _; rw [← smul_sub]; exact smul_eq_zero_of_right _ (hP_inv j).2.1
    · simp only [comm, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro j _; rw [← smul_sub]; exact smul_eq_zero_of_right _ (hP_inv j).2.2
  have hh_herm : hᴴ = h := by
    dsimp only [h]; rw [conjTranspose_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [conjTranspose_smul, pairProj_conjTranspose]; simp
  rcases physicalRC_su2_hermitian_E n h hh_inv hh_herm hrc with ⟨E, hE_inv, hE_herm, hE_rc⟩
  rcases su2_invariant2_spectral_decomp n E hE_inv with ⟨μ, hE_eq⟩
  -- Since `Eᴴ = E` and `pairProj n j` are nonzero Hermitian orthogonal projections, each `μ j` is real!
  have hμ_real : ∀ j : Fin (n + 1), (μ j).im = 0 := by
    intro j
    have h1 : E * pairProj n j = μ j • pairProj n j := by
      rw [hE_eq, Matrix.sum_mul, Finset.sum_eq_single j]
      · rw [Matrix.smul_mul, pairProj_sq]
      · intro k _ hk; rw [Matrix.smul_mul, pairProj_orth n hk, smul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2 : (E * pairProj n j)ᴴ = pairProj n j * E := by
      rw [conjTranspose_mul, hE_herm, pairProj_conjTranspose]
    have h3 : pairProj n j * E = μ j • pairProj n j := by
      rw [hE_eq, Matrix.mul_sum, Finset.sum_eq_single j]
      · rw [Matrix.mul_smul, pairProj_sq]
      · intro k _ hk; rw [Matrix.mul_smul, pairProj_orth n (Ne.symm hk), smul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hstar : star (μ j) • pairProj n j = μ j • pairProj n j := by
      rw [← h3, ← h2, h1, conjTranspose_smul, pairProj_conjTranspose]
    have hP_ne : pairProj n j ≠ 0 := by
      intro hz
      have hcg := pairProj_mulVec_cgVec n j ⟨j, ⟨0, by omega⟩⟩
      simp only [hz, zero_mulVec, ↓reduceIte, one_smul] at hcg
      exact cgVec_ne_zero n ⟨j, ⟨0, by omega⟩⟩ hcg.symm
    have hsub : (star (μ j) - μ j) • pairProj n j = 0 := by rw [sub_smul, hstar, sub_self]
    have hconj : star (μ j) = μ j := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hP_ne)
    exact Complex.conj_eq_iff_im.mp hconj
  refine ⟨fun j => (μ j).re, ?_⟩
  have hE_real : E = ∑ j : Fin (n + 1), (((μ j).re : ℝ) : ℂ) • pairProj n j := by
    rw [hE_eq]; apply Finset.sum_congr rfl; intro j _
    congr 1; apply Complex.ext <;> simp [hμ_real j]
  rw [← hE_real]; exact hE_rc

/-- **Unconditional Physical `SpinRecouplingData n`** for all `n ≥ 1`, constructed solely from
the concrete spin-`S` (`n = 2S`) Hilbert space `V_S^{\otimes 3}`, KRS rational XXX fusion,
`Racah.recouplingF`, and `OrbitCorollaries`! -/
def physicalSpinRecouplingData (n : ℕ) (hn : 1 ≤ n) : SpinRecouplingData n := by
  -- Extract the exact rational XXX auxiliary spectrum `eXXX` from `physicalRC_familyIII n hn`!
  have hIII := physicalRC_familyIII n hn
  -- Normalize `familyIII n j = harmonic j` to deficit `aXXX i = n * (H_n - H_{n-i}) = (-n) * (harmonic (n - i)) + n * H_n`!
  have hIII_aff : PhysicalRC n (∑ j : Fin (n + 1),
      (((n : ℝ) * (harmonic n - harmonic j.val) : ℝ) : ℂ) • pairProj n j) := by
    have h1 := PhysicalRC.affine hIII (-(n : ℂ)) ((n : ℂ) * (harmonic n : ℂ))
    convert h1 using 1
    have hsum1 : (1 : Matrix (Site2 n) (Site2 n) ℂ) = ∑ j : Fin (n + 1), pairProj n j := (pairProj_sum n).symm
    conv_rhs => rw [hsum1, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [smul_smul, ← add_smul]; congr 1; simp only [familyIII]; push_cast; ring
  have heXXX_ex := physicalRC_real_spectral_E n (fun j => (n : ℝ) * (harmonic n - harmonic j.val)) hIII_aff
  let eXXX_j : Fin (n + 1) → ℝ := Classical.choose heXXX_ex
  have heXXX_rc : reshetikhinD
      (embed12 n (∑ j : Fin (n + 1), (((n : ℝ) * (harmonic n - harmonic j.val) : ℝ) : ℂ) • pairProj n j))
      (embed23 n (∑ j : Fin (n + 1), (((n : ℝ) * (harmonic n - harmonic j.val) : ℝ) : ℂ) • pairProj n j)) =
      embed23 n (∑ j : Fin (n + 1), (eXXX_j j : ℂ) • pairProj n j) -
      embed12 n (∑ j : Fin (n + 1), (eXXX_j j : ℂ) • pairProj n j) := Classical.choose_spec heXXX_ex
  refine
    { Fblock := fun d hd => physicalFblock n d hd
      hFblock := fun _ _ => rfl
      F_n4_J1 := fun _ => F_n4_J1_phys
      hF_n4_J1 := fun _ => F_n4_J1_phys_diag
      eXXX := fun i => eXXX_j ⟨n - i.val, by omega⟩
      hXXX_rc := fun k hk => by
        have hproj := physicalRC_to_blockRC n k hk
          (fun i => (n : ℝ) * (harmonic n - harmonic (n - i.val)))
          (fun i => eXXX_j ⟨n - i.val, by omega⟩)
          (by
            have h1 : ∀ j : Fin (n + 1), n - (n - j.val) = j.val := fun j => by omega
            simpa only [h1, Fin.eta] using heXXX_rc)
        exact hproj
      hXXX_res := fun k hk3 hkn ε hε0 hε1 => hXXX_res_physical n k hn hk3 hkn ε hε0 hε1
      hPerm_block_k := fun k hk3 hkn a e hrc ha he =>
        perm_block_k_of_cycle n k hk3 hkn (physicalFblock n k hkn) rfl (recouplingF_cycle n k hkn) a e hrc ha he
      hPerm_next_ge4 := fun k hk4 hkn a e hrc ha he =>
        perm_next_ge4_of_cycle n k hk4 hkn (physicalFblock n (k + 1) (by omega)) rfl
          (recouplingF_cycle n (k + 1) (by omega)) a e hrc ha he
      hPerm_k3_block4 := fun hn4 a e hrc ha0 ha1 ha2 he0 he1 he2 =>
        perm_k3_block4_of_cycle n hn4 (physicalFblock n 4 hn4) rfl (recouplingF_cycle n 4 hn4)
          a e hrc ha0 ha1 ha2 he0 he1 he2
      hPerm_block5_sign := fun hn5 a e hrc ha0 ha2 ha4 he0 he2 he4 =>
        perm_block5_sign_of_cycle n hn5 (physicalFblock n 5 hn5) rfl (recouplingF_cycle n 5 hn5)
          a e hrc ha0 ha2 ha4 he0 he2 he4
      hPerm_n6_block6 := fun hn6 a e hrc ha0 ha1 ha2 ha3 ha4 ha5 he0 he1 he2 he3 he4 he5 =>
        perm_n6_block6_of_cycle n hn6 (physicalFblock n 6 (by omega)) rfl (recouplingF_cycle n 6 (by omega))
          a e hrc ha0 ha1 ha2 ha3 ha4 ha5 he0 he1 he2 he3 he4 he5 }

/-- **UNCONDITIONAL PHYSICAL THEOREM 1 — NECESSITY (`AllSpin_Classification_Final.tex`, Theorem 1)**:
For EVERY positive spin `S = n/2` (`n ≥ 1`), EVERY nonconstant real `SU(2)`-invariant two-site
Hamiltonian `h = ∑_{j=0}^n λ_j P_j` satisfying the full three-site physical Reshetikhin condition
`PhysicalRC n h` on `V_S^{\otimes 3}` is affine-equivalent to one of the five families I–V
(`InFiveFamilies n lam`)! Zero abstract axioms, zero external assumptions. -/
theorem theorem1_physical_necessity (n : ℕ) (hn : 1 ≤ n) (lam : Fin (n + 1) → ℝ)
    (hnc : NonconstantSpec lam)
    (hrc : PhysicalRC n (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j)) :
    InFiveFamilies n lam := by
  rcases physicalRC_real_spectral_E n lam hrc with ⟨e_j, hE_rc⟩
  let a : Fin (n + 1) → ℝ := toDeficit lam
  let e : Fin (n + 1) → ℝ := toDeficit e_j
  have hrc_def : reshetikhinD
      (embed12 n (∑ j : Fin (n + 1), (a ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j))
      (embed23 n (∑ j : Fin (n + 1), (a ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j)) =
      embed23 n (∑ j : Fin (n + 1), (e ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j) -
      embed12 n (∑ j : Fin (n + 1), (e ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j) := by
    have h1 : ∀ (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)),
        toDeficit f ⟨n - j.val, by omega⟩ = f j := by
      intro f j; simp only [toDeficit]; congr 1; exact Fin.ext (by dsimp; omega)
    simpa only [a, e, h1] using hE_rc
  have hsat : SatisfiesAllBlocks (physicalSpinRecouplingData n hn) a e := by
    refine ⟨fun d hd => physicalRC_to_blockRC n d hd a e hrc_def, fun h4 => ?_⟩
    subst h4
    exact physicalRC_to_blockRC_n4_J1 a e hrc_def
  exact theorem1_necessity hn (physicalSpinRecouplingData n hn) lam e hnc hsat

/-- **UNCONDITIONAL PHYSICAL THEOREM 1 — SUFFICIENCY (Families I, II, III, IV on full `V_S^{\otimes 3}`)**:
For EVERY `n ≥ 1`, Families I, II, III, and IV satisfy `PhysicalRC n h` on the full three-site
Hilbert space `V_S^{\otimes 3}`. -/
theorem theorem1_physical_sufficiency_I_to_IV (n : ℕ) (hn : 1 ≤ n) :
    PhysicalRC n (∑ j : Fin (n + 1), (familyI n j : ℂ) • pairProj n j) ∧
    PhysicalRC n (∑ j : Fin (n + 1), (familyII n j : ℂ) • pairProj n j) ∧
    PhysicalRC n (∑ j : Fin (n + 1), (familyIII n j : ℂ) • pairProj n j) ∧
    PhysicalRC n (∑ j : Fin (n + 1), (familyIV n j : ℂ) • pairProj n j) := by
  have hI_eq : swapOp n = ∑ j : Fin (n + 1), (familyI n j : ℂ) • pairProj n j := by
    rw [swapOp_eq_sum_pairProj]
    apply Finset.sum_congr rfl; intro j _
    simp [familyI]
  have hIV_eq : singletProj n = ∑ j : Fin (n + 1), (familyIV n j : ℂ) • pairProj n j := by
    rw [← pairProj_zero_eq_singletProj, Finset.sum_eq_single 0]
    · simp [familyIV]
    · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [familyIV, this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hII_eq :
      ((((n + 1 : ℝ) / 2 - (-1 : ℝ) ^ n : ℝ) : ℂ) • swapOp n -
        (((-1 : ℝ) ^ n * (n + 1 : ℝ) : ℝ) : ℂ) • singletProj n) =
      ∑ j : Fin (n + 1), (familyII n j : ℂ) • pairProj n j := by
    rw [hI_eq, hIV_eq, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [smul_smul, smul_smul, ← sub_smul]
    congr 1
    simp only [familyI, familyII, familyIV]
    by_cases hj : j.val = 0 <;> simp [hj]
  have hII : PhysicalRC n (∑ j : Fin (n + 1), (familyII n j : ℂ) • pairProj n j) :=
    hII_eq ▸ physicalRC_familyII n hn
  exact ⟨hI_eq ▸ physicalRC_familyI n, hII, physicalRC_familyIII n hn, hIV_eq ▸ physicalRC_familyIV n⟩

end AllSpin
