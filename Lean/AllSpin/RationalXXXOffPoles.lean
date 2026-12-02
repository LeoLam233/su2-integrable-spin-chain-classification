import AllSpin.RationalXXXSufficiency
import Mathlib.Algebra.Polynomial.Roots

/-!
# Complex normalized braided rational XXX Yang–Baxter equation

The existing real-normalized solution is extended to every complex spectral parameter
off its actual poles, including removable zeros of the scalar used in KRS fusion.
No classification proof is changed. Matrix polynomial continuation is performed after
multiplication by the common channel denominator, not by the possibly vanishing
highest-weight fusion scalar.
-/

noncomputable section

open Matrix BigOperators Finset Polynomial

namespace AllSpin

/-- The denominator factors of the spectral expansion are nonzero. -/
def XXXOffPoles (n : ℕ) (z : ℂ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ n → (r : ℂ) - z ≠ 0

/-- Complex channel eigenvalue of the normalized braided rational XXX operator. -/
def rhoXXXComplex (n j : ℕ) (z : ℂ) : ℂ :=
  ∏ r ∈ Finset.Ico (j + 1) (n + 1), ((r : ℂ) + z) / ((r : ℂ) - z)

/-- Physical two-site normalized braided rational XXX operator. -/
def R_xxx_complex (n : ℕ) (z : ℂ) : Matrix (Site2 n) (Site2 n) ℂ :=
  ∑ j : Fin (n + 1), rhoXXXComplex n j z • pairProj n j

@[simp] theorem rhoXXXComplex_ofReal (n j : ℕ) (z : ℝ) :
    rhoXXXComplex n j (z : ℂ) = (rhoXXX n j z : ℂ) := by
  simp [rhoXXXComplex, rhoXXX]

@[simp] theorem R_xxx_complex_ofReal (n : ℕ) (z : ℝ) :
    R_xxx_complex n (z : ℂ) = R_xxx n z := by
  simp [R_xxx_complex, R_xxx]

private lemma rhoXXXComplex_step (n j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) (z : ℂ) :
    rhoXXXComplex n (j - 1) z =
      (((j : ℂ) + z) / ((j : ℂ) - z)) * rhoXXXComplex n j z := by
  unfold rhoXXXComplex
  have hi : Finset.Ico (j - 1 + 1) (n + 1) = insert j (Finset.Ico (j + 1) (n + 1)) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hi, Finset.prod_insert]
  simp

/-- Full complex spectral normalization of the raw fused polynomial. This identity does
not require division by the highest-weight eigenvalue, which can vanish at allowable parameters. -/
theorem R_braid_eq_cXXX_mul_Rxxx_complex (n : ℕ) (hn : 1 ≤ n) {z : ℂ}
    (hz : XXXOffPoles n z) :
    R_braid n (-z) = cXXX n (-z) • R_xxx_complex n z := by
  rcases su2_invariant2_spectral_decomp n (R_braid n (-z)) (R_braid_su2_invariant n hn _)
    with ⟨lam, hspec⟩
  have htop := R_braid_top_eigenvalue n (-z) lam hspec
  have hlam : ∀ (d : ℕ) (hd : d ≤ n),
      lam ⟨n - d, by omega⟩ = cXXX n (-z) * rhoXXXComplex n (n - d) z := by
    intro d
    induction d with
    | zero => intro _; simpa [rhoXXXComplex] using htop
    | succ d ih =>
      intro hd
      have hd' : d ≤ n := by omega
      have hj : 1 ≤ n - d := by omega
      have hratio := R_braid_eigenvalue_ratio n hn (-z) lam hspec (n - d) hj (by omega)
      have hidx : (⟨n - d - 1, by omega⟩ : Fin (n + 1)) = ⟨n - (d + 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx, ih hd'] at hratio
      have hden := hz (n - d) hj (by omega)
      have hrho := rhoXXXComplex_step n (n - d) hj (by omega) z
      have hsub : n - d - 1 = n - (d + 1) := by omega
      rw [hsub] at hrho
      apply mul_left_cancel₀ hden
      calc
        (((n - d : ℕ) : ℂ) - z) * lam ⟨n - (d + 1), by omega⟩ =
            (((n - d : ℕ) : ℂ) + z) * (cXXX n (-z) * rhoXXXComplex n (n - d) z) := by
              simpa only [sub_eq_add_neg, neg_neg] using hratio
        _ = (((n - d : ℕ) : ℂ) - z) * (cXXX n (-z) * rhoXXXComplex n (n - (d + 1)) z) := by
              rw [hrho]
              field_simp [hden]
  rw [hspec, R_xxx_complex, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j = ⟨n - (n - j.val), by omega⟩ := Fin.ext (by dsimp only; omega)
  have hval := hlam (n - j.val) (Nat.sub_le n j.val)
  have hsub : n - (n - j.val) = j.val := by omega
  rw [hj, hval, smul_smul]

/-- When the highest-weight scalar is nonzero, the normalized solution is the
raw fused operator divided by this scalar. At its removable zeros use the channel formula. -/
theorem R_xxx_complex_eq_normalized_fusion (n : ℕ) (hn : 1 ≤ n) {z : ℂ}
    (hz : XXXOffPoles n z) (hc : cXXX n (-z) ≠ 0) :
    R_xxx_complex n z = (cXXX n (-z))⁻¹ • R_braid n (-z) := by
  rw [R_braid_eq_cXXX_mul_Rxxx_complex n hn hz, smul_smul, inv_mul_cancel₀ hc, one_smul]

@[simp] theorem rhoXXXComplex_zero (n j : ℕ) : rhoXXXComplex n j 0 = 1 := by
  simpa only [Complex.ofReal_zero, rhoXXX_zero, Complex.ofReal_one] using
    rhoXXXComplex_ofReal n j 0

@[simp] theorem R_xxx_complex_zero (n : ℕ) : R_xxx_complex n 0 = 1 := by
  simpa [R_xxx_complex] using pairProj_sum n

/-- Complex derivative at the regular point, agreeing with the real derivative of the
legacy channel formula. -/
theorem hasDerivAt_rhoXXXComplex_zero (n j : ℕ) (hjn : j ≤ n) :
    HasDerivAt (rhoXXXComplex n j) (2 * ((harmonic n : ℂ) - (harmonic j : ℂ))) 0 := by
  have hfactor (r : ℕ) (hr : 1 ≤ r) :
      HasDerivAt (fun z : ℂ => ((r : ℂ) + z) / ((r : ℂ) - z)) (2 / (r : ℂ)) 0 := by
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hnum : HasDerivAt (fun z : ℂ => (r : ℂ) + z) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).const_add (r : ℂ)
    have hden : HasDerivAt (fun z : ℂ => (r : ℂ) - z) (-1) 0 := by
      simpa only [id_eq, zero_sub] using
        (hasDerivAt_const (0 : ℂ) (r : ℂ)).fun_sub (hasDerivAt_id (0 : ℂ))
    have hq := hnum.div hden (by simpa using hr0)
    convert hq using 1
    field_simp [hr0]
    ring
  suffices ∀ d : ℕ, HasDerivAt (rhoXXXComplex (j + d) j)
      (2 * ((harmonic (j + d) : ℂ) - (harmonic j : ℂ))) 0 by
    have hh := this (n - j)
    rw [show j + (n - j) = n by omega] at hh
    exact hh
  intro d
  induction d with
  | zero =>
    have hbase : rhoXXXComplex j j = fun _ : ℂ => (1 : ℂ) := by
      funext z
      simp [rhoXXXComplex]
    simpa [hbase] using (hasDerivAt_const (0 : ℂ) (1 : ℂ))
  | succ d ih =>
    have hIco : Finset.Ico (j + 1) (j + (d + 1) + 1) =
        insert (j + d + 1) (Finset.Ico (j + 1) (j + d + 1)) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hfun : rhoXXXComplex (j + (d + 1)) j = fun z : ℂ =>
        ((((j + d + 1 : ℕ) : ℂ) + z) / (((j + d + 1 : ℕ) : ℂ) - z)) *
          rhoXXXComplex (j + d) j z := by
      funext z
      rw [rhoXXXComplex, hIco, Finset.prod_insert (by simp)]
      rfl
    rw [hfun]
    have hp : (((j + d + 1 : ℕ) : ℂ) + 0) / (((j + d + 1 : ℕ) : ℂ) - 0) = 1 := by
      have hh : (((j + d + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (show j + d + 1 ≠ 0 by omega)
      rw [add_zero, sub_zero, div_self hh]
    have hh := (hfactor (j + d + 1) (by omega)).mul ih
    rw [rhoXXXComplex_zero, hp, mul_one, one_mul] at hh
    convert hh using 1
    rw [show j + (d + 1) = (j + d) + 1 by omega, harmonic_succ]
    push_cast
    ring

private lemma rhoXXXComplex_mul_neg (n j : ℕ) {z : ℂ}
    (hz : XXXOffPoles n z) (hneg : XXXOffPoles n (-z)) :
    rhoXXXComplex n j z * rhoXXXComplex n j (-z) = 1 := by
  unfold rhoXXXComplex
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro r hr
  have hr1 : 1 ≤ r := by have := (Finset.mem_Ico.mp hr).1; omega
  have hrn : r ≤ n := by have := (Finset.mem_Ico.mp hr).2; omega
  have h₁ := hz r hr1 hrn
  have h₂ : (r : ℂ) + z ≠ 0 := by simpa only [sub_neg_eq_add] using hneg r hr1 hrn
  rw [show (r : ℂ) + -z = (r : ℂ) - z by ring, sub_neg_eq_add]
  field_simp [h₁, h₂]

/-- Rational inversion identity at parameters where both evaluations are finite. -/
theorem R_xxx_complex_mul_neg (n : ℕ) {z : ℂ}
    (hz : XXXOffPoles n z) (hneg : XXXOffPoles n (-z)) :
    R_xxx_complex n z * R_xxx_complex n (-z) = 1 := by
  unfold R_xxx_complex
  rw [Finset.sum_mul]
  calc
    _ = ∑ j : Fin (n + 1), (rhoXXXComplex n j z * rhoXXXComplex n j (-z)) • pairProj n j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · rw [Matrix.smul_mul, Matrix.mul_smul, pairProj_sq, smul_smul]
      · intro k _ hkj
        rw [Matrix.smul_mul, Matrix.mul_smul, pairProj_orth n (Ne.symm hkj), smul_zero, smul_zero]
      · intro hj; exact absurd (Finset.mem_univ _) hj
    _ = 1 := by simp [rhoXXXComplex_mul_neg n _ hz hneg, pairProj_sum]

/-- Actual common spectral denominator, not the highest-weight fusion scalar. -/
def xxxDenominator (n : ℕ) : ℂ[X] :=
  ∏ r ∈ Finset.Icc 1 n, (C (r : ℂ) - X)

/-- Channel numerator after clearing the exact common denominator. -/
def xxxClearedChannel (n j : ℕ) : ℂ[X] :=
  (∏ r ∈ Finset.Icc (j + 1) n, (C (r : ℂ) + X)) *
  (∏ r ∈ Finset.Icc 1 j, (C (r : ℂ) - X))

theorem xxxOffPoles_of_im_ne_zero (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    XXXOffPoles n z := by
  intro r _ _
  apply sub_ne_zero.mpr
  intro h
  apply hz
  simpa using (congrArg Complex.im h).symm

theorem xxxDenominator_eval_ne_zero_iff (n : ℕ) (z : ℂ) :
    (xxxDenominator n).eval z ≠ 0 ↔ XXXOffPoles n z := by
  simp only [xxxDenominator, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, Finset.prod_ne_zero_iff, Finset.mem_Icc,
    XXXOffPoles]
  exact ⟨fun h r hr hrn => h r ⟨hr, hrn⟩, fun h r hr => h r hr.1 hr.2⟩

theorem xxxDenominator_eval_ne_zero (n : ℕ) {z : ℂ} (hz : XXXOffPoles n z) :
    (xxxDenominator n).eval z ≠ 0 := (xxxDenominator_eval_ne_zero_iff n z).mpr hz

private lemma eval_xxxClearedChannel (n j : ℕ) (hjn : j ≤ n) {z : ℂ} (hz : XXXOffPoles n z) :
    (xxxClearedChannel n j).eval z = (xxxDenominator n).eval z * rhoXXXComplex n j z := by
  simp only [xxxClearedChannel, xxxDenominator, rhoXXXComplex, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have hdisj : Disjoint (Finset.Icc 1 j) (Finset.Icc (j + 1) n) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rw [Finset.mem_Icc] at hr1 hr2
    omega
  have hunion : Finset.Icc 1 j ∪ Finset.Icc (j + 1) n = Finset.Icc 1 n := by
    ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hIco : Finset.Ico (j + 1) (n + 1) = Finset.Icc (j + 1) n := rfl
  rw [hIco, ← hunion, Finset.prod_union hdisj, Finset.prod_div_distrib]
  have hne : (∏ r ∈ Finset.Icc (j + 1) n, ((r : ℂ) - z)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr => hz r (by have := (Finset.mem_Icc.mp hr).1; omega)
      (Finset.mem_Icc.mp hr).2
  field_simp [hne]

/-- The denominator-cleared operator polynomial, using the chosen physical embedding. -/
def xxxClearedOn (n : ℕ)
    (embed : Matrix (Site2 n) (Site2 n) ℂ → Matrix (Site3 n) (Site3 n) ℂ) :
    Matrix (Site3 n) (Site3 n) ℂ[X] :=
  ∑ j : Fin (n + 1), xxxClearedChannel n j • (Polynomial.C.mapMatrix (embed (pairProj n j)))

/-- Entrywise polynomial evaluation as a ring homomorphism on square matrices. -/
def xxxPolynomialEval {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ℂ) :
    Matrix ι ι ℂ[X] →+* Matrix ι ι ℂ :=
  (Polynomial.evalRingHom z).mapMatrix

private def shiftMat {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ℂ) :
    Matrix ι ι ℂ[X] →+* Matrix ι ι ℂ[X] :=
  (Polynomial.compRingHom (X + C z)).mapMatrix

@[simp] private theorem evalMat_shiftMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s z : ℂ) (M : Matrix ι ι ℂ[X]) :
    xxxPolynomialEval s (shiftMat z M) = xxxPolynomialEval (s + z) M := by
  ext i j
  simp [xxxPolynomialEval, shiftMat]

@[simp] private theorem evalMat_C {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℂ) (M : Matrix ι ι ℂ) : xxxPolynomialEval s (Polynomial.C.mapMatrix M) = M := by
  ext i j
  simp [xxxPolynomialEval]

private theorem embed_sum12 (n : ℕ) {ι : Type*} (S : Finset ι)
    (f : ι → Matrix (Site2 n) (Site2 n) ℂ) :
    embed12 n (∑ i ∈ S, f i) = ∑ i ∈ S, embed12 n (f i) := by
  ext p q
  simp only [embed12, Matrix.of_apply, Matrix.sum_apply]
  split_ifs <;> simp

private theorem embed_sum23 (n : ℕ) {ι : Type*} (S : Finset ι)
    (f : ι → Matrix (Site2 n) (Site2 n) ℂ) :
    embed23 n (∑ i ∈ S, f i) = ∑ i ∈ S, embed23 n (f i) := by
  ext p q
  simp only [embed23, Matrix.of_apply, Matrix.sum_apply]
  split_ifs <;> simp

private lemma evalMat_xxxClearedOn (n : ℕ)
    (embed : Matrix (Site2 n) (Site2 n) ℂ → Matrix (Site3 n) (Site3 n) ℂ)
    (heSum : ∀ f : Fin (n + 1) → Matrix (Site2 n) (Site2 n) ℂ,
      embed (∑ j, f j) = ∑ j, embed (f j))
    (heSmul : ∀ (c : ℂ) (A : Matrix (Site2 n) (Site2 n) ℂ), embed (c • A) = c • embed A)
    {z : ℂ} (hz : XXXOffPoles n z) :
    xxxPolynomialEval z (xxxClearedOn n embed) = (xxxDenominator n).eval z • embed (R_xxx_complex n z) := by
  rw [xxxClearedOn, map_sum, R_xxx_complex, heSum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [heSmul, smul_smul, ← eval_xxxClearedChannel n j (Nat.lt_succ_iff.mp j.isLt) hz]
  ext p q
  simp [xxxPolynomialEval, smul_eq_mul]

private lemma xxxOffPoles_ofReal_lt_one (n : ℕ) {z : ℝ} (hz : z < 1) :
    XXXOffPoles n (z : ℂ) := by
  intro r hr _
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub]
  exact_mod_cast (sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hz hr')))

private lemma evalMat_eq_zero_of_real_Ioo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ[X])
    (h : ∀ x : ℝ, 0 < x → x < 1 / 4 → xxxPolynomialEval (x : ℂ) M = 0) :
    M = 0 := by
  apply Matrix.ext
  intro i j
  change M i j = 0
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hInf : (Set.Ioo (0 : ℝ) (1 / 4)).Infinite := Set.Ioo_infinite (by norm_num)
  have hc : (Complex.ofReal '' Set.Ioo (0 : ℝ) (1 / 4)).Infinite :=
    hInf.image Complex.ofReal_injective.injOn
  refine hc.mono ?_
  rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
  exact congrArg (fun A : Matrix ι ι ℂ => A i j) (h x hx0 hx1)

/-- Denominator-cleared physical braided YBE on the whole complex plane, including the
formal evaluation of the cleared polynomials at poles. -/
theorem xxxCleared_ybe (n : ℕ) (hn : 1 ≤ n) (s z : ℂ) :
    xxxPolynomialEval s (xxxClearedOn n (embed12 n)) *
      xxxPolynomialEval (s + z) (xxxClearedOn n (embed23 n)) *
      xxxPolynomialEval z (xxxClearedOn n (embed12 n)) =
    xxxPolynomialEval z (xxxClearedOn n (embed23 n)) *
      xxxPolynomialEval (s + z) (xxxClearedOn n (embed12 n)) *
      xxxPolynomialEval s (xxxClearedOn n (embed23 n)) := by
  let A := xxxClearedOn n (embed12 n)
  let B := xxxClearedOn n (embed23 n)
  have hrect : ∀ x y : ℝ, 0 < x → x < 1/4 → 0 < y → y < 1/4 →
      xxxPolynomialEval (x : ℂ) A * xxxPolynomialEval ((x : ℂ) + (y : ℂ)) B * xxxPolynomialEval (y : ℂ) A =
      xxxPolynomialEval (y : ℂ) B * xxxPolynomialEval ((x : ℂ) + (y : ℂ)) A * xxxPolynomialEval (x : ℂ) B := by
    intro x y hx0 hx1 hy0 hy1
    have hA (w : ℝ) (hw : w < 1) : xxxPolynomialEval (w : ℂ) A =
        (xxxDenominator n).eval (w : ℂ) • embed12 n (R_xxx n w) := by
      simpa [A] using evalMat_xxxClearedOn n (embed12 n)
        (embed_sum12 n Finset.univ) (embed12_smul n) (xxxOffPoles_ofReal_lt_one n hw)
    have hB (w : ℝ) (hw : w < 1) : xxxPolynomialEval (w : ℂ) B =
        (xxxDenominator n).eval (w : ℂ) • embed23 n (R_xxx n w) := by
      simpa [B] using evalMat_xxxClearedOn n (embed23 n)
        (embed_sum23 n Finset.univ) (embed23_smul n) (xxxOffPoles_ofReal_lt_one n hw)
    rw [← Complex.ofReal_add, hA x (by linarith), hB y (by linarith), hB (x+y) (by linarith),
      hA (x+y) (by linarith), hA y (by linarith), hB x (by linarith)]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [R_xxx_ybe_pos n hn hx0 hx1 hy0 hy1]
    congr 1
    ring
  have hstrip : ∀ x : ℂ, ∀ y : ℝ, 0 < y → y < 1/4 →
      xxxPolynomialEval x A * xxxPolynomialEval (x + (y : ℂ)) B * xxxPolynomialEval (y : ℂ) A =
      xxxPolynomialEval (y : ℂ) B * xxxPolynomialEval (x + (y : ℂ)) A * xxxPolynomialEval x B := by
    intro x y hy0 hy1
    let W := A * shiftMat y B * Polynomial.C.mapMatrix (xxxPolynomialEval y A) -
      Polynomial.C.mapMatrix (xxxPolynomialEval y B) * shiftMat y A * B
    have hW : W = 0 := by
      apply evalMat_eq_zero_of_real_Ioo
      intro t ht0 ht1
      simp only [W, map_sub, map_mul, evalMat_C, evalMat_shiftMat]
      exact sub_eq_zero.mpr (hrect t y ht0 ht1 hy0 hy1)
    have he := congrArg (xxxPolynomialEval x) hW
    simpa only [W, map_sub, map_zero, map_mul, evalMat_C, evalMat_shiftMat, sub_eq_zero] using he
  let V := Polynomial.C.mapMatrix (xxxPolynomialEval s A) * shiftMat s B * A -
    B * shiftMat s A * Polynomial.C.mapMatrix (xxxPolynomialEval s B)
  have hV : V = 0 := by
    apply evalMat_eq_zero_of_real_Ioo
    intro t ht0 ht1
    simp only [V, map_sub, map_mul, evalMat_C, evalMat_shiftMat]
    rw [add_comm (t : ℂ) s]
    exact sub_eq_zero.mpr (hstrip s t ht0 ht1)
  have he := congrArg (xxxPolynomialEval z) hV
  simpa only [V, A, B, map_sub, map_zero, map_mul, evalMat_C, evalMat_shiftMat,
    add_comm z s, sub_eq_zero] using he

/-- The normalized complex rational braided YBE everywhere its three arguments are
finite. No exclusion of zeros of the raw fusion normalization is imposed. -/
theorem R_xxx_complex_ybe (n : ℕ) (hn : 1 ≤ n) {s z : ℂ}
    (hs : XXXOffPoles n s) (hz : XXXOffPoles n z) (hsz : XXXOffPoles n (s + z)) :
    embed12 n (R_xxx_complex n s) * embed23 n (R_xxx_complex n (s + z)) *
      embed12 n (R_xxx_complex n z) =
    embed23 n (R_xxx_complex n z) * embed12 n (R_xxx_complex n (s + z)) *
      embed23 n (R_xxx_complex n s) := by
  have hA {w : ℂ} (hw : XXXOffPoles n w) : xxxPolynomialEval w (xxxClearedOn n (embed12 n)) =
      (xxxDenominator n).eval w • embed12 n (R_xxx_complex n w) :=
    evalMat_xxxClearedOn n (embed12 n) (embed_sum12 n Finset.univ) (embed12_smul n) hw
  have hB {w : ℂ} (hw : XXXOffPoles n w) : xxxPolynomialEval w (xxxClearedOn n (embed23 n)) =
      (xxxDenominator n).eval w • embed23 n (R_xxx_complex n w) :=
    evalMat_xxxClearedOn n (embed23 n) (embed_sum23 n Finset.univ) (embed23_smul n) hw
  have h := xxxCleared_ybe n hn s z
  rw [hA hs, hB hsz, hA hz, hB hz, hA hsz, hB hs] at h
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at h
  rw [show (xxxDenominator n).eval z * ((xxxDenominator n).eval (s + z) *
    (xxxDenominator n).eval s) = (xxxDenominator n).eval s *
      ((xxxDenominator n).eval (s + z) * (xxxDenominator n).eval z) by ring] at h
  exact smul_right_injective _
    (mul_ne_zero (xxxDenominator_eval_ne_zero n hs)
      (mul_ne_zero (xxxDenominator_eval_ne_zero n hsz) (xxxDenominator_eval_ne_zero n hz))) h

/-- Compatibility with the original real-normalized operator at all real parameters off poles. -/
theorem R_xxx_ybe_offPoles (n : ℕ) (hn : 1 ≤ n) {s z : ℝ}
    (hs : XXXOffPoles n (s : ℂ)) (hz : XXXOffPoles n (z : ℂ))
    (hsz : XXXOffPoles n ((s + z : ℝ) : ℂ)) :
    embed12 n (R_xxx n s) * embed23 n (R_xxx n (s + z)) * embed12 n (R_xxx n z) =
    embed23 n (R_xxx n z) * embed12 n (R_xxx n (s + z)) * embed23 n (R_xxx n s) := by
  simpa only [← Complex.ofReal_add, R_xxx_complex_ofReal] using
    R_xxx_complex_ybe n hn hs hz (by simpa only [Complex.ofReal_add] using hsz)

end AllSpin
