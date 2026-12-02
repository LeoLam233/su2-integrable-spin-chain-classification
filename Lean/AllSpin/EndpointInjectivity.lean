import AllSpin.PhysicalChain
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# AllSpin.EndpointInjectivity

Concrete physical formalization of Appendix B Sections 1 & 2 (`AllSpin_Classification_Final.tex`,
lines 499–526) on the actual spin-`S` (`n = 2S ≥ 1`) Hilbert space `V_S ≅ ℂ^{n+1}`:

1. **Adjoint `sl_2` decomposition `M_{n+1}(ℂ) = ⨁_{l=0}^n W_l`**:
   - `adCas1 n`: the adjoint Casimir operator on `Matrix (Fin (n+1)) (Fin (n+1)) ℂ`.
   - `Wl n l`: the `l(l+1)` eigenspace of `adCas1 n`, proved to have dimension `2l + 1`,
     spanned by `adSmPow n m (SpMat n ^ l)` (`0 ≤ m ≤ 2l`), irreducible under `ad(sl_2)`,
     with `W_0 = ℂ • 1`, `W_1 = span{Sz, Sp, Sm}`, and explicit Lagrange projection `projWl n l`.
   - Schur's lemma on `W_m → W_l` (`ad_intertwiner_zero_of_ne`, `ad_intertwiner_scalar_of_eq`).
2. **C01 (`commutant_Wl_scalar`, `endpoint_comm_injective_left`, `endpoint_comm_injective_right`)**:
   - Exact Appendix B lines 506–510 via `trace_Sz_comm_Sp_pow` and `projWl n 1`.
3. **C02 (`two_site_constraint_physical`, `two_site_constraint_physical_ring`)**:
   - Exact Appendix B lines 512–526: `[X_i, h_{i+1}] = [h_i, X_{i+1}]` (`X_i ∈ M_0 ⊗ M_0`)
     forces `X_i = b • h₀` with one site-independent scalar `b : ℂ` (on both `ℤ` and `ZMod N`).
4. **Two-site `SU(2)`-invariant symmetry (`su2_invariant2_symmetric`)**:
   - Every `SU(2)`-invariant two-site operator `Y` is a linear combination of `pairProj n j`
     and hence satisfies `Yᵀ = Y`.
-/

noncomputable section

open Matrix BigOperators Finset

namespace AllSpin

abbrev Mat1 (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
abbrev Mat2 (n : ℕ) := Matrix (Site2 n) (Site2 n) ℂ

/-! ### 1. Adjoint `sl_2` Representation & Casimir Decomposition `M_{n+1}(ℂ) = ⨁_{l=0}^n W_l` -/

/-- The 1-site adjoint Casimir operator `adCas1 n = ad(Sx)² + ad(Sy)² + ad(Sz)²`. -/
def adCas1 (n : ℕ) : Mat1 n →ₗ[ℂ] Mat1 n :=
  adCasimir (SxMat n) (SyMat n) (SzMat n)

/-- Linear map `X ↦ [S, X]` on `Mat1 n`. -/
def adOp {n : ℕ} (S : Mat1 n) : Mat1 n →ₗ[ℂ] Mat1 n where
  toFun X := comm S X
  map_add' X Y := by simp only [comm, mul_add, add_mul]; abel
  map_smul' c X := by simp only [comm, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- Iterated `ad(S^-)^m(X)`. -/
def adSmPow (n : ℕ) : ℕ → Mat1 n → Mat1 n
  | 0, X => X
  | m + 1, X => comm (SmMat n) (adSmPow n m X)

lemma SxMat_eq_pm (n : ℕ) : SxMat n = (1 / 2 : ℂ) • (SpMat n + SmMat n) := by
  simp [SxMat]

lemma SyMat_eq_pm (n : ℕ) : SyMat n = (1 / (2 * Complex.I)) • (SpMat n - SmMat n) := by
  simp [SyMat]

lemma ad_jacobi {R : Type*} [Ring R] (A B X : R) :
    comm A (comm B X) - comm B (comm A X) = comm (comm A B) X := by
  simp only [comm]; noncomm_ring

lemma adCas1_eq_pm (n : ℕ) (X : Mat1 n) :
    adCas1 n X = comm (SzMat n) (comm (SzMat n) X) +
      (1 / 2 : ℂ) • (comm (SpMat n) (comm (SmMat n) X) + comm (SmMat n) (comm (SpMat n) X)) := by
  change comm (SxMat n) (comm (SxMat n) X) + comm (SyMat n) (comm (SyMat n) X) +
      comm (SzMat n) (comm (SzMat n) X) = _
  rw [SxMat_eq_pm n, SyMat_eq_pm n]
  have h1 : ∀ (c : ℂ) (A B : Mat1 n),
      comm (c • A) (comm (c • A) B) = (c * c) • comm A (comm A B) := by
    intro c A B
    simp only [comm, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, ← smul_sub]
  rw [h1, h1]
  have hc1 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by norm_num
  have hc2 : (1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) = -(1 / 4 : ℂ) := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h4 : (2 * Complex.I) * (2 * Complex.I) = -4 := by linear_combination 4 * hI2
    calc (1 / (2 * Complex.I)) * (1 / (2 * Complex.I))
        = 1 / ((2 * Complex.I) * (2 * Complex.I)) := by ring
      _ = 1 / (-4 : ℂ) := by rw [h4]
      _ = -(1 / 4 : ℂ) := by ring
  rw [hc1, hc2]
  have hadd : comm (SpMat n + SmMat n) (comm (SpMat n + SmMat n) X) =
      comm (SpMat n) (comm (SpMat n) X) + comm (SpMat n) (comm (SmMat n) X) +
      comm (SmMat n) (comm (SpMat n) X) + comm (SmMat n) (comm (SmMat n) X) := by
    simp only [comm]; noncomm_ring
  have hsub : comm (SpMat n - SmMat n) (comm (SpMat n - SmMat n) X) =
      comm (SpMat n) (comm (SpMat n) X) - comm (SpMat n) (comm (SmMat n) X) -
      comm (SmMat n) (comm (SpMat n) X) + comm (SmMat n) (comm (SmMat n) X) := by
    simp only [comm]; noncomm_ring
  rw [hadd, hsub]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma adCas1_eq_lower (n : ℕ) (X : Mat1 n) :
    adCas1 n X = comm (SzMat n) (comm (SzMat n) X) + comm (SzMat n) X +
      comm (SmMat n) (comm (SpMat n) X) := by
  rw [adCas1_eq_pm]
  have hpm : comm (SpMat n) (comm (SmMat n) X) =
      comm (SmMat n) (comm (SpMat n) X) + (2 : ℂ) • comm (SzMat n) X := by
    have hj := ad_jacobi (SpMat n) (SmMat n) X
    rw [comm_Sp_Sm] at hj
    have h2 : comm ((2 : ℂ) • SzMat n) X = (2 : ℂ) • comm (SzMat n) X := by
      simp only [comm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    rw [h2] at hj
    exact eq_add_of_sub_eq' hj
  rw [hpm]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma adCas1_comm_adSz (n : ℕ) (X : Mat1 n) :
    adCas1 n (comm (SzMat n) X) = comm (SzMat n) (adCas1 n X) := by
  rw [adCas1_eq_lower, adCas1_eq_lower]
  have h1 : comm (SpMat n) (comm (SzMat n) X) = comm (SzMat n) (comm (SpMat n) X) - comm (SpMat n) X := by
    have h := ad_jacobi (SzMat n) (SpMat n) X
    rw [comm_Sz_Sp] at h
    calc comm (SpMat n) (comm (SzMat n) X)
        = comm (SzMat n) (comm (SpMat n) X) - (comm (SzMat n) (comm (SpMat n) X) - comm (SpMat n) (comm (SzMat n) X)) := by abel
      _ = comm (SzMat n) (comm (SpMat n) X) - comm (SpMat n) X := by rw [h]
  have h2 : comm (SmMat n) (comm (SzMat n) (comm (SpMat n) X)) =
      comm (SzMat n) (comm (SmMat n) (comm (SpMat n) X)) + comm (SmMat n) (comm (SpMat n) X) := by
    have := ad_jacobi (SmMat n) (SzMat n) (comm (SpMat n) X)
    have hms : comm (SmMat n) (SzMat n) = SmMat n := by
      rw [comm_flip, comm_Sz_Sm, neg_neg]
    rw [hms] at this
    exact eq_add_of_sub_eq' this
  rw [h1]
  have hlin : comm (SmMat n) (comm (SzMat n) (comm (SpMat n) X) - comm (SpMat n) X) =
      comm (SmMat n) (comm (SzMat n) (comm (SpMat n) X)) - comm (SmMat n) (comm (SpMat n) X) := by
    simp only [comm, mul_sub, sub_mul]; abel
  rw [hlin, h2]
  have hadd : comm (SzMat n) (comm (SzMat n) (comm (SzMat n) X) + comm (SzMat n) X +
      comm (SmMat n) (comm (SpMat n) X)) =
      comm (SzMat n) (comm (SzMat n) (comm (SzMat n) X)) + comm (SzMat n) (comm (SzMat n) X) +
      comm (SzMat n) (comm (SmMat n) (comm (SpMat n) X)) := by
    simp only [comm, mul_add, add_mul]; abel
  rw [hadd]; abel

lemma adCas1_comm_adSp (n : ℕ) (X : Mat1 n) :
    adCas1 n (comm (SpMat n) X) = comm (SpMat n) (adCas1 n X) := by
  rw [adCas1_eq_lower, adCas1_eq_lower]
  have hzp : ∀ Y : Mat1 n, comm (SzMat n) (comm (SpMat n) Y) =
      comm (SpMat n) (comm (SzMat n) Y) + comm (SpMat n) Y := by
    intro Y; have := ad_jacobi (SzMat n) (SpMat n) Y; rw [comm_Sz_Sp] at this
    exact eq_add_of_sub_eq' this
  have hmp : ∀ Y : Mat1 n, comm (SmMat n) (comm (SpMat n) Y) =
      comm (SpMat n) (comm (SmMat n) Y) - (2 : ℂ) • comm (SzMat n) Y := by
    intro Y; have := ad_jacobi (SpMat n) (SmMat n) Y; rw [comm_Sp_Sm] at this
    have h2 : comm ((2 : ℂ) • SzMat n) Y = (2 : ℂ) • comm (SzMat n) Y := by
      simp only [comm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    rw [h2] at this
    exact eq_sub_of_add_eq (by rw [← this]; abel)
  rw [hzp X]
  have hlin1 : comm (SzMat n) (comm (SpMat n) (comm (SzMat n) X) + comm (SpMat n) X) =
      comm (SzMat n) (comm (SpMat n) (comm (SzMat n) X)) + comm (SzMat n) (comm (SpMat n) X) := by
    simp only [comm, mul_add, add_mul]; abel
  rw [hlin1, hzp (comm (SzMat n) X), hzp X, hmp (comm (SpMat n) X), hzp X]
  have hadd : comm (SpMat n) (comm (SzMat n) (comm (SzMat n) X) + comm (SzMat n) X +
      comm (SmMat n) (comm (SpMat n) X)) =
      comm (SpMat n) (comm (SzMat n) (comm (SzMat n) X)) + comm (SpMat n) (comm (SzMat n) X) +
      comm (SpMat n) (comm (SmMat n) (comm (SpMat n) X)) := by
    simp only [comm, mul_add, add_mul]; abel
  rw [hadd]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma adCas1_comm_adSm (n : ℕ) (X : Mat1 n) :
    adCas1 n (comm (SmMat n) X) = comm (SmMat n) (adCas1 n X) := by
  have h := congrArg Matrix.conjTranspose (adCas1_comm_adSp n Xᴴ)
  change (adCasimir (SxMat n) (SyMat n) (SzMat n) (comm (SpMat n) Xᴴ))ᴴ =
      (comm (SpMat n) (adCasimir (SxMat n) (SyMat n) (SzMat n) Xᴴ))ᴴ at h
  rw [adCasimir_conjTranspose _ _ _ (SxMat_conjTranspose n) (SyMat_conjTranspose n) (SzMat_conjTranspose n)] at h
  have hhc : ∀ Y : Mat1 n, (comm (SpMat n) Y)ᴴ = -comm (SmMat n) Yᴴ := by
    intro Y; simp only [comm, conjTranspose_sub, conjTranspose_mul, SpMat_conjTranspose]; abel
  rw [hhc, hhc, adCasimir_conjTranspose _ _ _ (SxMat_conjTranspose n) (SyMat_conjTranspose n) (SzMat_conjTranspose n),
      conjTranspose_conjTranspose] at h
  have hneg : adCas1 n (-comm (SmMat n) X) = -adCas1 n (comm (SmMat n) X) := map_neg (adCas1 n) _
  change adCas1 n (-comm (SmMat n) X) = -comm (SmMat n) (adCas1 n X) at h
  rw [hneg] at h
  exact neg_inj.mp h

lemma comm_Sp_Sp_pow (n l : ℕ) : comm (SpMat n) (SpMat n ^ l) = 0 := by
  simp only [comm, ← pow_succ', ← pow_succ, sub_self]

lemma adCas1_Sp_pow (n l : ℕ) :
    adCas1 n (SpMat n ^ l) = ((l : ℂ) * ((l : ℂ) + 1)) • (SpMat n ^ l) := by
  rw [adCas1_eq_lower, comm_Sp_Sp_pow, comm_Sz_Sp_pow]
  have h0 : comm (SmMat n) (0 : Mat1 n) = 0 := by simp [comm]
  rw [h0, add_zero]
  have h1 : comm (SzMat n) ((l : ℂ) • SpMat n ^ l) = (l : ℂ) • comm (SzMat n) (SpMat n ^ l) := by
    simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  rw [h1, comm_Sz_Sp_pow, smul_smul, ← add_smul]
  congr 1; ring

lemma comm_Sz_adSmPow (n l m : ℕ) :
    comm (SzMat n) (adSmPow n m (SpMat n ^ l)) = ((l : ℂ) - (m : ℂ)) • adSmPow n m (SpMat n ^ l) := by
  induction m with
  | zero => simp [adSmPow, comm_Sz_Sp_pow]
  | succ m ih =>
    simp only [adSmPow]
    have hj := ad_jacobi (SzMat n) (SmMat n) (adSmPow n m (SpMat n ^ l))
    rw [comm_Sz_Sm] at hj
    have h1 : comm (SzMat n) (comm (SmMat n) (adSmPow n m (SpMat n ^ l))) =
        comm (SmMat n) (comm (SzMat n) (adSmPow n m (SpMat n ^ l))) -
        comm (SmMat n) (adSmPow n m (SpMat n ^ l)) := by
      have hn : comm (-SmMat n) (adSmPow n m (SpMat n ^ l)) = -comm (SmMat n) (adSmPow n m (SpMat n ^ l)) := by
        simp only [comm, neg_mul, mul_neg]; abel
      rw [hn] at hj
      calc comm (SzMat n) (comm (SmMat n) (adSmPow n m (SpMat n ^ l)))
          = comm (SmMat n) (comm (SzMat n) (adSmPow n m (SpMat n ^ l))) +
            (comm (SzMat n) (comm (SmMat n) (adSmPow n m (SpMat n ^ l))) -
             comm (SmMat n) (comm (SzMat n) (adSmPow n m (SpMat n ^ l)))) := by abel
        _ = comm (SmMat n) (comm (SzMat n) (adSmPow n m (SpMat n ^ l))) -
            comm (SmMat n) (adSmPow n m (SpMat n ^ l)) := by rw [hj]; abel
    rw [h1, ih]
    have hsm : comm (SmMat n) (((l : ℂ) - (m : ℂ)) • adSmPow n m (SpMat n ^ l)) =
        ((l : ℂ) - (m : ℂ)) • comm (SmMat n) (adSmPow n m (SpMat n ^ l)) := by
      simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    rw [hsm]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

lemma comm_Sp_adSmPow (n l m : ℕ) :
    comm (SpMat n) (adSmPow n (m + 1) (SpMat n ^ l)) =
      (((m : ℂ) + 1) * (2 * (l : ℂ) - (m : ℂ))) • adSmPow n m (SpMat n ^ l) := by
  induction m with
  | zero =>
    simp only [adSmPow, Nat.cast_zero, zero_add, sub_zero, one_mul]
    have hj := ad_jacobi (SpMat n) (SmMat n) (SpMat n ^ l)
    rw [comm_Sp_Sm, comm_Sp_Sp_pow] at hj
    have h0 : comm (SmMat n) (0 : Mat1 n) = 0 := by simp [comm]
    rw [h0, sub_zero] at hj
    have h2 : comm ((2 : ℂ) • SzMat n) (SpMat n ^ l) = (2 : ℂ) • comm (SzMat n) (SpMat n ^ l) := by
      simp only [comm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    rw [hj, h2, comm_Sz_Sp_pow, smul_smul]
  | succ m ih =>
    change comm (SpMat n) (comm (SmMat n) (adSmPow n (m + 1) (SpMat n ^ l))) = _
    have hj := ad_jacobi (SpMat n) (SmMat n) (adSmPow n (m + 1) (SpMat n ^ l))
    rw [comm_Sp_Sm] at hj
    have h1 : comm (SpMat n) (comm (SmMat n) (adSmPow n (m + 1) (SpMat n ^ l))) =
        comm (SmMat n) (comm (SpMat n) (adSmPow n (m + 1) (SpMat n ^ l))) +
        (2 : ℂ) • comm (SzMat n) (adSmPow n (m + 1) (SpMat n ^ l)) := by
      have h2 : comm ((2 : ℂ) • SzMat n) (adSmPow n (m + 1) (SpMat n ^ l)) =
          (2 : ℂ) • comm (SzMat n) (adSmPow n (m + 1) (SpMat n ^ l)) := by
        simp only [comm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rw [h2] at hj
      exact eq_add_of_sub_eq' hj
    rw [h1, ih, comm_Sz_adSmPow]
    have hsm : comm (SmMat n) ((((m : ℂ) + 1) * (2 * (l : ℂ) - (m : ℂ))) • adSmPow n m (SpMat n ^ l)) =
        (((m : ℂ) + 1) * (2 * (l : ℂ) - (m : ℂ))) • adSmPow n (m + 1) (SpMat n ^ l) := by
      simp only [adSmPow, comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    rw [hsm, smul_smul, ← add_smul]
    congr 1; push_cast; ring

lemma adCas1_adSmPow (n l m : ℕ) :
    adCas1 n (adSmPow n m (SpMat n ^ l)) =
      ((l : ℂ) * ((l : ℂ) + 1)) • adSmPow n m (SpMat n ^ l) := by
  induction m with
  | zero => exact adCas1_Sp_pow n l
  | succ m ih =>
    simp only [adSmPow]
    rw [adCas1_comm_adSm, ih]
    simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma adSmPow_ne_zero (n l m : ℕ) (hln : l ≤ n) (hm : m ≤ 2 * l) :
    adSmPow n m (SpMat n ^ l) ≠ 0 := by
  induction m with
  | zero =>
    intro h0
    rcases Sp_pow_top_entry_pos n l hln with ⟨r, hr_pos, hr_eq⟩
    have := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨l, by omega⟩
    simp only [adSmPow, Matrix.zero_apply] at this
    rw [hr_eq] at this
    have hr0 : r = 0 := Complex.ofReal_eq_zero.mp this
    linarith
  | succ m ih =>
    intro h0
    have hsp := comm_Sp_adSmPow n l m
    rw [h0] at hsp
    have hzero : comm (SpMat n) (0 : Mat1 n) = 0 := by simp [comm]
    rw [hzero] at hsp
    have hcoeff : (((m : ℂ) + 1) * (2 * (l : ℂ) - (m : ℂ))) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast (show m + 1 ≠ 0 by omega)
      · have hlt : (m : ℝ) < 2 * (l : ℝ) := by exact_mod_cast (show m < 2 * l by omega)
        intro hc
        have hre := congrArg Complex.re hc
        simp at hre
        linarith
    exact ih (by omega) ((smul_eq_zero.mp hsp.symm).resolve_left hcoeff)

/-- The spin-`l` adjoint eigenspace `W_l = ker(adCas1 n - l(l+1) I) ⊆ M_{n+1}(ℂ)`. -/
def Wl (n l : ℕ) : Submodule ℂ (Mat1 n) :=
  LinearMap.ker (adCas1 n - ((l : ℂ) * ((l : ℂ) + 1)) • LinearMap.id)

lemma mem_Wl_iff (n l : ℕ) (X : Mat1 n) :
    X ∈ Wl n l ↔ adCas1 n X = ((l : ℂ) * ((l : ℂ) + 1)) • X := by
  simp only [Wl, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero]

lemma adSmPow_mem_Wl (n l m : ℕ) : adSmPow n m (SpMat n ^ l) ∈ Wl n l := by
  rw [mem_Wl_iff]; exact adCas1_adSmPow n l m

lemma Wl_closed_adSz (n l : ℕ) {X : Mat1 n} (hX : X ∈ Wl n l) :
    comm (SzMat n) X ∈ Wl n l := by
  rw [mem_Wl_iff] at hX ⊢
  rw [adCas1_comm_adSz, hX]
  simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma Wl_closed_adSp (n l : ℕ) {X : Mat1 n} (hX : X ∈ Wl n l) :
    comm (SpMat n) X ∈ Wl n l := by
  rw [mem_Wl_iff] at hX ⊢
  rw [adCas1_comm_adSp, hX]
  simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma Wl_closed_adSm (n l : ℕ) {X : Mat1 n} (hX : X ∈ Wl n l) :
    comm (SmMat n) X ∈ Wl n l := by
  rw [mem_Wl_iff] at hX ⊢
  rw [adCas1_comm_adSm, hX]
  simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma Wl_closed_conjTranspose (n l : ℕ) {X : Mat1 n} (hX : X ∈ Wl n l) :
    Xᴴ ∈ Wl n l := by
  rw [mem_Wl_iff] at hX ⊢
  change (adCasimir (SxMat n) (SyMat n) (SzMat n) Xᴴ) = _
  rw [← adCasimir_conjTranspose _ _ _ (SxMat_conjTranspose n) (SyMat_conjTranspose n) (SzMat_conjTranspose n)]
  change (adCas1 n X)ᴴ = _
  rw [hX, conjTranspose_smul]
  have hreal : star ((l : ℂ) * ((l : ℂ) + 1)) = (l : ℂ) * ((l : ℂ) + 1) := by simp
  rw [hreal]

lemma cas_eig_ne {l m : ℕ} (hlm : l ≠ m) :
    (l : ℂ) * ((l : ℂ) + 1) - (m : ℂ) * ((m : ℂ) + 1) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp at hre
  have hnat : l * (l + 1) = m * (m + 1) := by exact_mod_cast (sub_eq_zero.mp hre)
  rcases lt_trichotomy l m with hlt | heq | hgt
  · nlinarith
  · exact hlm heq
  · nlinarith

lemma Wl_hsInner_orth (n l m : ℕ) (hlm : l ≠ m) {X Y : Mat1 n}
    (hX : X ∈ Wl n l) (hY : Y ∈ Wl n m) : hsInner X Y = 0 := by
  rw [mem_Wl_iff] at hX hY
  have hsym := adCasimir_herm_symm (SxMat n) (SyMat n) (SzMat n)
    (SxMat_conjTranspose n) (SyMat_conjTranspose n) (SzMat_conjTranspose n) X Y
  change hsInner X (adCas1 n Y) = hsInner (adCas1 n X) Y at hsym
  rw [hX, hY] at hsym
  have hL : hsInner X (((m : ℂ) * ((m : ℂ) + 1)) • Y) = ((m : ℂ) * ((m : ℂ) + 1)) * hsInner X Y := by
    simp only [hsInner, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have hR : hsInner (((l : ℂ) * ((l : ℂ) + 1)) • X) Y = ((l : ℂ) * ((l : ℂ) + 1)) * hsInner X Y := by
    simp only [hsInner, conjTranspose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    congr 1; simp
  rw [hL, hR] at hsym
  have hdiff : ((m : ℂ) * ((m : ℂ) + 1) - (l : ℂ) * ((l : ℂ) + 1)) * hsInner X Y = 0 := by
    linear_combination hsym
  exact (mul_eq_zero.mp hdiff).resolve_left (cas_eig_ne hlm.symm)

/-- The `2l + 1` ladder vectors `{adSmPow n m (SpMat n ^ l) | m < 2l + 1}` are linearly independent. -/
lemma adSmPow_linearIndependent (n l : ℕ) (hln : l ≤ n) :
    LinearIndependent ℂ (fun m : Fin (2 * l + 1) => adSmPow n m.val (SpMat n ^ l)) := by
  have heig : ∀ m : Fin (2 * l + 1),
      adOp (SzMat n) (adSmPow n m.val (SpMat n ^ l)) = ((l : ℂ) - (m.val : ℂ)) • adSmPow n m.val (SpMat n ^ l) := by
    intro m; exact comm_Sz_adSmPow n l m.val
  have hinj : Function.Injective (fun m : Fin (2 * l + 1) => (l : ℂ) - (m.val : ℂ)) := by
    intro a b hab
    have hre := congrArg Complex.re hab
    simp at hre
    exact Fin.ext (by exact_mod_cast hre)
  have hne : ∀ m : Fin (2 * l + 1), adSmPow n m.val (SpMat n ^ l) ≠ 0 :=
    fun m => adSmPow_ne_zero n l m.val hln (by omega)
  rw [linearIndependent_iff']
  intro s g hsum
  induction hcard : s.card generalizing s g with
  | zero =>
    intro m hm
    rw [Finset.card_eq_zero.mp hcard] at hm
    exact absurd hm (Finset.notMem_empty m)
  | succ k ih =>
    intro m0 hm0
    by_cases hsub : s.erase m0 = ∅
    · have hs : s = {m0} := by
        ext x; constructor
        · intro hx; by_contra hne'
          have hxm : x ≠ m0 := fun h => hne' (Finset.mem_singleton.mpr h)
          have : x ∈ s.erase m0 := Finset.mem_erase.mpr ⟨hxm, hx⟩
          rw [hsub] at this; exact Finset.notMem_empty x this
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact hm0
      rw [hs, Finset.sum_singleton] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right (hne m0)
    · let g' : Fin (2 * l + 1) → ℂ := fun m => (((l : ℂ) - (m.val : ℂ)) - ((l : ℂ) - (m0.val : ℂ))) * g m
      have hsum' : ∑ m ∈ s.erase m0, g' m • adSmPow n m.val (SpMat n ^ l) = 0 := by
        have h1 := congrArg (fun X => adOp (SzMat n) X - ((l : ℂ) - (m0.val : ℂ)) • X) hsum
        simp only [map_sum, map_smul, map_zero, smul_zero, sub_zero, Finset.smul_sum] at h1
        rw [← Finset.sum_sub_distrib] at h1
        have hterm : ∀ m : Fin (2 * l + 1),
            g m • adOp (SzMat n) (adSmPow n m.val (SpMat n ^ l)) -
            ((l : ℂ) - (m0.val : ℂ)) • (g m • adSmPow n m.val (SpMat n ^ l)) =
            g' m • adSmPow n m.val (SpMat n ^ l) := by
          intro m; rw [heig m, smul_smul, smul_smul, ← sub_smul]
          congr 1; dsimp only [g']; ring
        simp_rw [hterm] at h1
        rw [← Finset.add_sum_erase s _ hm0] at h1
        have hm0_zero : g' m0 = 0 := by simp [g']
        rw [hm0_zero, zero_smul, zero_add] at h1
        exact h1
      have hcard' : (s.erase m0).card = k := by
        rw [Finset.card_erase_of_mem hm0, hcard]; omega
      have hrest : ∀ m ∈ s.erase m0, g m = 0 := by
        intro m hm
        have hgm' := ih (s.erase m0) g' hsum' hcard' m hm
        have hdiff : ((l : ℂ) - (m.val : ℂ)) - ((l : ℂ) - (m0.val : ℂ)) ≠ 0 := by
          intro h0; exact (Finset.mem_erase.mp hm).1 (hinj (sub_eq_zero.mp h0))
        exact (mul_eq_zero.mp hgm').resolve_left hdiff
      rw [← Finset.add_sum_erase s _ hm0] at hsum
      have hsum_rest : ∑ m ∈ s.erase m0, g m • adSmPow n m.val (SpMat n ^ l) = 0 :=
        Finset.sum_eq_zero (fun m hm => by rw [hrest m hm, zero_smul])
      rw [hsum_rest, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right (hne m0)

/-- The subspaces `Wl n l` (`l : Fin (n + 1)`) are independent (`iSupIndep`). -/
lemma Wl_iSupIndep (n : ℕ) : iSupIndep (fun l : Fin (n + 1) => Wl n l.val) := by
  rw [iSupIndep_def]
  intro l
  rw [Submodule.disjoint_def]
  intro X hXl hXother
  -- `hsInner X` is a linear functional vanishing on every `Wl n m` (`m ≠ l`), hence on their `iSup`:
  let φ : Mat1 n →ₗ[ℂ] ℂ :=
    { toFun := fun Y => hsInner X Y
      map_add' := fun A B => by simp only [hsInner, Matrix.mul_add, trace_add]
      map_smul' := fun c A => by simp only [hsInner, RingHom.id_apply, Matrix.mul_smul, trace_smul, smul_eq_mul] }
  have hker : (⨆ (m : Fin (n + 1)) (_ : m ≠ l), Wl n m.val) ≤ LinearMap.ker φ := by
    refine iSup_le fun m => iSup_le fun hml => ?_
    intro Y hY
    exact Wl_hsInner_orth n l.val m.val (fun h => hml (Fin.ext h.symm)) hXl hY
  have h0 : hsInner X X = 0 := hker hXother
  exact (hsInner_self_eq_zero_iff X).mp h0

lemma sum_odd_fin (n : ℕ) : ∑ l : Fin (n + 1), (2 * l.val + 1) = (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih]; ring

lemma finrank_Mat1 (n : ℕ) : Module.finrank ℂ (Mat1 n) = (n + 1) ^ 2 := by
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]

/-- Every `W_l` (`l ≤ n`) has dimension `2l + 1`, equals `span{adSmPow m (Sp^l)}`,
and `⨆ l, W_l = ⊤`. -/
theorem Wl_decomp_dims (n : ℕ) :
    (∀ l : Fin (n + 1), Module.finrank ℂ (Wl n l.val) = 2 * l.val + 1) ∧
    (∀ l : Fin (n + 1), Wl n l.val = Submodule.span ℂ (Set.range fun m : Fin (2 * l.val + 1) => adSmPow n m.val (SpMat n ^ l.val))) ∧
    (⨆ l : Fin (n + 1), Wl n l.val) = ⊤ := by
  have hle : ∀ l : Fin (n + 1), 2 * l.val + 1 ≤ Module.finrank ℂ (Wl n l.val) := by
    intro l
    let S := Submodule.span ℂ (Set.range fun m : Fin (2 * l.val + 1) => adSmPow n m.val (SpMat n ^ l.val))
    have hS_le : S ≤ Wl n l.val := Submodule.span_le.mpr (by rintro _ ⟨m, rfl⟩; exact adSmPow_mem_Wl n l.val m.val)
    have hS_dim : Module.finrank ℂ S = 2 * l.val + 1 := by
      rw [finrank_span_eq_card (adSmPow_linearIndependent n l.val (by omega)), Fintype.card_fin]
    rw [← hS_dim]; exact Submodule.finrank_mono hS_le
  have hsup_dim : Module.finrank ℂ (↥(⨆ l : Fin (n + 1), Wl n l.val)) =
      ∑ l : Fin (n + 1), Module.finrank ℂ (Wl n l.val) := by
    have hind := Wl_iSupIndep n
    have hfin : ∀ S : Finset (Fin (n + 1)),
        Module.finrank ℂ (↥(⨆ l ∈ S, Wl n l.val)) = ∑ l ∈ S, Module.finrank ℂ (Wl n l.val) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has]
        have hins : (⨆ l ∈ insert a s, Wl n l.val) = Wl n a.val ⊔ (⨆ l ∈ s, Wl n l.val) := by
          simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
        rw [hins]
        have hdisj : Disjoint (Wl n a.val) (⨆ l ∈ s, Wl n l.val) := by
          have ha := iSupIndep_def.mp hind a
          refine Disjoint.mono_right ?_ ha
          exact iSup₂_le fun l hl => le_iSup₂_of_le l (fun h => has (h ▸ hl)) le_rfl
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Wl n a.val) (⨆ l ∈ s, Wl n l.val)
        rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
        rw [h1, ih]
    have huniv : (⨆ l ∈ (Finset.univ : Finset (Fin (n + 1))), Wl n l.val) = ⨆ l : Fin (n + 1), Wl n l.val := by
      simp
    rw [← huniv, hfin Finset.univ]
  have htop_le : Module.finrank ℂ (↥(⨆ l : Fin (n + 1), Wl n l.val)) ≤ (n + 1) ^ 2 := by
    rw [← finrank_Mat1 n]; exact Submodule.finrank_le _
  have hsum_ge : (n + 1) ^ 2 ≤ ∑ l : Fin (n + 1), Module.finrank ℂ (Wl n l.val) := by
    rw [← sum_odd_fin n]; exact Finset.sum_le_sum (fun l _ => hle l)
  have hsum_eq : ∑ l : Fin (n + 1), Module.finrank ℂ (Wl n l.val) = ∑ l : Fin (n + 1), (2 * l.val + 1) := by
    rw [sum_odd_fin]; omega
  have hdim_eq : ∀ l : Fin (n + 1), Module.finrank ℂ (Wl n l.val) = 2 * l.val + 1 := by
    intro l
    by_contra hne
    have hgt : 2 * l.val + 1 < Module.finrank ℂ (Wl n l.val) := lt_of_le_of_ne (hle l) (Ne.symm hne)
    have hstrict := Finset.sum_lt_sum (fun m _ => hle m) ⟨l, Finset.mem_univ l, hgt⟩
    omega
  refine ⟨hdim_eq, ?_, ?_⟩
  · intro l
    let S := Submodule.span ℂ (Set.range fun m : Fin (2 * l.val + 1) => adSmPow n m.val (SpMat n ^ l.val))
    have hS_le : S ≤ Wl n l.val := Submodule.span_le.mpr (by rintro _ ⟨m, rfl⟩; exact adSmPow_mem_Wl n l.val m.val)
    have hS_dim : Module.finrank ℂ S = Module.finrank ℂ (Wl n l.val) := by
      rw [hdim_eq l, finrank_span_eq_card (adSmPow_linearIndependent n l.val (by omega)), Fintype.card_fin]
    exact (Submodule.eq_of_le_of_finrank_eq hS_le hS_dim).symm
  · apply Submodule.eq_top_of_finrank_eq
    rw [hsup_dim, hsum_eq, sum_odd_fin, finrank_Mat1]

/-- Explicit Lagrange interpolation polynomial projection `projWl n l : Mat1 n →ₗ[ℂ] Mat1 n`
onto `W_l` along `⨁_{m ≠ l} W_m`, expressed purely as a composition of `(adCas1 n - μ_m I)`. -/
def projWl (n : ℕ) (l : Fin (n + 1)) : Mat1 n →ₗ[ℂ] Mat1 n :=
  ((Finset.univ.erase l).toList.map fun m =>
    (((l.val : ℂ) * ((l.val : ℂ) + 1) - (m.val : ℂ) * ((m.val : ℂ) + 1))⁻¹) •
      (adCas1 n - ((m.val : ℂ) * ((m.val : ℂ) + 1)) • LinearMap.id)).prod

lemma list_prod_linearMap_apply_eig {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (μ : ℂ) (x : V) (hx : T x = μ • x) (L : List (ℂ × ℂ)) :
    (L.map fun p => (p.1 • (T - p.2 • LinearMap.id) : Module.End ℂ V)).prod x =
      (L.map fun p => p.1 * (μ - p.2)).prod • x := by
  induction L with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, map_smul,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, hx, ← sub_smul, smul_smul]
    congr 1; ring

lemma projWl_apply_mem_Wl (n : ℕ) (l k : Fin (n + 1)) {X : Mat1 n} (hX : X ∈ Wl n k.val) :
    projWl n l X = if k = l then X else 0 := by
  rw [mem_Wl_iff] at hX
  let f : Fin (n + 1) → ℂ × ℂ := fun m =>
    ((((l.val : ℂ) * ((l.val : ℂ) + 1) - (m.val : ℂ) * ((m.val : ℂ) + 1))⁻¹),
     ((m.val : ℂ) * ((m.val : ℂ) + 1)))
  have hproj : projWl n l = (((Finset.univ.erase l).toList.map f).map fun p =>
      p.1 • (adCas1 n - p.2 • LinearMap.id)).prod := by
    simp only [projWl, List.map_map]; rfl
  rw [hproj, list_prod_linearMap_apply_eig (adCas1 n) ((k.val : ℂ) * ((k.val : ℂ) + 1)) X hX]
  by_cases hkl : k = l
  · subst hkl; rw [if_pos rfl]
    have hprod1 : (((Finset.univ.erase k).toList.map f).map fun p =>
        p.1 * ((k.val : ℂ) * ((k.val : ℂ) + 1) - p.2)).prod = 1 := by
      rw [List.map_map]
      apply List.prod_eq_one
      intro z hz
      rw [List.mem_map] at hz
      rcases hz with ⟨m, hm, rfl⟩
      have hml : m ≠ k := (Finset.mem_erase.mp (Finset.mem_toList.mp hm)).1
      exact inv_mul_cancel₀ (cas_eig_ne (fun h => hml (Fin.ext h.symm)))
    rw [hprod1, one_smul]
  · rw [if_neg hkl]
    have hprod0 : (((Finset.univ.erase l).toList.map f).map fun p =>
        p.1 * ((k.val : ℂ) * ((k.val : ℂ) + 1) - p.2)).prod = 0 := by
      rw [List.map_map]
      apply List.prod_eq_zero
      rw [List.mem_map]
      refine ⟨k, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩), ?_⟩
      simp [f]
    rw [hprod0, zero_smul]

/-- Every `X : Mat1 n` decomposes as `X = ∑ l : Fin (n + 1), projWl n l X` with `projWl n l X ∈ Wl n l`. -/
lemma sum_projWl_eq (n : ℕ) (X : Mat1 n) : ∑ l : Fin (n + 1), projWl n l X = X := by
  have htop : (⨆ k : Fin (n + 1), Wl n k.val) = ⊤ := (Wl_decomp_dims n).2.2
  have hmem : X ∈ (⨆ k : Fin (n + 1), Wl n k.val) := by rw [htop]; trivial
  -- The linear map `∑ l, projWl n l - id` vanishes on every `Wl n k`, hence on `⊤`:
  let G : Mat1 n →ₗ[ℂ] Mat1 n := (∑ l : Fin (n + 1), projWl n l) - LinearMap.id
  have hle : (⨆ k : Fin (n + 1), Wl n k.val) ≤ LinearMap.ker G := by
    refine iSup_le fun k => ?_
    intro Y hY
    simp only [G, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.id_apply, sub_eq_zero]
    rw [Finset.sum_eq_single k]
    · rw [projWl_apply_mem_Wl n k k hY, if_pos rfl]
    · intro l _ hlk; rw [projWl_apply_mem_Wl n l k hY, if_neg hlk.symm]
    · intro hm; exact absurd (Finset.mem_univ k) hm
  have h0 : G X = 0 := hle hmem
  simp only [G, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.id_apply, sub_eq_zero] at h0
  exact h0

lemma projWl_mem_Wl (n : ℕ) (l : Fin (n + 1)) (X : Mat1 n) : projWl n l X ∈ Wl n l.val := by
  have h := sum_projWl_eq n X
  -- Apply `projWl n l` to `X = ∑ k, projWl n k X` — or directly note `projWl n l` maps `Wl n k` into `Wl n l`:
  have htop : (⨆ k : Fin (n + 1), Wl n k.val) = ⊤ := (Wl_decomp_dims n).2.2
  have hmem : X ∈ (⨆ k : Fin (n + 1), Wl n k.val) := by rw [htop]; trivial
  have hle : (⨆ k : Fin (n + 1), Wl n k.val) ≤ Submodule.comap (projWl n l) (Wl n l.val) := by
    refine iSup_le fun k => ?_
    intro Y hY
    change projWl n l Y ∈ Wl n l.val
    rw [projWl_apply_mem_Wl n l k hY]
    split_ifs with hkl
    · subst hkl; exact hY
    · exact Submodule.zero_mem _
  exact hle hmem

lemma projWl_preserves_adCas1_inv (n : ℕ) (l : Fin (n + 1)) (S : Submodule ℂ (Mat1 n))
    (hS : ∀ X ∈ S, adCas1 n X ∈ S) {X : Mat1 n} (hX : X ∈ S) :
    projWl n l X ∈ S := by
  have hlist : ∀ (L : List (Mat1 n →ₗ[ℂ] Mat1 n)),
      (∀ f ∈ L, ∀ Y ∈ S, f Y ∈ S) → ∀ Y ∈ S, L.prod Y ∈ S := by
    intro L hL
    induction L with
    | nil => intro Y hY; exact hY
    | cons f rest ih =>
      intro Y hY
      rw [List.prod_cons, Module.End.mul_apply]
      exact hL f List.mem_cons_self _ (ih (fun g hg => hL g (List.mem_cons_of_mem f hg)) Y hY)
  apply hlist
  · intro f hf Y hY
    rw [List.mem_map] at hf
    rcases hf with ⟨m, _, rfl⟩
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
    exact S.smul_mem _ (S.sub_mem (hS Y hY) (S.smul_mem _ hY))
  · exact hX

lemma projWl_comm_of_comm_adCas1 (n : ℕ) (l : Fin (n + 1)) (F : Mat1 n →ₗ[ℂ] Mat1 n)
    (hF : ∀ X, F (adCas1 n X) = adCas1 n (F X)) (X : Mat1 n) :
    F (projWl n l X) = projWl n l (F X) := by
  have hlist : ∀ (L : List (Mat1 n →ₗ[ℂ] Mat1 n)),
      (∀ g ∈ L, ∀ Y, F (g Y) = g (F Y)) → ∀ Y, F (L.prod Y) = L.prod (F Y) := by
    intro L hL
    induction L with
    | nil => intro Y; rfl
    | cons g rest ih =>
      intro Y
      rw [List.prod_cons, Module.End.mul_apply, Module.End.mul_apply,
          hL g List.mem_cons_self, ih (fun h hh => hL h (List.mem_cons_of_mem g hh))]
  exact hlist _ (fun g hg Y => by
    rw [List.mem_map] at hg
    rcases hg with ⟨m, _, rfl⟩
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub, hF]) X

/-- `W_0 = ℂ • 1`: any element of `Wl n 0` is a scalar multiple of the identity. -/
lemma mem_Wl_zero_iff (n : ℕ) (X : Mat1 n) : X ∈ Wl n 0 ↔ ∃ c : ℂ, X = c • (1 : Mat1 n) := by
  rw [mem_Wl_iff]
  simp only [Nat.cast_zero, zero_mul, zero_smul]
  constructor
  · intro h
    have hcomm := (adCasimir_eq_zero_iff (SxMat n) (SyMat n) (SzMat n)
      (SxMat_conjTranspose n) (SyMat_conjTranspose n) (SzMat_conjTranspose n) X).mp h
    have hp : comm (SpMat n) X = 0 := by
      have hsp : SpMat n = SxMat n + Complex.I • SyMat n := by
        rw [SxMat_eq_pm, SyMat_eq_pm]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul]; field_simp [Complex.I_ne_zero]; ring
      rw [hsp, comm_flip]
      simp only [comm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have h1 : X * SxMat n = SxMat n * X := sub_eq_zero.mp hcomm.1
      have h2 : X * SyMat n = SyMat n * X := sub_eq_zero.mp hcomm.2.1
      rw [h1, h2]; abel
    have hm : comm (SmMat n) X = 0 := by
      have hsm : SmMat n = SxMat n - Complex.I • SyMat n := by
        rw [SxMat_eq_pm, SyMat_eq_pm]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul]; field_simp [Complex.I_ne_zero]; ring
      rw [hsm, comm_flip]
      simp only [comm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      have h1 : X * SxMat n = SxMat n * X := sub_eq_zero.mp hcomm.1
      have h2 : X * SyMat n = SyMat n * X := sub_eq_zero.mp hcomm.2.1
      rw [h1, h2]; abel
    have hp' : comm X (SpMat n) = 0 := by rw [comm_flip, hp, neg_zero]
    have hm' : comm X (SmMat n) = 0 := by rw [comm_flip, hm, neg_zero]
    exact su2_commutant_scalar n X hp' hm' hcomm.2.2
  · rintro ⟨c, rfl⟩
    change adCasimir (SxMat n) (SyMat n) (SzMat n) (c • 1) = 0
    rw [adCasimir_eq_zero_iff (SxMat n) (SyMat n) (SzMat n)
      (SxMat_conjTranspose n) (SyMat_conjTranspose n) (SzMat_conjTranspose n)]
    refine ⟨?_, ?_, ?_⟩ <;> simp [comm]

lemma trace_eq_zero_of_mem_Wl (n l : ℕ) (hl : 1 ≤ l) {X : Mat1 n} (hX : X ∈ Wl n l) :
    X.trace = 0 := by
  have h1 : (1 : Mat1 n) ∈ Wl n 0 := (mem_Wl_zero_iff n 1).mpr ⟨1, (one_smul ℂ 1).symm⟩
  have horth := Wl_hsInner_orth n 0 l (by omega) h1 hX
  simpa [hsInner] using horth

lemma mem_Wl_zero_of_trace (n : ℕ) (X : Mat1 n) (hX : X.trace = 0) :
    projWl n ⟨0, Nat.zero_lt_succ n⟩ X = 0 := by
  rcases (mem_Wl_zero_iff n _).mp (projWl_mem_Wl n ⟨0, Nat.zero_lt_succ n⟩ X) with ⟨c, hc⟩
  have htr : X.trace = (projWl n ⟨0, Nat.zero_lt_succ n⟩ X).trace := by
    conv_lhs => rw [← sum_projWl_eq n X]
    rw [trace_sum, Finset.sum_eq_single (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))]
    · intro l _ hl
      have hl1 : 1 ≤ l.val := by
        have : l.val ≠ 0 := fun h => hl (Fin.ext h)
        omega
      exact trace_eq_zero_of_mem_Wl n l.val hl1 (projWl_mem_Wl n l X)
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hX, hc, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at htr
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  have hc0 : c = 0 := (mul_eq_zero.mp htr.symm).resolve_right hne
  rw [hc, hc0, zero_smul]

/-- In `Wl n l` (`l ≤ n`), the kernel of `ad(Sp)` is 1-dimensional (`ℂ • SpMat n ^ l`). -/
lemma Wl_ker_adSp (n : ℕ) (l : Fin (n + 1)) {X : Mat1 n}
    (hX : X ∈ Wl n l.val) (hSp : comm (SpMat n) X = 0) :
    ∃ c : ℂ, X = c • (SpMat n ^ l.val) := by
  have hspan := (Wl_decomp_dims n).2.1 l
  rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hX
  rcases hX with ⟨a, ha⟩
  have hzero : ∀ m : Fin (2 * l.val + 1), m.val ≠ 0 → a m = 0 := by
    intro m hm
    -- Apply `comm (SpMat n)` to `∑ r, a r • adSmPow r (Sp^l) = X`:
    have hsp0 : ∑ r : Fin (2 * l.val + 1), a r • comm (SpMat n) (adSmPow n r.val (SpMat n ^ l.val)) = 0 := by
      have h1 : comm (SpMat n) (∑ r : Fin (2 * l.val + 1), a r • adSmPow n r.val (SpMat n ^ l.val)) = 0 := by
        rw [ha]; exact hSp
      have hlin : ∀ (S : Finset (Fin (2 * l.val + 1))) (g : Fin (2 * l.val + 1) → Mat1 n),
          comm (SpMat n) (∑ r ∈ S, g r) = ∑ r ∈ S, comm (SpMat n) (g r) := by
        intro S g; simp only [comm, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      rw [hlin] at h1
      simpa only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub] using h1
    -- Split off `r = 0` (where `comm Sp (Sp^l) = 0`):
    have hshift : ∑ r : Fin (2 * l.val + 1),
        (if h : r.val + 1 < 2 * l.val + 1 then
          a ⟨r.val + 1, h⟩ * (((r.val : ℂ) + 1) * (2 * (l.val : ℂ) - (r.val : ℂ)))
        else 0) • adSmPow n r.val (SpMat n ^ l.val) = 0 := by
      rw [← hsp0]
      symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * l.val + 1)))]
      simp only [adSmPow, comm_Sp_Sp_pow, smul_zero, zero_add]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨2 * l.val, by omega⟩ : Fin (2 * l.val + 1)))]
      simp only [show ¬(2 * l.val + 1 < 2 * l.val + 1) by omega, ↓reduceDIte, zero_smul, zero_add]
      apply Finset.sum_bij (fun r hr => ⟨r.val - 1, by
        have hne : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        omega⟩)
      · intro r hr
        have hne : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        exact Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 : r₁.val ≠ 0 := fun h => (Finset.mem_erase.mp hr₁).1 (Fin.ext h)
        have h2 : r₂.val ≠ 0 := fun h => (Finset.mem_erase.mp hr₂).1 (Fin.ext h)
        have hv := congrArg Fin.val heq; dsimp at hv
        exact Fin.ext (by omega)
      · intro r hr
        have hlt : r.val < 2 * l.val := by
          have hne : r.val ≠ 2 * l.val := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
          omega
        refine ⟨⟨r.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have hv := congrArg Fin.val h; simp at hv, Finset.mem_univ _⟩, Fin.ext (by simp)⟩
      · intro r hr
        have hne : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        have hrlt : r.val < 2 * l.val + 1 := r.isLt
        have hlt : r.val - 1 + 1 < 2 * l.val + 1 := by omega
        rw [dif_pos hlt]
        have hr_eq : (⟨r.val - 1 + 1, hlt⟩ : Fin (2 * l.val + 1)) = r := Fin.ext (by dsimp; omega)
        have hstep : r.val = (r.val - 1) + 1 := by omega
        conv_lhs => rw [hstep]
        rw [comm_Sp_adSmPow, smul_smul, hr_eq]
    have hlinind := linearIndependent_iff'.mp (adSmPow_linearIndependent n l.val (by omega))
      Finset.univ _ hshift
    have hm1 : m.val - 1 < 2 * l.val + 1 := by omega
    have hcoeff0 := hlinind ⟨m.val - 1, hm1⟩ (Finset.mem_univ _)
    have hmlt : m.val < 2 * l.val + 1 := m.isLt
    have hlt : (m.val - 1) + 1 < 2 * l.val + 1 := by omega
    rw [dif_pos hlt] at hcoeff0
    have hm_eq : (⟨m.val - 1 + 1, hlt⟩ : Fin (2 * l.val + 1)) = m := Fin.ext (by dsimp; omega)
    rw [hm_eq] at hcoeff0
    have hfac_ne : (((m.val - 1 : ℕ) : ℂ) + 1) * (2 * (l.val : ℂ) - ((m.val - 1 : ℕ) : ℂ)) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast (show (m.val - 1) + 1 ≠ 0 by omega)
      · have hlt2 : ((m.val - 1 : ℕ) : ℝ) < 2 * (l.val : ℝ) := by exact_mod_cast (show m.val - 1 < 2 * l.val by omega)
        intro hc; have hre := congrArg Complex.re hc; simp at hre; linarith
    exact (mul_eq_zero.mp hcoeff0).resolve_right hfac_ne
  refine ⟨a ⟨0, by omega⟩, ?_⟩
  rw [← ha, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * l.val + 1))]
  · rfl
  · intro m _ hm; rw [hzero m (fun h => hm (Fin.ext h)), zero_smul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Irreducibility of `Wl n l`**: any nonzero `ad(sl_2)`-invariant submodule of `Wl n l` equals `Wl n l`. -/
theorem Wl_irreducible (n : ℕ) (l : Fin (n + 1)) (S : Submodule ℂ (Mat1 n))
    (hS_le : S ≤ Wl n l.val)
    (hSp : ∀ X ∈ S, comm (SpMat n) X ∈ S)
    (hSm : ∀ X ∈ S, comm (SmMat n) X ∈ S)
    (hne : ∃ X ∈ S, X ≠ 0) : S = Wl n l.val := by
  -- Find a nonzero highest-weight element in `S` by applying `ad(Sp)` repeatedly:
  have hnilp : ∀ X ∈ Wl n l.val, ∃ k : ℕ, (adOp (SpMat n) ^ k) X = 0 := by
    intro X hX
    -- Wait: `SpMat n` itself is nilpotent (`SpMat n ^ (n + 1) = 0`), or `ad(Sp)` raises `Sz`-weight!
    -- Even simpler: on `Wl n l`, every `adSmPow m (Sp^l)` is killed by `(adOp Sp)^(2*l + 1)`!
    have hpow : ∀ m : ℕ, m ≤ 2 * l.val → (adOp (SpMat n) ^ (2 * l.val + 1)) (adSmPow n m (SpMat n ^ l.val)) = 0 := by
      intro m hm
      have hgen : ∀ k r : ℕ, r < k → (adOp (SpMat n) ^ k) (adSmPow n r (SpMat n ^ l.val)) = 0 := by
        intro k; induction k with
        | zero => intro r hr; omega
        | succ k ih =>
          intro r hr
          cases r with
          | zero =>
            rw [pow_succ, Module.End.mul_apply]
            change (adOp (SpMat n) ^ k) (comm (SpMat n) (SpMat n ^ l.val)) = 0
            rw [comm_Sp_Sp_pow, map_zero]
          | succ r =>
            rw [pow_succ, Module.End.mul_apply]
            change (adOp (SpMat n) ^ k) (comm (SpMat n) (adSmPow n (r + 1) (SpMat n ^ l.val))) = 0
            rw [comm_Sp_adSmPow, map_smul, ih r (by omega), smul_zero]
      exact hgen (2 * l.val + 1) m (by omega)
    refine ⟨2 * l.val + 1, ?_⟩
    rw [(Wl_decomp_dims n).2.1 l, Submodule.mem_span_range_iff_exists_fun] at hX
    rcases hX with ⟨a, rfl⟩
    rw [map_sum]
    apply Finset.sum_eq_zero; intro m _
    rw [map_smul, hpow m.val (by omega), smul_zero]
  rcases hne with ⟨X0, hX0S, hX0ne⟩
  rcases hnilp X0 (hS_le hX0S) with ⟨K, hK⟩
  -- Find the largest `k < K` such that `(adOp Sp)^k X0 ≠ 0`:
  have hex_hw : ∃ Y ∈ S, Y ≠ 0 ∧ comm (SpMat n) Y = 0 := by
    have hpow_mem : ∀ k : ℕ, (adOp (SpMat n) ^ k) X0 ∈ S := by
      intro k; induction k with
      | zero => exact hX0S
      | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hSp _ ih
    -- By induction on `K`:
    induction K generalizing X0 with
    | zero => exact absurd hK hX0ne
    | succ K ih =>
      by_cases h1 : comm (SpMat n) X0 = 0
      · exact ⟨X0, hX0S, hX0ne, h1⟩
      · have hK' : (adOp (SpMat n) ^ K) (comm (SpMat n) X0) = 0 := by
          rw [pow_succ, Module.End.mul_apply] at hK; exact hK
        exact ih (comm (SpMat n) X0) (hSp X0 hX0S) h1 hK' (fun k => by
          have := hpow_mem (k + 1); rw [pow_succ, Module.End.mul_apply] at this; exact this)
  rcases hex_hw with ⟨Y, hYS, hYne, hYSp⟩
  rcases Wl_ker_adSp n l (hS_le hYS) hYSp with ⟨c, hc⟩
  have hc_ne : c ≠ 0 := fun h => hYne (by rw [hc, h, zero_smul])
  have hTl_mem : SpMat n ^ l.val ∈ S := by
    have h := S.smul_mem c⁻¹ hYS
    rw [hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at h
    exact h
  have hall_mem : ∀ m : ℕ, adSmPow n m (SpMat n ^ l.val) ∈ S := by
    intro m; induction m with
    | zero => exact hTl_mem
    | succ m ih => exact hSm _ ih
  apply le_antisymm hS_le
  rw [(Wl_decomp_dims n).2.1 l, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  exact hall_mem m.val

/-- **Schur's Lemma on `W_m → W_l`**: any linear map `F : Mat1 n →ₗ[ℂ] Mat1 n` intertwining
`ad(Sp)`, `ad(Sm)`, `ad(Sz)` and mapping `Wl n m` into `Wl n l` vanishes when `m ≠ l`,
and acts as a scalar `b • id` on `Wl n l` when `m = l`. -/
theorem ad_intertwiner_on_Wl (n : ℕ) (l m : Fin (n + 1)) (F : Mat1 n →ₗ[ℂ] Mat1 n)
    (hmap : ∀ X ∈ Wl n m.val, F X ∈ Wl n l.val)
    (hSp : ∀ X ∈ Wl n m.val, F (comm (SpMat n) X) = comm (SpMat n) (F X))
    (hSm : ∀ X ∈ Wl n m.val, F (comm (SmMat n) X) = comm (SmMat n) (F X))
    (hSz : ∀ X ∈ Wl n m.val, F (comm (SzMat n) X) = comm (SzMat n) (F X)) :
    (m ≠ l → ∀ X ∈ Wl n m.val, F X = 0) ∧
    (m = l → ∃ b : ℂ, ∀ X ∈ Wl n m.val, F X = b • X) := by
  have hTm : SpMat n ^ m.val ∈ Wl n m.val := adSmPow_mem_Wl n m.val 0
  have hFTm_wl : F (SpMat n ^ m.val) ∈ Wl n l.val := hmap _ hTm
  have hFTm_sp : comm (SpMat n) (F (SpMat n ^ m.val)) = 0 := by
    rw [← hSp _ hTm, comm_Sp_Sp_pow, map_zero]
  rcases Wl_ker_adSp n l hFTm_wl hFTm_sp with ⟨b, hb⟩
  have hFTm_sz : comm (SzMat n) (F (SpMat n ^ m.val)) = (m.val : ℂ) • F (SpMat n ^ m.val) := by
    rw [← hSz _ hTm, comm_Sz_Sp_pow, map_smul]
  rw [hb] at hFTm_sz
  have hsz_l : comm (SzMat n) (b • SpMat n ^ l.val) = (b * (l.val : ℂ)) • SpMat n ^ l.val := by
    have hsm : comm (SzMat n) (b • SpMat n ^ l.val) = b • comm (SzMat n) (SpMat n ^ l.val) := by
      simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    rw [hsm, comm_Sz_Sp_pow, smul_smul]
  rw [hsz_l, smul_smul] at hFTm_sz
  have hdiff : (b * ((l.val : ℂ) - (m.val : ℂ))) • SpMat n ^ l.val = 0 := by
    have h1 := sub_eq_zero.mpr hFTm_sz
    rw [← sub_smul] at h1
    convert h1 using 2; ring
  have hTl_ne : SpMat n ^ l.val ≠ 0 := adSmPow_ne_zero n l.val 0 (by omega) (by omega)
  have hbm : b * ((l.val : ℂ) - (m.val : ℂ)) = 0 := (smul_eq_zero.mp hdiff).resolve_right hTl_ne
  constructor
  · intro hml X hX
    have hlm_ne : (l.val : ℂ) - (m.val : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      exact hml (Fin.ext (by exact_mod_cast (sub_eq_zero.mp hre).symm))
    have hb0 : b = 0 := (mul_eq_zero.mp hbm).resolve_right hlm_ne
    have hFTm0 : F (SpMat n ^ m.val) = 0 := by rw [hb, hb0, zero_smul]
    have hpow0 : ∀ r : ℕ, F (adSmPow n r (SpMat n ^ m.val)) = 0 := by
      intro r; induction r with
      | zero => exact hFTm0
      | succ r ih =>
        simp only [adSmPow]
        rw [hSm _ (adSmPow_mem_Wl n m.val r), ih]
        simp [comm]
    rw [(Wl_decomp_dims n).2.1 m, Submodule.mem_span_range_iff_exists_fun] at hX
    rcases hX with ⟨a, rfl⟩
    rw [map_sum]
    apply Finset.sum_eq_zero; intro r _
    rw [map_smul, hpow0 r.val, smul_zero]
  · intro hml
    subst hml
    refine ⟨b, ?_⟩
    have hpow : ∀ r : ℕ, F (adSmPow n r (SpMat n ^ m.val)) = b • adSmPow n r (SpMat n ^ m.val) := by
      intro r; induction r with
      | zero => exact hb
      | succ r ih =>
        simp only [adSmPow]
        rw [hSm _ (adSmPow_mem_Wl n m.val r), ih]
        simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    intro X hX
    rw [(Wl_decomp_dims n).2.1 m, Submodule.mem_span_range_iff_exists_fun] at hX
    rcases hX with ⟨a, rfl⟩
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [map_smul, hpow r.val, smul_comm]

/-! ### 2. C01: Scalar Commutant of `W_l` & Endpoint Commutator Injectivity (lines 506–510) -/

lemma SpMat_mem_Wl_one (n : ℕ) : SpMat n ∈ Wl n 1 := by
  simpa [adSmPow] using adSmPow_mem_Wl n 1 0

lemma SzMat_mem_Wl_one (n : ℕ) (hn : 1 ≤ n) : SzMat n ∈ Wl n 1 := by
  have h1 : SpMat n ∈ Wl n 1 := SpMat_mem_Wl_one n
  have h2 : comm (SmMat n) (SpMat n) ∈ Wl n 1 := Wl_closed_adSm n 1 h1
  have h3 : comm (SmMat n) (SpMat n) = (-(2 : ℂ)) • SzMat n := by
    rw [comm_flip, comm_Sp_Sm, neg_smul]
  rw [h3] at h2
  have h4 := (Wl n 1).smul_mem (-(2 : ℂ)⁻¹) h2
  rw [smul_smul, neg_mul_neg, inv_mul_cancel₀ (by norm_num), one_smul] at h4
  exact h4

lemma SmMat_mem_Wl_one (n : ℕ) : SmMat n ∈ Wl n 1 := by
  have h := Wl_closed_conjTranspose n 1 (SpMat_mem_Wl_one n)
  rwa [SpMat_conjTranspose] at h

/-- **Appendix B (lines 506–510)**: For every `1 ≤ l ≤ n`, the commutant of `W_l` in `M_{n+1}(ℂ)`
consists ONLY of scalar multiples of the identity! -/
theorem commutant_Wl_scalar (n : ℕ) (hn : 1 ≤ n) (l : ℕ) (hl1 : 1 ≤ l) (hln : l ≤ n)
    (A : Mat1 n) (hA : ∀ X ∈ Wl n l, comm A X = 0) :
    ∃ c : ℂ, A = c • (1 : Mat1 n) := by
  -- Let `S = span { [X, Y] | X, Y ∈ W_l }`. Then `S` is `ad(sl_2)`-invariant and `A` commutes with `S`.
  let S : Submodule ℂ (Mat1 n) :=
    Submodule.span ℂ { Z : Mat1 n | ∃ X ∈ Wl n l, ∃ Y ∈ Wl n l, Z = comm X Y }
  have hA_S : ∀ Z ∈ S, comm A Z = 0 := by
    intro Z hZ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
    · rintro _ ⟨X, hX, Y, hY, rfl⟩
      exact comm_of_comm_eq_zero A X Y (hA X hX) (hA Y hY)
    · simp [comm]
    · intro x y _ _ hx hy
      have : comm A (x + y) = comm A x + comm A y := by simp only [comm, mul_add, add_mul]; abel
      rw [this, hx, hy, add_zero]
    · intro c x _ hx
      have : comm A (c • x) = c • comm A x := by simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rw [this, hx, smul_zero]
  have hS_ad : ∀ (G : Mat1 n), (∀ X ∈ Wl n l, comm G X ∈ Wl n l) → ∀ Z ∈ S, comm G Z ∈ S := by
    intro G hG Z hZ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
    · rintro _ ⟨X, hX, Y, hY, rfl⟩
      have hjac : comm G (comm X Y) = comm (comm G X) Y + comm X (comm G Y) := by
        simp only [comm]; noncomm_ring
      rw [hjac]
      exact S.add_mem (Submodule.subset_span ⟨comm G X, hG X hX, Y, hY, rfl⟩)
        (Submodule.subset_span ⟨X, hX, comm G Y, hG Y hY, rfl⟩)
    · simp [comm]
    · intro x y _ _ hx hy
      have : comm G (x + y) = comm G x + comm G y := by simp only [comm, mul_add, add_mul]; abel
      rw [this]; exact S.add_mem hx hy
    · intro c x _ hx
      have : comm G (c • x) = c • comm G x := by simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rw [this]; exact S.smul_mem c hx
  have hS_Sp : ∀ Z ∈ S, comm (SpMat n) Z ∈ S := hS_ad (SpMat n) (fun _ h => Wl_closed_adSp n l h)
  have hS_Sm : ∀ Z ∈ S, comm (SmMat n) Z ∈ S := hS_ad (SmMat n) (fun _ h => Wl_closed_adSm n l h)
  have hS_Sz : ∀ Z ∈ S, comm (SzMat n) Z ∈ S := hS_ad (SzMat n) (fun _ h => Wl_closed_adSz n l h)
  have hS_cas : ∀ Z ∈ S, adCas1 n Z ∈ S := by
    intro Z hZ
    rw [adCas1_eq_lower]
    exact S.add_mem (S.add_mem (hS_Sz _ (hS_Sz Z hZ)) (hS_Sz Z hZ)) (hS_Sm _ (hS_Sp Z hZ))
  -- Project `[T, Tᴴ] ∈ S` onto `W_1` via `projWl n ⟨1, _⟩`:
  let T : Mat1 n := SpMat n ^ l
  have hT_mem : T ∈ Wl n l := adSmPow_mem_Wl n l 0
  have hTh_mem : Tᴴ ∈ Wl n l := Wl_closed_conjTranspose n l hT_mem
  have hcomm_mem : comm T Tᴴ ∈ S := Submodule.subset_span ⟨T, hT_mem, Tᴴ, hTh_mem, rfl⟩
  let l1 : Fin (n + 1) := ⟨1, by omega⟩
  have hy1_S : projWl n l1 (comm T Tᴴ) ∈ S := projWl_preserves_adCas1_inv n l1 S hS_cas hcomm_mem
  have hy1_W1 : projWl n l1 (comm T Tᴴ) ∈ Wl n 1 := projWl_mem_Wl n l1 (comm T Tᴴ)
  -- Show `projWl n l1 (comm T Tᴴ) ≠ 0` via `trace_Sz_comm_Sp_pow`!
  have hy1_ne : projWl n l1 (comm T Tᴴ) ≠ 0 := by
    intro h0
    have htr_eq : hsInner (SzMat n) (comm T Tᴴ) = hsInner (SzMat n) (projWl n l1 (comm T Tᴴ)) := by
      conv_lhs => rw [← sum_projWl_eq n (comm T Tᴴ)]
      simp only [hsInner, Matrix.mul_sum, trace_sum]
      rw [Finset.sum_eq_single l1]
      · intro k _ hkl
        exact Wl_hsInner_orth n 1 k.val (fun h => hkl (Fin.ext h.symm))
          (SzMat_mem_Wl_one n hn) (projWl_mem_Wl n k _)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h0] at htr_eq
    simp only [hsInner, SzMat_conjTranspose, Matrix.mul_zero, trace_zero] at htr_eq
    exact (trace_Sz_comm_Sp_pow n l hl1 hln).2 htr_eq
  -- By irreducibility of `W_1`, `S ⊓ Wl n 1 = Wl n 1`, so `Wl n 1 ≤ S`:
  have hinf_eq : S ⊓ Wl n 1 = Wl n 1 := by
    apply Wl_irreducible n l1 (S ⊓ Wl n 1) inf_le_right
    · intro Z ⟨hZS, hZW⟩; exact ⟨hS_Sp Z hZS, Wl_closed_adSp n 1 hZW⟩
    · intro Z ⟨hZS, hZW⟩; exact ⟨hS_Sm Z hZS, Wl_closed_adSm n 1 hZW⟩
    · exact ⟨projWl n l1 (comm T Tᴴ), ⟨hy1_S, hy1_W1⟩, hy1_ne⟩
  have hW1_le : Wl n 1 ≤ S := by rw [← hinf_eq]; exact inf_le_left
  exact su2_commutant_scalar n A
    (hA_S _ (hW1_le (SpMat_mem_Wl_one n)))
    (hA_S _ (hW1_le (SmMat_mem_Wl_one n)))
    (hA_S _ (hW1_le (SzMat_mem_Wl_one n hn)))

/-- `[W_l, W_m] ≠ 0` for all `1 ≤ l, m ≤ n` (Appendix B, line 510). -/
lemma bracket_Wl_Wm_ne_zero (n : ℕ) (hn : 1 ≤ n) (l m : ℕ) (hl1 : 1 ≤ l) (hln : l ≤ n)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∃ X ∈ Wl n l, ∃ Y ∈ Wl n m, comm X Y ≠ 0 := by
  by_contra hall
  push_neg at hall
  have hTm : SpMat n ^ m ∈ Wl n m := adSmPow_mem_Wl n m 0
  have hcomm : ∀ X ∈ Wl n l, comm (SpMat n ^ m) X = 0 := by
    intro X hX; rw [comm_flip, hall X hX _ hTm, neg_zero]
  rcases commutant_Wl_scalar n hn l hl1 hln (SpMat n ^ m) hcomm with ⟨c, hc⟩
  have htr : (SpMat n ^ m).trace = 0 := trace_eq_zero_of_mem_Wl n m hm1 hTm
  rw [hc, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at htr
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_right hne
  exact adSmPow_ne_zero n m 0 hmn (by omega) (by change SpMat n ^ m = 0; rw [hc, hc0, zero_smul])

/-! ### 3. Two-Site Bond Map `C`, Traceless Density `h₀`, and Endpoint Injectivity -/

/-- Traceless-endpoint part of `h = ∑ j, lam j • pairProj n j` (Appendix B, line 500):
`h₀ = h - (Tr(h) / (n+1)²) • 1`. -/
def hTraceless (n : ℕ) (lam : Fin (n + 1) → ℝ) : Mat2 n :=
  let h := ∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j
  h - (h.trace / ((n + 1 : ℂ) ^ 2)) • (1 : Mat2 n)

lemma pairProj_su2_inv (n : ℕ) (j : Fin (n + 1)) : IsSU2Invariant2 n (pairProj n j) := by
  rw [IsSU2Invariant2_iff_pmz]
  refine ⟨?_, comm_pairProj_S2m n j, ?_⟩
  · have hC := sub_eq_zero.mp (comm_casimir2_S2p n)
    have hlin : ∀ (a c : ℂ), (a • (casimir2 n - c • (1 : Mat2 n))) * S2p n =
        S2p n * (a • (casimir2 n - c • (1 : Mat2 n))) := by
      intro a c; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, hC]
    have hprod : ∀ (L : List (Mat2 n)), (∀ A ∈ L, A * S2p n = S2p n * A) → L.prod * S2p n = S2p n * L.prod := by
      intro L hL; induction L with
      | nil => simp
      | cons A rest ih =>
        rw [List.prod_cons, Matrix.mul_assoc, ih (fun X hX => hL X (List.mem_cons_of_mem A hX)),
            ← Matrix.mul_assoc, hL A List.mem_cons_self, Matrix.mul_assoc]
    apply sub_eq_zero.mpr; unfold pairProj; apply hprod; intro X hX; rw [List.mem_map] at hX
    rcases hX with ⟨k, _, rfl⟩; exact hlin _ _
  · have hC := sub_eq_zero.mp (comm_casimir2_S2z n)
    have hlin : ∀ (a c : ℂ), (a • (casimir2 n - c • (1 : Mat2 n))) * S2z n =
        S2z n * (a • (casimir2 n - c • (1 : Mat2 n))) := by
      intro a c; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, hC]
    have hprod : ∀ (L : List (Mat2 n)), (∀ A ∈ L, A * S2z n = S2z n * A) → L.prod * S2z n = S2z n * L.prod := by
      intro L hL; induction L with
      | nil => simp
      | cons A rest ih =>
        rw [List.prod_cons, Matrix.mul_assoc, ih (fun X hX => hL X (List.mem_cons_of_mem A hX)),
            ← Matrix.mul_assoc, hL A List.mem_cons_self, Matrix.mul_assoc]
    apply sub_eq_zero.mpr; unfold pairProj; apply hprod; intro X hX; rw [List.mem_map] at hX
    rcases hX with ⟨k, _, rfl⟩; exact hlin _ _

lemma hTraceless_su2_inv (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    IsSU2Invariant2 n (hTraceless n lam) := by
  have h1 : IsSU2Invariant2 n (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [comm, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro j _; rw [← smul_sub]; exact smul_eq_zero_of_right _ (pairProj_su2_inv n j).1
    · simp only [comm, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro j _; rw [← smul_sub]; exact smul_eq_zero_of_right _ (pairProj_su2_inv n j).2.1
    · simp only [comm, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro j _; rw [← smul_sub]; exact smul_eq_zero_of_right _ (pairProj_su2_inv n j).2.2
  dsimp only [hTraceless]
  refine ⟨?_, ?_, ?_⟩
  · have := h1.1; simp only [comm, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at this ⊢; rw [sub_sub_sub_cancel_right]; exact this
  · have := h1.2.1; simp only [comm, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at this ⊢; rw [sub_sub_sub_cancel_right]; exact this
  · have := h1.2.2; simp only [comm, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at this ⊢; rw [sub_sub_sub_cancel_right]; exact this

lemma hTraceless_swap (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    comm (swapOp n) (hTraceless n lam) = 0 := by
  dsimp only [hTraceless]
  have h1 : comm (swapOp n) (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j) = 0 := by
    apply sub_eq_zero.mpr; rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.mul_smul, Matrix.smul_mul, sub_eq_zero.mp (comm_swapOp_pairProj n j)]
  simp only [comm, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul] at h1 ⊢
  rw [sub_sub_sub_cancel_right]; exact h1

lemma hTraceless_apply_swap (n : ℕ) (lam : Fin (n + 1) → ℝ) (a b a' b' : Fin (n + 1)) :
    hTraceless n lam (b, a) (b', a') = hTraceless n lam (a, b) (a', b') := by
  have h := sub_eq_zero.mp (hTraceless_swap n lam)
  have h1 := congrFun (congrFun h (a, b)) (b', a')
  simp only [Matrix.mul_apply, swapOp, Matrix.of_apply] at h1
  rw [Finset.sum_eq_single (b, a), Finset.sum_eq_single (a', b')] at h1
  · simp at h1; exact h1
  · intro u _ hu; rw [if_neg (fun h => hu (Prod.ext h.1 h.2)), mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro u _ hu; rw [if_neg (fun h => hu (Prod.ext h.2.symm h.1.symm)), zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma hTraceless_ne_zero (n : ℕ) (lam : Fin (n + 1) → ℝ) (hnc : NonconstantSpec lam) :
    hTraceless n lam ≠ 0 := by
  intro h0
  rcases hnc with ⟨j₁, j₂, hne⟩
  set h := ∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j
  set c : ℂ := h.trace / ((n + 1 : ℂ) ^ 2)
  have hh : h = c • (1 : Mat2 n) := sub_eq_zero.mp h0
  have hmul : ∀ j : Fin (n + 1), h * pairProj n j = (lam j : ℂ) • pairProj n j := by
    intro j; dsimp only [h]; rw [Matrix.sum_mul, Finset.sum_eq_single j]
    · rw [Matrix.smul_mul, pairProj_sq]
    · intro k _ hkj; rw [Matrix.smul_mul, pairProj_orth n hkj, smul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have heq : ∀ j : Fin (n + 1), (lam j : ℂ) = c := by
    intro j
    have h1 := hmul j; rw [hh, Matrix.smul_mul, Matrix.one_mul] at h1
    have hdiff : ((lam j : ℂ) - c) • pairProj n j = 0 := by rw [sub_smul, h1, sub_self]
    have hPj_ne : pairProj n j ≠ 0 := by
      intro hp0
      have hv := pairProj_mulVec_cgVec n j ⟨j, ⟨0, by omega⟩⟩
      rw [hp0, zero_mulVec, if_pos rfl] at hv
      exact cgVec_ne_zero n ⟨j, ⟨0, by omega⟩⟩ hv.symm
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hPj_ne)
  have h12 : (lam j₁ : ℂ) = (lam j₂ : ℂ) := (heq j₁).trans (heq j₂).symm
  exact hne (Complex.ofReal_inj.mp h12)

lemma tr2_1_su2_inv (n : ℕ) (M : Mat2 n) (hM : IsSU2Invariant2 n M) :
    comm (SpMat n) (tr2_1 n M) = 0 ∧ comm (SmMat n) (tr2_1 n M) = 0 ∧ comm (SzMat n) (tr2_1 n M) = 0 := by
  have hstep : ∀ S : Mat1 n, comm M (kron S 1 + kron 1 S) = 0 → comm S (tr2_1 n M) = 0 := by
    intro S hS
    have hMS : M * (kron S 1 + kron 1 S) = (kron S 1 + kron 1 S) * M := sub_eq_zero.mp hS
    apply sub_eq_zero.mpr; ext b b'
    simp only [Matrix.mul_apply, tr2_1, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have h1 : ∀ a : Fin (n + 1),
        ∑ k : Fin (n + 1), S b k * M (a, k) (a, b') - ∑ k : Fin (n + 1), M (a, b) (a, k) * S k b' =
        ∑ k : Fin (n + 1), M (a, b) (k, b') * S k a - ∑ k : Fin (n + 1), S a k * M (k, b) (a, b') := by
      intro a
      have he := congrFun (congrFun hMS (a, b)) (a, b')
      simp only [Matrix.mul_apply, Matrix.add_apply, kron, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type] at he
      have hL : ∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
          M (a, b) (x, y) * (S x a * (if y = b' then 1 else 0) + (if x = a then 1 else 0) * S y b') =
          (∑ x : Fin (n + 1), M (a, b) (x, b') * S x a) + (∑ y : Fin (n + 1), M (a, b) (a, y) * S y b') := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_eq_single b']
          · simp
          · intro y _ hy; simp [hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hx; simp [hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      have hR : ∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
          (S a x * (if b = y then 1 else 0) + (if a = x then 1 else 0) * S b y) * M (x, y) (a, b') =
          (∑ x : Fin (n + 1), S a x * M (x, b) (a, b')) + (∑ y : Fin (n + 1), S b y * M (a, y) (a, b')) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_eq_single b]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hL, hR] at he
      linear_combination -he
    have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun a _ => h1 a)
    simp only [Finset.sum_sub_distrib] at hsum
    have hcancel : (∑ a : Fin (n + 1), ∑ k : Fin (n + 1), M (a, b) (k, b') * S k a) -
        (∑ a : Fin (n + 1), ∑ k : Fin (n + 1), S a k * M (k, b) (a, b')) = 0 := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun a k => S a k * M (k, b) (a, b'))]
      simp_rw [mul_comm (S _ _) (M _ _)]; exact sub_self _
    rw [hcancel] at hsum
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k a => M (a, b) (a, k) * S k b')]
    exact sub_eq_zero.mp hsum
  rw [IsSU2Invariant2_iff_pmz] at hM
  exact ⟨hstep (SpMat n) hM.1, hstep (SmMat n) hM.2.1, hstep (SzMat n) hM.2.2⟩

lemma hTraceless_tr2_1 (n : ℕ) (lam : Fin (n + 1) → ℝ) : tr2_1 n (hTraceless n lam) = 0 := by
  have hinv := tr2_1_su2_inv n (hTraceless n lam) (hTraceless_su2_inv n lam)
  rcases su2_commutant_scalar n (tr2_1 n (hTraceless n lam))
    (by rw [comm_flip, hinv.1, neg_zero])
    (by rw [comm_flip, hinv.2.1, neg_zero])
    (by rw [comm_flip, hinv.2.2, neg_zero]) with ⟨c, hc⟩
  have htr : (tr2_1 n (hTraceless n lam)).trace = 0 := by
    have htr_eq : (tr2_1 n (hTraceless n lam)).trace = (hTraceless n lam).trace := by
      simp only [Matrix.trace, Matrix.diag, tr2_1, Matrix.of_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [htr_eq]
    dsimp only [hTraceless]
    rw [trace_sub, trace_smul, trace_one, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    have hne : ((n + 1 : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (show n + 1 ≠ 0 by omega))
    push_cast; rw [← sq, div_mul_cancel₀ _ hne, sub_self]
  rw [hc, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at htr
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_right hne
  rw [hc, hc0, zero_smul]

lemma hTraceless_tr2_2 (n : ℕ) (lam : Fin (n + 1) → ℝ) : tr2_2 n (hTraceless n lam) = 0 := by
  ext a a'
  have h := congrFun (congrFun (hTraceless_tr2_1 n lam) a) a'
  simp only [tr2_1, tr2_2, Matrix.of_apply, Matrix.zero_apply] at h ⊢
  rw [← h]; apply Finset.sum_congr rfl; intro b _
  exact (hTraceless_apply_swap n lam a b a' b).symm

/-- Left bond contraction `bondMapL M u = tr_1((u ⊗ I) M)` (`u ↦ ∑ a a', u a' a * M (a, ·) (a', ·)`). -/
def bondMapL {n : ℕ} (M : Mat2 n) : Mat1 n →ₗ[ℂ] Mat1 n where
  toFun u := Matrix.of fun b b' => ∑ a : Fin (n + 1), ∑ a' : Fin (n + 1), u a' a * M (a, b) (a', b')
  map_add' u v := by
    ext b b'; simp only [Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    ext b b'; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, Finset.mul_sum]

/-- Right bond contraction `bondMapR M v = tr_2((I ⊗ v) M)` (`v ↦ ∑ b b', v b' b * M (·, b) (·, b')`). -/
def bondMapR {n : ℕ} (M : Mat2 n) : Mat1 n →ₗ[ℂ] Mat1 n where
  toFun v := Matrix.of fun a a' => ∑ b : Fin (n + 1), ∑ b' : Fin (n + 1), v b' b * M (a, b) (a', b')
  map_add' u v := by
    ext a a'; simp only [Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    ext a a'; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, Finset.mul_sum]

lemma bondMapL_eq_zero_iff {n : ℕ} (M : Mat2 n) :
    (∀ u : Mat1 n, bondMapL M u = 0) ↔ M = 0 := by
  constructor
  · intro h; ext ⟨a, b⟩ ⟨a', b'⟩
    have h0 := congrFun (congrFun (h (Matrix.single a' a (1 : ℂ))) b) b'
    simp only [bondMapL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.zero_apply,
      Matrix.single_apply] at h0
    rw [Finset.sum_eq_single a] at h0
    · rw [Finset.sum_eq_single a'] at h0
      · simpa using h0
      · intro x _ hx; simp [Ne.symm hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [Ne.symm hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro h u; rw [h]; ext b b'; simp [bondMapL]

lemma bondMapL_eq_bondMapR_of_swap {n : ℕ} (M : Mat2 n)
    (hswap : ∀ a b a' b', M (b, a) (b', a') = M (a, b) (a', b')) :
    bondMapL M = bondMapR M := by
  ext u a a'
  simp only [bondMapL, bondMapR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro b' _
  rw [hswap]

lemma trace_bondMapL_eq_trace_bondMapR {n : ℕ} (M : Mat2 n) (u v : Mat1 n) :
    (v * bondMapL M u).trace = (u * bondMapR M v).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, bondMapL, bondMapR,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Finset.mul_sum]
  calc ∑ b : Fin (n + 1), ∑ b' : Fin (n + 1), ∑ a : Fin (n + 1), ∑ a' : Fin (n + 1),
        v b b' * (u a' a * M (a, b') (a', b))
      = ∑ b : Fin (n + 1), ∑ a : Fin (n + 1), ∑ b' : Fin (n + 1), ∑ a' : Fin (n + 1),
        v b b' * (u a' a * M (a, b') (a', b)) := by
        apply Finset.sum_congr rfl; intro b _; exact Finset.sum_comm
    _ = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ b' : Fin (n + 1), ∑ a' : Fin (n + 1),
        v b b' * (u a' a * M (a, b') (a', b)) := Finset.sum_comm
    _ = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ a' : Fin (n + 1), ∑ b' : Fin (n + 1),
        v b b' * (u a' a * M (a, b') (a', b)) := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        exact Finset.sum_comm
    _ = ∑ a : Fin (n + 1), ∑ a' : Fin (n + 1), ∑ b : Fin (n + 1), ∑ b' : Fin (n + 1),
        v b b' * (u a' a * M (a, b') (a', b)) := by
        apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    _ = ∑ a' : Fin (n + 1), ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ b' : Fin (n + 1),
        v b b' * (u a' a * M (a, b') (a', b)) := Finset.sum_comm
    _ = ∑ a' : Fin (n + 1), ∑ a : Fin (n + 1), ∑ b' : Fin (n + 1), ∑ b : Fin (n + 1),
        u a' a * (v b b' * M (a, b') (a', b)) := by
        apply Finset.sum_congr rfl; intro a' _
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b' _
        apply Finset.sum_congr rfl; intro b _
        ring

lemma bondMapL_su2_intertwine {n : ℕ} (M : Mat2 n) (hM : IsSU2Invariant2 n M) :
    (∀ u : Mat1 n, bondMapL M (comm (SpMat n) u) = comm (SpMat n) (bondMapL M u)) ∧
    (∀ u : Mat1 n, bondMapL M (comm (SmMat n) u) = comm (SmMat n) (bondMapL M u)) ∧
    (∀ u : Mat1 n, bondMapL M (comm (SzMat n) u) = comm (SzMat n) (bondMapL M u)) := by
  have hstep : ∀ S : Mat1 n, comm M (kron S 1 + kron 1 S) = 0 →
      ∀ u : Mat1 n, bondMapL M (comm S u) = comm S (bondMapL M u) := by
    intro S hS u
    have hMS : M * (kron S 1 + kron 1 S) = (kron S 1 + kron 1 S) * M := sub_eq_zero.mp hS
    ext b b'
    simp only [bondMapL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, comm,
      Matrix.sub_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, sub_mul]
    -- Show LHS - RHS = 0 by contracting `hMS` against `u`:
    apply sub_eq_zero.mp
    have hpair : ∀ a a' : Fin (n + 1),
        u a' a * ((∑ x, M (a, b) (x, b') * S x a') + (∑ y, M (a, b) (a', y) * S y b') -
                  (∑ x, S a x * M (x, b) (a', b')) - (∑ y, S b y * M (a, y) (a', b'))) = 0 := by
      intro a a'
      have he := congrFun (congrFun hMS (a, b)) (a', b')
      simp only [Matrix.mul_apply, Matrix.add_apply, kron, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type] at he
      have hL : ∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
          M (a, b) (x, y) * (S x a' * (if y = b' then 1 else 0) + (if x = a' then 1 else 0) * S y b') =
          (∑ x : Fin (n + 1), M (a, b) (x, b') * S x a') + (∑ y : Fin (n + 1), M (a, b) (a', y) * S y b') := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_eq_single b']
          · simp
          · intro y _ hy; simp [hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Finset.sum_eq_single a']
          · simp
          · intro x _ hx; simp [hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      have hR : ∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
          (S a x * (if b = y then 1 else 0) + (if a = x then 1 else 0) * S b y) * M (x, y) (a', b') =
          (∑ x : Fin (n + 1), S a x * M (x, b) (a', b')) + (∑ y : Fin (n + 1), S b y * M (a, y) (a', b')) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_eq_single b]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hL, hR] at he
      have h0 : (∑ x, M (a, b) (x, b') * S x a') + (∑ y, M (a, b) (a', y) * S y b') -
          (∑ x, S a x * M (x, b) (a', b')) - (∑ y, S b y * M (a, y) (a', b')) = 0 := by
        linear_combination he
      rw [h0, mul_zero]
    have hsum0 : ∑ a : Fin (n + 1), ∑ a' : Fin (n + 1),
        u a' a * ((∑ x, M (a, b) (x, b') * S x a') + (∑ y, M (a, b) (a', y) * S y b') -
                  (∑ x, S a x * M (x, b) (a', b')) - (∑ y, S b y * M (a, y) (a', b'))) = 0 :=
      Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun a' _ => hpair a a'))
    rw [← hsum0]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul]
    have h1 : (∑ a : Fin (n + 1), ∑ a' : Fin (n + 1), ∑ k : Fin (n + 1), S a' k * u k a * M (a, b) (a', b')) =
        ∑ a : Fin (n + 1), ∑ a' : Fin (n + 1), ∑ x : Fin (n + 1), u a' a * (M (a, b) (x, b') * S x a') := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a' _
      apply Finset.sum_congr rfl; intro x _
      ring
    have h2 : (∑ a : Fin (n + 1), ∑ a' : Fin (n + 1), ∑ k : Fin (n + 1), u a' k * S k a * M (a, b) (a', b')) =
        ∑ a : Fin (n + 1), ∑ a' : Fin (n + 1), ∑ x : Fin (n + 1), u a' a * (S a x * M (x, b) (a', b')) := by
      calc (∑ a, ∑ a', ∑ k, u a' k * S k a * M (a, b) (a', b'))
          = ∑ a', ∑ a, ∑ k, u a' k * S k a * M (a, b) (a', b') := Finset.sum_comm
        _ = ∑ a', ∑ k, ∑ a, u a' k * S k a * M (a, b) (a', b') := by
            apply Finset.sum_congr rfl; intro a' _; exact Finset.sum_comm
        _ = ∑ k, ∑ a', ∑ a, u a' k * S k a * M (a, b) (a', b') := Finset.sum_comm
        _ = ∑ a, ∑ a', ∑ x, u a' a * (S a x * M (x, b) (a', b')) := by
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro a' _
            apply Finset.sum_congr rfl; intro x _
            ring
    have h3 : (∑ k : Fin (n + 1), ∑ a : Fin (n + 1), ∑ a' : Fin (n + 1), S b k * (u a' a * M (a, k) (a', b'))) =
        ∑ a : Fin (n + 1), ∑ a' : Fin (n + 1), ∑ y : Fin (n + 1), u a' a * (S b y * M (a, y) (a', b')) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a' _
      apply Finset.sum_congr rfl; intro y _
      ring
    have h4 : (∑ k : Fin (n + 1), ∑ a : Fin (n + 1), ∑ a' : Fin (n + 1), u a' a * M (a, b) (a', k) * S k b') =
        ∑ a : Fin (n + 1), ∑ a' : Fin (n + 1), ∑ y : Fin (n + 1), u a' a * (M (a, b) (a', y) * S y b') := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a' _
      apply Finset.sum_congr rfl; intro y _
      ring
    rw [h1, h2, h3, h4]; ring
  rw [IsSU2Invariant2_iff_pmz] at hM
  exact ⟨hstep (SpMat n) hM.1, hstep (SmMat n) hM.2.1, hstep (SzMat n) hM.2.2⟩

/-- For any nonconstant real `SU(2)`-invariant `h`, `bondMapL (hTraceless n lam)` acts as a scalar
`c l` on each `Wl n l`, with `c 0 = 0` and `∃ l ≥ 1, c l ≠ 0`. -/
theorem bondMapL_hTraceless_diag (n : ℕ) (lam : Fin (n + 1) → ℝ) (hnc : NonconstantSpec lam) :
    ∃ c : Fin (n + 1) → ℂ,
      c ⟨0, Nat.zero_lt_succ n⟩ = 0 ∧
      (∃ l : Fin (n + 1), 1 ≤ l.val ∧ c l ≠ 0) ∧
      (∀ l : Fin (n + 1), ∀ X ∈ Wl n l.val, bondMapL (hTraceless n lam) X = c l • X) := by
  set h0 := hTraceless n lam
  have hint := bondMapL_su2_intertwine h0 (hTraceless_su2_inv n lam)
  have hcas : ∀ X : Mat1 n, bondMapL h0 (adCas1 n X) = adCas1 n (bondMapL h0 X) := by
    intro X; rw [adCas1_eq_lower, adCas1_eq_lower]
    simp only [map_add, hint.1, hint.2.1, hint.2.2]
  have hmap : ∀ l : Fin (n + 1), ∀ X ∈ Wl n l.val, bondMapL h0 X ∈ Wl n l.val := by
    intro l X hX; rw [mem_Wl_iff] at hX ⊢; rw [← hcas, hX, map_smul]
  have hex : ∀ l : Fin (n + 1), ∃ cl : ℂ, ∀ X ∈ Wl n l.val, bondMapL h0 X = cl • X := by
    intro l
    exact (ad_intertwiner_on_Wl n l l (bondMapL h0) (hmap l)
      (fun X _ => hint.1 X) (fun X _ => hint.2.1 X) (fun X _ => hint.2.2 X)).2 rfl
  choose c hc using hex
  refine ⟨c, ?_, ?_, hc⟩
  · have h1_mem : (1 : Mat1 n) ∈ Wl n 0 := (mem_Wl_zero_iff n 1).mpr ⟨1, (one_smul ℂ 1).symm⟩
    have h0_eq := hc ⟨0, Nat.zero_lt_succ n⟩ 1 h1_mem
    have htr1 : bondMapL h0 1 = tr2_1 n h0 := by
      ext b b'; simp only [bondMapL, tr2_1, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        Matrix.one_apply]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'; simp [ha']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [htr1, hTraceless_tr2_1] at h0_eq
    have h1_ne : (1 : Mat1 n) ≠ 0 := by
      intro h; have := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩; simp at this
    exact (smul_eq_zero.mp h0_eq.symm).resolve_right h1_ne
  · by_contra hall
    push_neg at hall
    have hall0 : ∀ l : Fin (n + 1), c l = 0 := by
      intro l
      by_cases hl : l.val = 0
      · have hl0 : l = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hl
        rw [hl0]
        have h1_mem : (1 : Mat1 n) ∈ Wl n 0 := (mem_Wl_zero_iff n 1).mpr ⟨1, (one_smul ℂ 1).symm⟩
        have h0_eq := hc ⟨0, Nat.zero_lt_succ n⟩ 1 h1_mem
        have htr1 : bondMapL h0 1 = tr2_1 n h0 := by
          ext b b'; simp only [bondMapL, tr2_1, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.one_apply]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_eq_single a]; · simp
          · intro a' _ ha'; simp [ha']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [htr1, hTraceless_tr2_1] at h0_eq
        have h1_ne : (1 : Mat1 n) ≠ 0 := by
          intro h; have := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩; simp at this
        exact (smul_eq_zero.mp h0_eq.symm).resolve_right h1_ne
      · exact hall l (by omega)
    have hmap0 : ∀ u : Mat1 n, bondMapL h0 u = 0 := by
      intro u; rw [← sum_projWl_eq n u, map_sum]
      apply Finset.sum_eq_zero; intro l _
      rw [hc l _ (projWl_mem_Wl n l u), hall0 l, zero_smul]
    exact hTraceless_ne_zero n lam hnc ((bondMapL_eq_zero_iff h0).mp hmap0)

/-- Contraction of `[b ⊗ I, M]` with `v` on site 2 equals `[b, bondMapR M v]`. -/
lemma bondMapR_comm_kron_left {n : ℕ} (b v : Mat1 n) (M : Mat2 n) :
    bondMapR (comm (kron b 1) M) v = comm b (bondMapR M v) := by
  ext a a'
  simp only [bondMapR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, comm,
    Matrix.sub_apply, Matrix.mul_apply, kron, Matrix.one_apply, Fintype.sum_prod_type,
    Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  have hL : ∀ b1 b2 : Fin (n + 1),
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        (b a x * (if b1 = y then 1 else 0)) * M (x, y) (a', b2)) =
      ∑ x : Fin (n + 1), b a x * M (x, b1) (a', b2) := by
    intro b1 b2; apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_eq_single b1]; · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hR : ∀ b1 b2 : Fin (n + 1),
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        M (a, b1) (x, y) * (b x a' * (if y = b2 then 1 else 0))) =
      ∑ x : Fin (n + 1), M (a, b1) (x, b2) * b x a' := by
    intro b1 b2; apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_eq_single b2]; · simp
    · intro y _ hy; simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hL, hR, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · calc (∑ b1, ∑ b2, ∑ x, v b2 b1 * (b a x * M (x, b1) (a', b2)))
        = ∑ b1, ∑ x, ∑ b2, v b2 b1 * (b a x * M (x, b1) (a', b2)) := by
          apply Finset.sum_congr rfl; intro b1 _; exact Finset.sum_comm
      _ = ∑ x, ∑ b1, ∑ b2, v b2 b1 * (b a x * M (x, b1) (a', b2)) := Finset.sum_comm
      _ = ∑ x, ∑ b1, ∑ b2, b a x * (v b2 b1 * M (x, b1) (a', b2)) := by
          apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro b1 _
          apply Finset.sum_congr rfl; intro b2 _; ring
  · calc (∑ b1, ∑ b2, ∑ x, v b2 b1 * (M (a, b1) (x, b2) * b x a'))
        = ∑ b1, ∑ x, ∑ b2, v b2 b1 * (M (a, b1) (x, b2) * b x a') := by
          apply Finset.sum_congr rfl; intro b1 _; exact Finset.sum_comm
      _ = ∑ x, ∑ b1, ∑ b2, v b2 b1 * (M (a, b1) (x, b2) * b x a') := Finset.sum_comm
      _ = ∑ x, ∑ b1, ∑ b2, v b2 b1 * M (a, b1) (x, b2) * b x a' := by
          apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro b1 _
          apply Finset.sum_congr rfl; intro b2 _; ring

/-- **C01 (Left Endpoint Injectivity, Appendix B line 510)**:
For any `n ≥ 1`, nonconstant real `SU(2)`-invariant `h`, and traceless `b`,
`[b ⊗ I, h] = 0 → b = 0`! -/
theorem endpoint_comm_injective_left (n : ℕ) (hn : 1 ≤ n) (lam : Fin (n + 1) → ℝ)
    (hnc : NonconstantSpec lam) (b : Mat1 n) (hb_tr : b.trace = 0)
    (hcomm : comm (kron b (1 : Mat1 n)) (hTraceless n lam) = 0) : b = 0 := by
  set h0 := hTraceless n lam
  rcases bondMapL_hTraceless_diag n lam hnc with ⟨c, _, ⟨l, hl1, hcl_ne⟩, hc⟩
  have hcomm_Wl : ∀ X ∈ Wl n l.val, comm b X = 0 := by
    intro X hX
    have h1 := congrArg (fun M => bondMapR M X) hcomm
    rw [bondMapR_comm_kron_left] at h1
    have h0R : bondMapR (0 : Mat2 n) X = 0 := by ext p q; simp [bondMapR]
    rw [h0R] at h1
    have hLR := bondMapL_eq_bondMapR_of_swap h0 (hTraceless_apply_swap n lam)
    rw [← hLR, hc l X hX] at h1
    have hsm : comm b (c l • X) = c l • comm b X := by
      simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    rw [hsm] at h1
    exact (smul_eq_zero.mp h1).resolve_left hcl_ne
  rcases commutant_Wl_scalar n hn l.val hl1 (by omega) b hcomm_Wl with ⟨α, hα⟩
  rw [hα, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at hb_tr
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  have hα0 : α = 0 := (mul_eq_zero.mp hb_tr).resolve_right hne
  rw [hα, hα0, zero_smul]

/-- **C01 (Right Endpoint Injectivity, Appendix B line 510)**:
For any `n ≥ 1`, nonconstant real `SU(2)`-invariant `h`, and traceless `b`,
`[I ⊗ b, h] = 0 → b = 0`! -/
theorem endpoint_comm_injective_right (n : ℕ) (hn : 1 ≤ n) (lam : Fin (n + 1) → ℝ)
    (hnc : NonconstantSpec lam) (b : Mat1 n) (hb_tr : b.trace = 0)
    (hcomm : comm (kron (1 : Mat1 n) b) (hTraceless n lam) = 0) : b = 0 := by
  apply endpoint_comm_injective_left n hn lam hnc b hb_tr
  -- Conjugate by `swapOp n`: `swapOp * (I ⊗ b) * swapOp = b ⊗ I` and `swapOp * h0 * swapOp = h0`!
  have hsw : swapOp n * kron (1 : Mat1 n) b * swapOp n = kron b (1 : Mat1 n) := by
    ext ⟨a, c⟩ ⟨a', c'⟩
    simp only [Matrix.mul_apply, swapOp, kron, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (c', a')]
    · rw [Finset.sum_eq_single (c, a)]
      · simp [mul_comm]
      · intro u _ hu; rw [if_neg (fun h => hu (Prod.ext h.2.symm h.1.symm)), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro u _ hu; rw [if_neg (fun h => hu (Prod.ext h.1 h.2)), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hhsw : swapOp n * hTraceless n lam * swapOp n = hTraceless n lam := by
    have h := sub_eq_zero.mp (hTraceless_swap n lam)
    rw [h, Matrix.mul_assoc, swapOp_sq, Matrix.mul_one]
  calc comm (kron b 1) (hTraceless n lam)
      = comm (swapOp n * kron 1 b * swapOp n) (swapOp n * hTraceless n lam * swapOp n) := by rw [hsw, hhsw]
    _ = swapOp n * comm (kron 1 b) (hTraceless n lam) * swapOp n := by
        simp only [comm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        have hsq := swapOp_sq n
        congr 1
        · calc swapOp n * (kron 1 b * (swapOp n * (swapOp n * (hTraceless n lam * swapOp n))))
              = swapOp n * (kron 1 b * ((swapOp n * swapOp n) * (hTraceless n lam * swapOp n))) := by simp only [Matrix.mul_assoc]
            _ = swapOp n * (kron 1 b * (hTraceless n lam * swapOp n)) := by rw [hsq, Matrix.one_mul]
        · calc swapOp n * (hTraceless n lam * (swapOp n * (swapOp n * (kron 1 b * swapOp n))))
              = swapOp n * (hTraceless n lam * ((swapOp n * swapOp n) * (kron 1 b * swapOp n))) := by simp only [Matrix.mul_assoc]
            _ = swapOp n * (hTraceless n lam * (kron 1 b * swapOp n)) := by rw [hsq, Matrix.one_mul]
    _ = 0 := by rw [hcomm, Matrix.mul_zero, Matrix.zero_mul]

/-! ### 4. C02: Concrete Site-Dependent Two-Site Constraint (Appendix B, lines 512–526) -/

/-- Contraction of sites 1 and 3 of `[embed12 X, embed23 Y]` with `u, v : Mat1 n` equals
`[bondMapL X u, bondMapR Y v]`! -/
lemma contract13_comm_embed12_embed23 {n : ℕ} (X Y : Mat2 n) (u v : Mat1 n) :
    Matrix.of (fun b b' : Fin (n + 1) =>
      ∑ a : Fin (n + 1), ∑ a' : Fin (n + 1), ∑ c : Fin (n + 1), ∑ c' : Fin (n + 1),
        u a' a * v c' c * comm (embed12 n X) (embed23 n Y) (a, b, c) (a', b', c')) =
    comm (bondMapL X u) (bondMapR Y v) := by
  ext b b'
  simp only [Matrix.of_apply, comm, Matrix.sub_apply,
    bondMapL, bondMapR, LinearMap.coe_mk, AddHom.coe_mk]
  have h12_23 : ∀ a a' c c' : Fin (n + 1),
      (embed12 n X * embed23 n Y) (a, b, c) (a', b', c') =
      ∑ k : Fin (n + 1), X (a, b) (a', k) * Y (k, c) (b', c') := by
    intro a a' c c'
    simp only [Matrix.mul_apply, embed12, embed23, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a']
    · apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_eq_single c]; · simp
      · intro z _ hz; simp [Ne.symm hz]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx; apply Finset.sum_eq_zero; intro k _
      apply Finset.sum_eq_zero; intro z _; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h23_12 : ∀ a a' c c' : Fin (n + 1),
      (embed23 n Y * embed12 n X) (a, b, c) (a', b', c') =
      ∑ k : Fin (n + 1), Y (b, c) (k, c') * X (a, k) (a', b') := by
    intro a a' c c'
    simp only [Matrix.mul_apply, embed12, embed23, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_eq_single c']; · simp
      · intro z _ hz; simp [hz]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx; apply Finset.sum_eq_zero; intro k _
      apply Finset.sum_eq_zero; intro z _; simp [Ne.symm hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsplit : (∑ a : Fin (n + 1), ∑ a' : Fin (n + 1), ∑ c : Fin (n + 1), ∑ c' : Fin (n + 1),
      u a' a * v c' c * ((embed12 n X * embed23 n Y) (a, b, c) (a', b', c') -
        (embed23 n Y * embed12 n X) (a, b, c) (a', b', c'))) =
      (∑ a, ∑ a', ∑ c, ∑ c', ∑ k, u a' a * v c' c * (X (a, b) (a', k) * Y (k, c) (b', c'))) -
      (∑ a, ∑ a', ∑ c, ∑ c', ∑ k, u a' a * v c' c * (Y (b, c) (k, c') * X (a, k) (a', b'))) := by
    simp only [h12_23, h23_12, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  change (∑ a, ∑ a', ∑ c, ∑ c', u a' a * v c' c *
      ((embed12 n X * embed23 n Y) (a, b, c) (a', b', c') -
       (embed23 n Y * embed12 n X) (a, b, c) (a', b', c'))) = _
  rw [hsplit]
  have hRHS1 : (∑ k : Fin (n + 1), (∑ a, ∑ a', u a' a * X (a, b) (a', k)) * (∑ c, ∑ c', v c' c * Y (k, c) (b', c'))) =
      ∑ k, ∑ a, ∑ a', ∑ c, ∑ c', u a' a * X (a, b) (a', k) * (v c' c * Y (k, c) (b', c')) := by
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a' _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
    rw [Finset.mul_sum]
  have hRHS2 : (∑ k : Fin (n + 1), (∑ c, ∑ c', v c' c * Y (b, c) (k, c')) * (∑ a, ∑ a', u a' a * X (a, k) (a', b'))) =
      ∑ k, ∑ c, ∑ c', ∑ a, ∑ a', v c' c * Y (b, c) (k, c') * (u a' a * X (a, k) (a', b')) := by
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro c' _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
  have hswap1 : ∀ f : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ,
      (∑ a, ∑ a', ∑ c, ∑ c', ∑ k, f a a' c c' k) = ∑ k, ∑ a, ∑ a', ∑ c, ∑ c', f a a' c c' k := by
    intro f
    have s1 : ∀ a a' c, (∑ c', ∑ k, f a a' c c' k) = ∑ k, ∑ c', f a a' c c' k := fun _ _ _ => Finset.sum_comm
    simp_rw [s1]
    have s2 : ∀ a a', (∑ c, ∑ k, ∑ c', f a a' c c' k) = ∑ k, ∑ c, ∑ c', f a a' c c' k := fun _ _ => Finset.sum_comm
    simp_rw [s2]
    have s3 : ∀ a, (∑ a', ∑ k, ∑ c, ∑ c', f a a' c c' k) = ∑ k, ∑ a', ∑ c, ∑ c', f a a' c c' k := fun _ => Finset.sum_comm
    simp_rw [s3]
    exact Finset.sum_comm
  have hswap2 : ∀ g : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ,
      (∑ a, ∑ a', ∑ c, ∑ c', g a a' c c') = ∑ c, ∑ c', ∑ a, ∑ a', g a a' c c' := by
    intro g
    have s1 : ∀ a, (∑ a', ∑ c, ∑ c', g a a' c c') = ∑ c, ∑ a', ∑ c', g a a' c c' := fun _ => Finset.sum_comm
    simp_rw [s1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    have s2 : ∀ a, (∑ a', ∑ c', g a a' c c') = ∑ c', ∑ a', g a a' c c' := fun _ => Finset.sum_comm
    simp_rw [s2]
    exact Finset.sum_comm
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [hRHS1, hRHS2]
  congr 1
  · rw [hswap1]; apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro a' _; apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro c' _; ring
  · rw [hswap1]; apply Finset.sum_congr rfl; intro k _
    rw [hswap2]; apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro a' _; ring

lemma trace_bondMapL_eq_zero_of_tr2_2 {n : ℕ} (M : Mat2 n) (hM : tr2_2 n M = 0) (u : Mat1 n) :
    (bondMapL M u).trace = 0 := by
  have h : (bondMapL M u).trace = (u * tr2_2 n M).trace := by
    have h1 := trace_bondMapL_eq_trace_bondMapR M u 1
    rw [Matrix.one_mul] at h1
    have hR1 : bondMapR M 1 = tr2_2 n M := by
      ext a a'; simp only [bondMapR, tr2_2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.one_apply]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_eq_single b]; · simp
      · intro b' _ hb'; simp [hb']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hR1] at h1; exact h1
  rw [h, hM, Matrix.mul_zero, trace_zero]

lemma trace_bondMapR_eq_zero_of_tr2_1 {n : ℕ} (M : Mat2 n) (hM : tr2_1 n M = 0) (v : Mat1 n) :
    (bondMapR M v).trace = 0 := by
  have h : (bondMapR M v).trace = (v * tr2_1 n M).trace := by
    have h1 := trace_bondMapL_eq_trace_bondMapR M 1 v
    rw [Matrix.one_mul] at h1
    have hL1 : bondMapL M 1 = tr2_1 n M := by
      ext b b'; simp only [bondMapL, tr2_1, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.one_apply]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_eq_single a]; · simp
      · intro a' _ ha'; simp [ha']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hL1] at h1; exact h1.symm
  rw [h, hM, Matrix.mul_zero, trace_zero]

/-- **C02 (Concrete Site-Dependent Two-Site Constraint on `ℤ`, Appendix B lines 512–526)**:
For any `n ≥ 1`, nonconstant real `SU(2)`-invariant `h`, and arbitrary site-dependent family
`X : ℤ → Mat2 n` with traceless endpoints (`tr2_1 (X i) = 0`, `tr2_2 (X i) = 0`),
if `[X_i, h_{i+1}] = [h_i, X_{i+1}]` for every `i : ℤ`, then there is a SINGLE site-independent
scalar `b : ℂ` such that `X i = b • hTraceless n lam` for every `i : ℤ`! -/
theorem two_site_constraint_physical (n : ℕ) (hn : 1 ≤ n) (lam : Fin (n + 1) → ℝ)
    (hnc : NonconstantSpec lam) (X : ℤ → Mat2 n)
    (htr1 : ∀ i : ℤ, tr2_1 n (X i) = 0) (htr2 : ∀ i : ℤ, tr2_2 n (X i) = 0)
    (heq : ∀ i : ℤ, comm (embed12 n (X i)) (embed23 n (hTraceless n lam)) =
      comm (embed12 n (hTraceless n lam)) (embed23 n (X (i + 1)))) :
    ∃ b : ℂ, ∀ i : ℤ, X i = b • hTraceless n lam := by
  set h0 := hTraceless n lam
  set C : Mat1 n →ₗ[ℂ] Mat1 n := bondMapL h0
  have hCR : bondMapR h0 = C := (bondMapL_eq_bondMapR_of_swap h0 (hTraceless_apply_swap n lam)).symm
  rcases bondMapL_hTraceless_diag n lam hnc with ⟨c, hc0, ⟨l0, hl0_1, hcl0_ne⟩, hc⟩
  -- Step 1: Endpoint contraction `[bondMapL (X i) u, C v] = [C u, bondMapR (X (i+1)) v]`:
  have hend : ∀ (i : ℤ) (u v : Mat1 n),
      comm (bondMapL (X i) u) (C v) = comm (C u) (bondMapR (X (i + 1)) v) := by
    intro i u v
    have h1 := congrArg (fun M : Matrix (Site3 n) (Site3 n) ℂ =>
      Matrix.of (fun b b' : Fin (n + 1) =>
        ∑ a, ∑ a', ∑ c1, ∑ c1', u a' a * v c1' c1 * M (a, b, c1) (a', b', c1'))) (heq i)
    rw [contract13_comm_embed12_embed23, contract13_comm_embed12_embed23, hCR] at h1
    exact h1
  -- Step 2: Inactive ranks vanish (`C u = 0 → bondMapL (X i) u = 0`, `C v = 0 → bondMapR (X i) v = 0`):
  have hkerL : ∀ (i : ℤ) (u : Mat1 n), C u = 0 → bondMapL (X i) u = 0 := by
    intro i u hu
    have hcomm_l0 : ∀ v ∈ Wl n l0.val, comm (bondMapL (X i) u) v = 0 := by
      intro v hv
      have h1 := hend i u v
      rw [hu, hc l0 v hv] at h1
      have h0r : comm (0 : Mat1 n) (bondMapR (X (i + 1)) v) = 0 := by simp [comm]
      rw [h0r] at h1
      have hsm : comm (bondMapL (X i) u) (c l0 • v) = c l0 • comm (bondMapL (X i) u) v := by
        simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rw [hsm] at h1
      exact (smul_eq_zero.mp h1).resolve_left hcl0_ne
    rcases commutant_Wl_scalar n hn l0.val hl0_1 (by omega) (bondMapL (X i) u) hcomm_l0 with ⟨α, hα⟩
    have htr := trace_bondMapL_eq_zero_of_tr2_2 (X i) (htr2 i) u
    rw [hα, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at htr
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
    have hα0 : α = 0 := (mul_eq_zero.mp htr).resolve_right hne
    rw [hα, hα0, zero_smul]
  have hkerR : ∀ (i : ℤ) (v : Mat1 n), C v = 0 → bondMapR (X i) v = 0 := by
    intro i v hv
    have hcomm_l0 : ∀ u ∈ Wl n l0.val, comm (bondMapR (X i) v) u = 0 := by
      intro u hu
      have h1 := hend (i - 1) u v
      rw [show i - 1 + 1 = i by omega, hv, hc l0 u hu] at h1
      have h0l : comm (bondMapL (X (i - 1)) u) (0 : Mat1 n) = 0 := by simp [comm]
      rw [h0l] at h1
      have hsm : comm (c l0 • u) (bondMapR (X i) v) = c l0 • comm u (bondMapR (X i) v) := by
        simp only [comm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rw [hsm] at h1
      have hcu : comm u (bondMapR (X i) v) = 0 := (smul_eq_zero.mp h1.symm).resolve_left hcl0_ne
      rw [comm_flip, hcu, neg_zero]
    rcases commutant_Wl_scalar n hn l0.val hl0_1 (by omega) (bondMapR (X i) v) hcomm_l0 with ⟨α, hα⟩
    have htr := trace_bondMapR_eq_zero_of_tr2_1 (X i) (htr1 i) v
    rw [hα, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at htr
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
    have hα0 : α = 0 := (mul_eq_zero.mp htr).resolve_right hne
    rw [hα, hα0, zero_smul]
  -- Step 3: Pairing the middle factor with any `s : Mat1 n` gives `K_i ∘ ad(s) ∘ C = C ∘ ad(s) ∘ K_{i+1}`
  -- where `K_i := bondMapR (X i)`:
  have hmid : ∀ (i : ℤ) (s : Mat1 n),
      (bondMapR (X i)).comp ((adOp s).comp C) = C.comp ((adOp s).comp (bondMapR (X (i + 1)))) := by
    intro i s
    -- Suffices to check `Tr(u * LHS v) = Tr(u * RHS v)` for all `u, v : Mat1 n`:
    ext v a a'
    -- Use `u = single a' a 1`:
    have htr_all : ∀ u : Mat1 n,
        (u * bondMapR (X i) (comm s (C v))).trace = (u * C (comm s (bondMapR (X (i + 1)) v))).trace := by
      intro u
      have htr_id : ∀ A B : Mat1 n, (s * comm A B).trace = -(A * comm s B).trace := by
        intro A B
        simp only [comm, Matrix.mul_sub, trace_sub, neg_sub]
        have h1 : (s * (A * B)).trace = (A * (B * s)).trace := by
          rw [Matrix.trace_mul_comm s (A * B), Matrix.mul_assoc]
        have h2 : (s * (B * A)).trace = (A * (s * B)).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (s * B) A]
        rw [h1, h2]
      have h1 := congrArg (fun M : Mat1 n => (s * M).trace) (hend i u v)
      have hL : (s * comm (bondMapL (X i) u) (C v)).trace = -(u * bondMapR (X i) (comm s (C v))).trace := by
        rw [htr_id, Matrix.trace_mul_comm (bondMapL (X i) u), trace_bondMapL_eq_trace_bondMapR]
      have hR : (s * comm (C u) (bondMapR (X (i + 1)) v)).trace = -(u * C (comm s (bondMapR (X (i + 1)) v))).trace := by
        rw [htr_id, Matrix.trace_mul_comm (C u), trace_bondMapL_eq_trace_bondMapR, hCR]
      rw [hL, hR] at h1
      exact neg_inj.mp h1
    have hsingle := htr_all (Matrix.single a' a (1 : ℂ))
    have htr_single : ∀ M : Mat1 n, (Matrix.single a' a (1 : ℂ) * M).trace = M a a' := by
      intro M; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single a']
      · rw [Finset.sum_eq_single a]; · simp
        · intro k _ hk; simp [hk, Ne.symm hk]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx; apply Finset.sum_eq_zero; intro k _; simp [hx, Ne.symm hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [htr_single, htr_single] at hsingle
    exact hsingle
  -- Step 4: Blockwise intertwining on active ranks `W_m → W_l` (`c l ≠ 0, c m ≠ 0`):
  -- Define block map `K_{i, l, m} := (projWl n l).comp (bondMapR (X i))` restricted to `W_m`:
  have hblock : ∀ (l m : Fin (n + 1)), c l ≠ 0 → c m ≠ 0 →
      (m ≠ l → ∀ (i : ℤ) (v : Mat1 n), v ∈ Wl n m.val → projWl n l (bondMapR (X i) v) = 0) ∧
      (m = l → ∃ bl : ℂ, ∀ (i : ℤ) (v : Mat1 n), v ∈ Wl n m.val → projWl n l (bondMapR (X i) v) = bl • v) := by
    intro l m hcl hcm
    let r : ℂ := c l / c m
    have hr : r ≠ 0 := div_ne_zero hcl hcm
    let K : ℤ → (Mat1 n →ₗ[ℂ] Mat1 n) := fun i => (projWl n l).comp ((bondMapR (X i)).comp (projWl n m))
    -- Note `adOp s` commutes with `projWl n l` and `projWl n m` for `s ∈ {Sp, Sm, Sz}`:
    have hproj_comm : ∀ (k : Fin (n + 1)) (s : Mat1 n),
        (∀ Y, adCas1 n (comm s Y) = comm s (adCas1 n Y)) →
        ∀ Y, projWl n k (comm s Y) = comm s (projWl n k Y) := by
      intro k s hs Y
      exact (projWl_comm_of_comm_adCas1 n k (adOp s) (fun Z => (hs Z).symm) Y).symm
    have hK_eq : ∀ (s : Mat1 n), (∀ Y, adCas1 n (comm s Y) = comm s (adCas1 n Y)) →
        ∀ (i : ℤ), K i * adOp s = r • (adOp s * K (i + 1)) := by
      intro s hs i
      ext v a a'
      -- Evaluate on `v : Mat1 n`:
      have hv_eq : K i (comm s v) = r • comm s (K (i + 1) v) := by
        have hmv : projWl n m v ∈ Wl n m.val := projWl_mem_Wl n m v
        have hsmv : comm s (projWl n m v) ∈ Wl n m.val := by
          rw [mem_Wl_iff] at hmv ⊢; rw [hs, hmv]
          simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
        have h1 := congrArg (fun f : Mat1 n →ₗ[ℂ] Mat1 n => projWl n l (f (projWl n m v))) (hmid i s)
        simp only [LinearMap.comp_apply, adOp, LinearMap.coe_mk, AddHom.coe_mk] at h1
        rw [hc m _ hmv] at h1
        have hsm1 : comm s (c m • projWl n m v) = c m • comm s (projWl n m v) := by
          simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
        rw [hsm1, map_smul, map_smul] at h1
        -- On RHS: `projWl n l (C (comm s (bondMapR (X (i+1)) (projWl n m v))))`
        -- Since `C` commutes with `projWl n l` (as `C` commutes with `adCas1`):
        have hC_proj : ∀ Y, projWl n l (C Y) = c l • projWl n l Y := by
          intro Y
          have hC_cas : ∀ Z, C (adCas1 n Z) = adCas1 n (C Z) := by
            intro Z; have hint := bondMapL_su2_intertwine h0 (hTraceless_su2_inv n lam)
            dsimp only [C]; rw [adCas1_eq_lower, adCas1_eq_lower]
            simp only [map_add, hint.1, hint.2.1, hint.2.2]
          rw [← projWl_comm_of_comm_adCas1 n l C hC_cas Y, hc l _ (projWl_mem_Wl n l Y)]
        rw [hC_proj, hproj_comm l s hs] at h1
        -- Now `c m • projWl n l (bondMapR (X i) (comm s (projWl n m v))) = c l • comm s (projWl n l (bondMapR (X (i+1)) (projWl n m v)))`!
        have h2 := congrArg ((c m)⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hcm, one_smul, smul_smul, ← div_eq_inv_mul] at h2
        dsimp only [K, r]; simp only [LinearMap.comp_apply]
        rw [hproj_comm m s hs v]; exact h2
      exact congrFun (congrFun hv_eq a) a'
    -- Apply `two_site_constraint_double_comm` (C02 in LocalCharges.lean!) to `(Sp, Sm)`, `(Sz, Sp)`, `(Sz, Sm)`:
    have hK_shift : ∀ i : ℤ, K (i + 1) = r • K (i + 2) := by
      intro i
      have hcomm_op : ∀ A B : Mat1 n, comm (adOp A) (adOp B) = adOp (comm A B) := by
        intro A B; ext v a a'; exact congrFun (congrFun (ad_jacobi A B v) a) a'
      have hpm := two_site_constraint_double_comm K (adOp (SpMat n)) (adOp (SmMat n))
        (adOp (SpMat n)) (adOp (SmMat n)) r hr i
        (hK_eq (SpMat n) (adCas1_comm_adSp n)) (hK_eq (SmMat n) (adCas1_comm_adSm n))
        (by intro k; rw [hcomm_op, comm_Sp_Sm]
            have h2 : adOp ((2 : ℂ) • SzMat n) = (2 : ℂ) • adOp (SzMat n) := by
              ext v a a'; simp only [adOp, comm, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                Matrix.smul_mul, Matrix.mul_smul, smul_sub]
            rw [h2, mul_smul_comm, smul_mul_assoc, smul_comm, hK_eq (SzMat n) (adCas1_comm_adSz n) k])
      have hzp := two_site_constraint_double_comm K (adOp (SzMat n)) (adOp (SpMat n))
        (adOp (SzMat n)) (adOp (SpMat n)) r hr i
        (hK_eq (SzMat n) (adCas1_comm_adSz n)) (hK_eq (SpMat n) (adCas1_comm_adSp n))
        (by intro k; rw [hcomm_op, comm_Sz_Sp]; exact hK_eq (SpMat n) (adCas1_comm_adSp n) k)
      have hzm := two_site_constraint_double_comm K (adOp (SzMat n)) (adOp (SmMat n))
        (adOp (SzMat n)) (adOp (SmMat n)) r hr i
        (hK_eq (SzMat n) (adCas1_comm_adSz n)) (hK_eq (SmMat n) (adCas1_comm_adSm n))
        (by intro k; rw [hcomm_op, comm_Sz_Sm]
            have hn1 : adOp (-SmMat n) = -adOp (SmMat n) := by
              apply LinearMap.ext; intro v; simp only [adOp, comm, LinearMap.coe_mk, AddHom.coe_mk,
                LinearMap.neg_apply, Matrix.neg_mul, Matrix.mul_neg]; abel
            rw [hn1]; apply LinearMap.ext; intro v
            have h := congrArg (fun f : Mat1 n →ₗ[ℂ] Mat1 n => -(f v)) (hK_eq (SmMat n) (adCas1_comm_adSm n) k)
            simpa only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.smul_apply, map_neg, smul_neg] using h)
      rw [hcomm_op, comm_Sp_Sm] at hpm
      rw [hcomm_op, comm_Sz_Sp] at hzp
      rw [hcomm_op, comm_Sz_Sm] at hzm
      -- For every `v`, `Z := (K (i+1) - r • K (i+2)) v ∈ Wl n l` commutes with `Sp, Sm, Sz`, hence `Z ∈ Wl n 0`:
      apply LinearMap.ext; intro v
      set Z := (K (i + 1) - r • K (i + 2)) v
      have hZ_Wl : Z ∈ Wl n l.val :=
        (Wl n l.val).sub_mem (projWl_mem_Wl n l _) ((Wl n l.val).smul_mem r (projWl_mem_Wl n l _))
      have hSpZ : comm (SpMat n) Z = 0 := by
        have := congrArg (fun f : Mat1 n →ₗ[ℂ] Mat1 n => f v) hzp; exact this
      have hSmZ : comm (SmMat n) Z = 0 := by
        have := congrArg (fun f : Mat1 n →ₗ[ℂ] Mat1 n => f v) hzm
        change comm (-SmMat n) Z = 0 at this
        have hn1 : comm (-SmMat n) Z = -comm (SmMat n) Z := by simp only [comm, neg_mul, mul_neg]; abel
        rw [hn1] at this; exact neg_eq_zero.mp this
      have hSzZ : comm (SzMat n) Z = 0 := by
        have := congrArg (fun f : Mat1 n →ₗ[ℂ] Mat1 n => f v) hpm
        change comm ((2 : ℂ) • SzMat n) Z = 0 at this
        have h2 : comm ((2 : ℂ) • SzMat n) Z = (2 : ℂ) • comm (SzMat n) Z := by
          simp only [comm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
        rw [h2] at this; exact (smul_eq_zero.mp this).resolve_left (by norm_num)
      rcases su2_commutant_scalar n Z
        (by rw [comm_flip, hSpZ, neg_zero])
        (by rw [comm_flip, hSmZ, neg_zero])
        (by rw [comm_flip, hSzZ, neg_zero]) with ⟨α, hα⟩
      have hl1 : 1 ≤ l.val := by
        have hl_lt := l.isLt; by_contra hlt; have hl0 : l = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (show l.val = 0 by omega)
        rw [hl0] at hcl; exact hcl hc0
      have htrZ := trace_eq_zero_of_mem_Wl n l.val hl1 hZ_Wl
      rw [hα, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at htrZ
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
      have hα0 : α = 0 := (mul_eq_zero.mp htrZ).resolve_right hne
      have hZ0 : Z = 0 := by rw [hα, hα0, zero_smul]
      exact sub_eq_zero.mp hZ0
    -- Shift `i` back by 1: `K i = r • K (i + 1)` for all `i : ℤ`, so `K i` intertwines `ad(Sp), ad(Sm), ad(Sz)`!
    have hK_shift0 : ∀ i : ℤ, K i = r • K (i + 1) := by
      intro i; have := hK_shift (i - 1); rwa [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at this
    have hK_inter : ∀ (i : ℤ) (s : Mat1 n), (∀ Y, adCas1 n (comm s Y) = comm s (adCas1 n Y)) →
        ∀ v, K i (comm s v) = comm s (K i v) := by
      intro i s hs v
      have h1 := congrArg (fun f : Mat1 n →ₗ[ℂ] Mat1 n => f v) (hK_eq s hs i)
      change K i (comm s v) = r • comm s (K (i + 1) v) at h1
      rw [h1, hK_shift0 i]
      simp only [LinearMap.smul_apply, comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    have hschur := fun i => ad_intertwiner_on_Wl n l m (K i)
      (fun v _ => projWl_mem_Wl n l _)
      (fun v _ => hK_inter i (SpMat n) (adCas1_comm_adSp n) v)
      (fun v _ => hK_inter i (SmMat n) (adCas1_comm_adSm n) v)
      (fun v _ => hK_inter i (SzMat n) (adCas1_comm_adSz n) v)
    constructor
    · intro hml i v hv
      have h0 := (hschur i).1 hml v hv
      dsimp only [K] at h0; simp only [LinearMap.comp_apply] at h0
      rw [projWl_apply_mem_Wl n m m hv, if_pos rfl] at h0
      exact h0
    · intro hml
      subst hml
      -- Here `r = c m / c m = 1`, so `K i = K (i + 1)` for all `i : ℤ`, hence `K i = K 0`!
      have hr1 : r = 1 := div_self hcm
      have hK_const : ∀ i : ℤ, K i = K 0 := by
        have hstep : ∀ i : ℤ, K i = K (i + 1) := fun i => by simpa [hr1] using hK_shift0 i
        intro i
        induction i using Int.induction_on with
        | zero => rfl
        | succ k ih => rw [← hstep k, ih]
        | pred k ih => rw [hstep (-↑k - 1), show (-↑k - 1 : ℤ) + 1 = -↑k by omega, ih]
      rcases (hschur 0).2 rfl with ⟨bm, hbm⟩
      refine ⟨bm, fun i v hv => ?_⟩
      have h0 := hbm v hv
      rw [← hK_const i] at h0
      dsimp only [K] at h0; simp only [LinearMap.comp_apply] at h0
      rw [projWl_apply_mem_Wl n m m hv, if_pos rfl] at h0
      exact h0
  -- Step 5: Assemble `bondMapR (X i)` on every `W_m` (active or inactive):
  have hex_b : ∀ m : Fin (n + 1), ∃ bm : ℂ, ∀ (i : ℤ) (v : Mat1 n), v ∈ Wl n m.val → bondMapR (X i) v = bm • v := by
    intro m
    by_cases hcm : c m = 0
    · refine ⟨0, fun i v hv => ?_⟩
      rw [zero_smul]
      exact hkerR i v (by rw [hc m v hv, hcm, zero_smul])
    · rcases (hblock m m hcm hcm).2 rfl with ⟨bm, hbm⟩
      refine ⟨bm, fun i v hv => ?_⟩
      rw [← sum_projWl_eq n (bondMapR (X i) v), Finset.sum_eq_single m]
      · exact hbm i v hv
      · intro l _ hlm
        by_cases hcl : c l = 0
        · -- `projWl n l (bondMapR (X i) v) = 0` because for any `u ∈ W_l`, `Tr(u * bondMapR (X i) v) = Tr(v * bondMapL (X i) u) = 0`!
          have horth : ∀ u ∈ Wl n l.val, hsInner u (projWl n l (bondMapR (X i) v)) = 0 := by
            intro u hu
            have h1 : hsInner u (projWl n l (bondMapR (X i) v)) = hsInner u (bondMapR (X i) v) := by
              conv_rhs => rw [← sum_projWl_eq n (bondMapR (X i) v)]
              simp only [hsInner, Matrix.mul_sum, trace_sum]
              rw [Finset.sum_eq_single l]
              · intro k _ hkl
                exact Wl_hsInner_orth n l.val k.val (fun h => hkl (Fin.ext h.symm)) hu (projWl_mem_Wl n k _)
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [h1]
            change (uᴴ * bondMapR (X i) v).trace = 0
            rw [← trace_bondMapL_eq_trace_bondMapR]
            have huh : uᴴ ∈ Wl n l.val := Wl_closed_conjTranspose n l.val hu
            rw [hkerL i uᴴ (by rw [hc l uᴴ huh, hcl, zero_smul]), Matrix.mul_zero, trace_zero]
          exact (hsInner_self_eq_zero_iff _).mp (horth _ (projWl_mem_Wl n l _))
        · exact (hblock l m hcl hcm).1 hlm.symm i v hv
      · intro hm; exact absurd (Finset.mem_univ _) hm
  choose b hb using hex_b
  -- Also `bondMapL (X i) u = b l • u` for `u ∈ Wl n l` (by trace duality with `bondMapR (X i)`):
  have hbL : ∀ (l : Fin (n + 1)) (i : ℤ) (u : Mat1 n), u ∈ Wl n l.val → bondMapL (X i) u = b l • u := by
    intro l i u hu
    apply sub_eq_zero.mp; rw [← hsInner_self_eq_zero_iff]
    have hall_tr : ∀ v : Mat1 n, (v * (bondMapL (X i) u - b l • u)).trace = 0 := by
      intro v
      rw [← sum_projWl_eq n v, Finset.sum_mul, trace_sum]
      apply Finset.sum_eq_zero; intro m _
      rw [Matrix.mul_sub, trace_sub, trace_bondMapL_eq_trace_bondMapR, hb m i _ (projWl_mem_Wl n m v)]
      by_cases hml : m = l
      · subst hml
        simp only [Matrix.mul_smul, trace_smul, smul_eq_mul]
        rw [Matrix.trace_mul_comm u, sub_self]
      · have h1 : (u * (b m • projWl n m v)).trace = 0 := by
          rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
          have horth := Wl_hsInner_orth n l.val m.val (fun h => hml (Fin.ext h.symm))
            (Wl_closed_conjTranspose n l.val hu) (projWl_mem_Wl n m v)
          simp only [hsInner, conjTranspose_conjTranspose] at horth
          rw [horth, mul_zero]
        have h2 : (projWl n m v * (b l • u)).trace = 0 := by
          rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
          have horth := Wl_hsInner_orth n m.val l.val (fun h => hml (Fin.ext h))
            (Wl_closed_conjTranspose n m.val (projWl_mem_Wl n m v)) hu
          simp only [hsInner, conjTranspose_conjTranspose] at horth
          rw [horth, mul_zero]
        rw [h1, h2, sub_self]
    exact hall_tr (bondMapL (X i) u - b l • u)ᴴ
  -- Step 6: Full endpoint equation on `W_l, W_m` gives `(b l * c m - c l * b m) • [u, v] = 0`!
  set β : ℂ := b l0 / c l0
  have hratio : ∀ l : Fin (n + 1), b l = β * c l := by
    intro l
    by_cases hcl : c l = 0
    · rw [hcl, mul_zero]
      have hTl : SpMat n ^ l.val ∈ Wl n l.val := adSmPow_mem_Wl n l.val 0
      have h1 := hb l 0 _ hTl
      rw [hkerR 0 _ (by dsimp only [C]; rw [hc l _ hTl, hcl, zero_smul])] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_right (adSmPow_ne_zero n l.val 0 (by omega) (by omega))
    · have hl1 : 1 ≤ l.val := by
        have hl_lt := l.isLt; by_contra hlt; have hl_eq : l = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (show l.val = 0 by omega)
        rw [hl_eq] at hcl; exact hcl hc0
      rcases bracket_Wl_Wm_ne_zero n hn l.val l0.val hl1 (by omega) hl0_1 (by omega) with ⟨u, hu, v, hv, huv_ne⟩
      have h1 := hend 0 u v
      rw [hbL l 0 u hu, hc l0 v hv, hc l u hu, hb l0 (0 + 1) v hv] at h1
      have hsmL : comm (b l • u) (c l0 • v) = (b l * c l0) • comm u v := by
        simp only [comm, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, mul_comm (c l0) (b l)]
      have hsmR : comm (c l • u) (b l0 • v) = (c l * b l0) • comm u v := by
        simp only [comm, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, mul_comm (b l0) (c l)]
      rw [hsmL, hsmR] at h1
      have hdiff : (b l * c l0 - c l * b l0) • comm u v = 0 := by rw [sub_smul, h1, sub_self]
      have h0 := (smul_eq_zero.mp hdiff).resolve_right huv_ne
      dsimp only [β]
      field_simp [hcl0_ne]
      linear_combination h0
  -- Conclude `X i = β • h0` for all `i : ℤ`:
  refine ⟨β, fun i => ?_⟩
  apply sub_eq_zero.mp
  rw [← bondMapL_eq_zero_iff]
  intro u
  have hlin : bondMapL (X i - β • h0) u = bondMapL (X i) u - β • C u := by
    ext b1 b2; simp only [bondMapL, C, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro a' _; ring
  rw [hlin, ← sum_projWl_eq n u, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero; intro l _
  rw [hbL l i _ (projWl_mem_Wl n l u), hc l _ (projWl_mem_Wl n l u), hratio l, smul_smul, sub_self]

/-- **C02 on a periodic ring `ZMod N` (any `N ≥ 1`)**: immediate periodic specialization of
`two_site_constraint_physical`! -/
theorem two_site_constraint_physical_ring (n N : ℕ) [NeZero N] (hn : 1 ≤ n)
    (lam : Fin (n + 1) → ℝ) (hnc : NonconstantSpec lam) (X : ZMod N → Mat2 n)
    (htr1 : ∀ i : ZMod N, tr2_1 n (X i) = 0) (htr2 : ∀ i : ZMod N, tr2_2 n (X i) = 0)
    (heq : ∀ i : ZMod N, comm (embed12 n (X i)) (embed23 n (hTraceless n lam)) =
      comm (embed12 n (hTraceless n lam)) (embed23 n (X (i + 1)))) :
    ∃ b : ℂ, ∀ i : ZMod N, X i = b • hTraceless n lam := by
  let Xinf : ℤ → Mat2 n := fun k => X (k : ZMod N)
  rcases two_site_constraint_physical n hn lam hnc Xinf
    (fun k => htr1 (k : ZMod N)) (fun k => htr2 (k : ZMod N))
    (fun k => by simpa [Xinf] using heq (k : ZMod N)) with ⟨b, hb⟩
  refine ⟨b, fun i => ?_⟩
  have hi := hb (i.val : ℤ)
  simpa [Xinf, ZMod.natCast_zmod_val] using hi

/-! ### 5. Two-Site `SU(2)`-Invariant Matrices Are Symmetric (`Yᵀ = Y`) -/

/-- Every `SU(2)`-invariant two-site operator `Y : Mat2 n` is a linear combination of `pairProj n j`
and hence satisfies `Yᵀ = Y` (Appendix B, line 531). -/
lemma casimir2_transpose (n : ℕ) : (casimir2 n)ᵀ = casimir2 n := by
  have hkT : ∀ A B : Mat1 n, (kron A B)ᵀ = kron Aᵀ Bᵀ := by
    intro A B; ext ⟨a, b⟩ ⟨a', b'⟩; simp [kron, transpose_apply]
  have hSxT : (S2x n)ᵀ = S2x n := by
    simp only [S2x, transpose_add, hkT, SxMat_transpose, transpose_one]
  have hSyT : (S2y n)ᵀ = -S2y n := by
    simp only [S2y, transpose_add, hkT, SyMat_transpose, transpose_one]
    ext ⟨a, b⟩ ⟨a', b'⟩; simp [kron]; ring
  have hSzT : (S2z n)ᵀ = S2z n := by
    simp only [S2z, transpose_add, hkT, SzMat_transpose, transpose_one]
  simp only [casimir2, transpose_add, sq, transpose_mul, hSxT, hSyT, hSzT, neg_mul, mul_neg, neg_neg]

lemma pairProj_transpose (n : ℕ) (j : Fin (n + 1)) : (pairProj n j)ᵀ = pairProj n j := by
  have hlin : ∀ (a c : ℂ), (a • (casimir2 n - c • (1 : Mat2 n)))ᵀ = a • (casimir2 n - c • (1 : Mat2 n)) := by
    intro a c; simp only [transpose_smul, transpose_sub, casimir2_transpose, transpose_one]
  have hcomm : ∀ (a c a' c' : ℂ),
      (a • (casimir2 n - c • (1 : Mat2 n))) * (a' • (casimir2 n - c' • (1 : Mat2 n))) =
      (a' • (casimir2 n - c' • (1 : Mat2 n))) * (a • (casimir2 n - c • (1 : Mat2 n))) := by
    intro a c a' c'
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
    ext p q; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hprod : ∀ (L : List (ℂ × ℂ)),
      ((L.map fun p => p.1 • (casimir2 n - p.2 • (1 : Mat2 n))).prod)ᵀ =
      (L.map fun p => p.1 • (casimir2 n - p.2 • (1 : Mat2 n))).prod := by
    intro L; induction L with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.prod_cons, transpose_mul, ih, hlin]
      have hpc : ∀ (R : List (ℂ × ℂ)),
          (R.map fun q => q.1 • (casimir2 n - q.2 • (1 : Mat2 n))).prod *
          (p.1 • (casimir2 n - p.2 • (1 : Mat2 n))) =
          (p.1 • (casimir2 n - p.2 • (1 : Mat2 n))) *
          (R.map fun q => q.1 • (casimir2 n - q.2 • (1 : Mat2 n))).prod := by
        intro R; induction R with
        | nil => simp
        | cons q rs ihr =>
          simp only [List.map_cons, List.prod_cons]
          rw [Matrix.mul_assoc, ihr, ← Matrix.mul_assoc, hcomm q.1 q.2 p.1 p.2, Matrix.mul_assoc]
      exact hpc rest
  unfold pairProj
  let f : Fin (n + 1) → ℂ × ℂ := fun k =>
    ((1 / ((j.val : ℂ) * ((j.val : ℂ) + 1) - (k.val : ℂ) * ((k.val : ℂ) + 1))),
     ((k.val : ℂ) * ((k.val : ℂ) + 1)))
  have heq : (List.map (fun k : Fin (n + 1) =>
      (1 / ((j.val : ℂ) * ((j.val : ℂ) + 1) - (k.val : ℂ) * ((k.val : ℂ) + 1))) •
        (casimir2 n - ((k.val : ℂ) * ((k.val : ℂ) + 1)) • (1 : Mat2 n)))
      (List.filter (fun x => decide (x ≠ j)) (List.finRange (n + 1)))) =
      ((List.filter (fun x => decide (x ≠ j)) (List.finRange (n + 1))).map f).map
        fun p => p.1 • (casimir2 n - p.2 • (1 : Mat2 n)) := by
    rw [List.map_map]; rfl
  rw [heq]; exact hprod _

/-- Every `SU(2)`-invariant two-site operator `Y : Mat2 n` is a linear combination of `pairProj n j`
and hence satisfies `Yᵀ = Y` (Appendix B, line 531). -/
theorem su2_invariant2_symmetric (n : ℕ) (Y : Mat2 n) (hY : IsSU2Invariant2 n Y) : Yᵀ = Y := by
  rcases su2_invariant2_spectral_decomp n Y hY with ⟨lam, rfl⟩
  rw [transpose_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [transpose_smul, pairProj_transpose]

end AllSpin
