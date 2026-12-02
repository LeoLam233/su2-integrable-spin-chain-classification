import AllSpin.ThreeSiteRecoupling
import AllSpin.SU2Bridge
import Mathlib.Tactic

/-!
# Identification `F_phys n d = Matrix.of (recouplingF n d)` & Block Projection (`R01`)

This module proves:
1. Universal `su(2)` pair double-commutator identity (`su2_pair_double_comm`).
2. Exact tridiagonal matrix elements of `embed23 (casimir2 n)` in the orthonormal basis `e3L n d`
   of `H_{n, d}`:
   - `C23_diag` (`T_diag n d i`),
   - `C23_tridiag_zero` (`0` for `|i - j| ≥ 2`),
   - `C23_off_diag` (`T_off n d i`, from the single-point evaluation at `(0, i, d - i)`).
3. Exact identification `F_phys_eq_recouplingF : F_phys n d = Matrix.of (recouplingF n d)` for all
   `n ≥ 1` and `0 ≤ d ≤ n`, together with the cycle identity
   `recouplingF_cycle : parityDiag d * (F * parityDiag d * F) * parityDiag d = (-1)^d • F`.
4. Exact block-matrix projection lemmas `embed12_spectral_on_e3L`, `embed23_spectral_on_e3L`,
   `physicalRC_to_blockRC`, and `ybe_to_block_ybe`.
-/

noncomputable section

namespace AllSpin

open Matrix BigOperators Finset

/-! ### 1. Universal `su(2)` Pair Double-Commutator Identity -/

/-- Generic algebraic identity: for two commuting `su(2)` representations `A, B` with equal
Casimir `A² = B² = c • 1`, the total Casimir `C = (A + B)²` satisfies
`[C, [C, B_z]] = 2 (C B_z + B_z C) - 2 C (A_z + B_z)`. -/
lemma su2_pair_double_comm {R : Type*} [Ring R] [Algebra ℂ R]
    (Ax Ay Az Bx By Bz : R) (c : ℂ)
    (hAxy : Ax * Ay - Ay * Ax = Complex.I • Az)
    (hAyz : Ay * Az - Az * Ay = Complex.I • Ax)
    (hAzx : Az * Ax - Ax * Az = Complex.I • Ay)
    (hBxy : Bx * By - By * Bx = Complex.I • Bz)
    (hByz : By * Bz - Bz * By = Complex.I • Bx)
    (hBzx : Bz * Bx - Bx * Bz = Complex.I • By)
    (hAB_xx : Ax * Bx = Bx * Ax) (hAB_xy : Ax * By = By * Ax) (hAB_xz : Ax * Bz = Bz * Ax)
    (hAB_yx : Ay * Bx = Bx * Ay) (hAB_yy : Ay * By = By * Ay) (hAB_yz : Ay * Bz = Bz * Ay)
    (hAB_zx : Az * Bx = Bx * Az) (hAB_zy : Az * By = By * Az) (hAB_zz : Az * Bz = Bz * Az)
    (hA2 : Ax * Ax + Ay * Ay + Az * Az = c • (1 : R))
    (hB2 : Bx * Bx + By * By + Bz * Bz = c • (1 : R)) :
    let C := (Ax + Bx) * (Ax + Bx) + (Ay + By) * (Ay + By) + (Az + Bz) * (Az + Bz)
    (C * (C * Bz - Bz * C) - (C * Bz - Bz * C) * C) =
      (2 : ℂ) • (C * Bz + Bz * C) - (2 : ℂ) • (C * (Az + Bz)) := by
  intro C
  set K : R := Ax * Bx + Ay * By + Az * Bz
  have hC : C = (2 * c) • (1 : R) + (2 : ℂ) • K := by
    have h1 : C = (Ax * Ax + Ay * Ay + Az * Az) + (Bx * Bx + By * By + Bz * Bz) + (2 : ℂ) • K := by
      simp only [C, K, two_smul, add_mul, mul_add]
      rw [hAB_xx, hAB_yy, hAB_zz]
      abel
    rw [h1, hA2, hB2, ← add_smul, two_mul]
  -- Step 1: `[K, Bz] = I • (Ay * Bx - Ax * By)`
  have hKBz : K * Bz - Bz * K = Complex.I • (Ay * Bx - Ax * By) := by
    have h1 : Ax * Bx * Bz - Bz * (Ax * Bx) = -(Complex.I • (Ax * By)) := by
      calc Ax * Bx * Bz - Bz * (Ax * Bx)
          = Ax * (Bx * Bz - Bz * Bx) := by rw [← mul_assoc, ← hAB_xz]; noncomm_ring
        _ = Ax * (-(Complex.I • By)) := by
            have : Bx * Bz - Bz * Bx = -(Complex.I • By) := by rw [← hBzx]; abel
            rw [this]
        _ = -(Complex.I • (Ax * By)) := by simp [mul_neg, Algebra.mul_smul_comm]
    have h2 : Ay * By * Bz - Bz * (Ay * By) = Complex.I • (Ay * Bx) := by
      calc Ay * By * Bz - Bz * (Ay * By)
          = Ay * (By * Bz - Bz * By) := by rw [← mul_assoc, ← hAB_yz]; noncomm_ring
        _ = Ay * (Complex.I • Bx) := by rw [hByz]
        _ = Complex.I • (Ay * Bx) := by simp [Algebra.mul_smul_comm]
    have h3 : Az * Bz * Bz - Bz * (Az * Bz) = 0 := by
      rw [← mul_assoc, hAB_zz]; noncomm_ring
    calc K * Bz - Bz * K
        = (Ax * Bx * Bz - Bz * (Ax * Bx)) + (Ay * By * Bz - Bz * (Ay * By)) +
          (Az * Bz * Bz - Bz * (Az * Bz)) := by dsimp [K]; noncomm_ring
      _ = -(Complex.I • (Ax * By)) + Complex.I • (Ay * Bx) + 0 := by rw [h1, h2, h3]
      _ = Complex.I • (Ay * Bx - Ax * By) := by rw [smul_sub, add_zero, sub_eq_neg_add]
  have hCBz : C * Bz - Bz * C = (2 * Complex.I) • (Ay * Bx - Ax * By) := by
    rw [hC]
    have h1 : ((2 * c) • (1 : R)) * Bz - Bz * ((2 * c) • (1 : R)) = 0 := by
      simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    calc ((2 * c) • (1 : R) + (2 : ℂ) • K) * Bz - Bz * ((2 * c) • (1 : R) + (2 : ℂ) • K)
        = (((2 * c) • (1 : R)) * Bz - Bz * ((2 * c) • (1 : R))) + (2 : ℂ) • (K * Bz - Bz * K) := by
          simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
          abel
      _ = (2 : ℂ) • (Complex.I • (Ay * Bx - Ax * By)) := by rw [h1, zero_add, hKBz]
      _ = (2 * Complex.I) • (Ay * Bx - Ax * By) := by rw [smul_smul]
  -- Step 2: Compute `[K, Ay * Bx - Ax * By]`!
  -- Key helper: `Ax * Ay = Ay * Ax + I • Az`, etc., and `Bx * By = By * Bx + I • Bz`, etc.
  have hA_yx : Ay * Ax = Ax * Ay - Complex.I • Az := by rw [← hAxy]; abel
  have hA_zy : Az * Ay = Ay * Az - Complex.I • Ax := by rw [← hAyz]; abel
  have hA_xz : Ax * Az = Az * Ax - Complex.I • Ay := by rw [← hAzx]; abel
  have hB_yx : By * Bx = Bx * By - Complex.I • Bz := by rw [← hBxy]; abel
  have hB_zy : Bz * By = By * Bz - Complex.I • Bx := by rw [← hByz]; abel
  have hB_xz : Bx * Bz = Bz * Bx - Complex.I • By := by rw [← hBzx]; abel
  -- Term 1: `[Ax * Bx, Ay * Bx - Ax * By] = I • (Az * Bx * Bx - Ax * Ax * Bz)`
  have hT1 : (Ax * Bx) * (Ay * Bx - Ax * By) - (Ay * Bx - Ax * By) * (Ax * Bx) =
      Complex.I • (Az * Bx * Bx - Ax * Ax * Bz) := by
    have e1 : (Ax * Bx) * (Ay * Bx) - (Ay * Bx) * (Ax * Bx) = Complex.I • (Az * Bx * Bx) := by
      have : (Ax * Bx) * (Ay * Bx) = (Ax * Ay) * (Bx * Bx) := by
        calc (Ax * Bx) * (Ay * Bx) = Ax * (Bx * Ay) * Bx := by noncomm_ring
          _ = Ax * (Ay * Bx) * Bx := by rw [hAB_yx]
          _ = (Ax * Ay) * (Bx * Bx) := by noncomm_ring
      have : (Ay * Bx) * (Ax * Bx) = (Ay * Ax) * (Bx * Bx) := by
        calc (Ay * Bx) * (Ax * Bx) = Ay * (Bx * Ax) * Bx := by noncomm_ring
          _ = Ay * (Ax * Bx) * Bx := by rw [hAB_xx]
          _ = (Ay * Ax) * (Bx * Bx) := by noncomm_ring
      rw [‹(Ax * Bx) * (Ay * Bx) = _›, ‹(Ay * Bx) * (Ax * Bx) = _›, ← sub_mul, hAxy,
          Algebra.smul_mul_assoc, mul_assoc]
    have e2 : (Ax * Bx) * (Ax * By) - (Ax * By) * (Ax * Bx) = Complex.I • (Ax * Ax * Bz) := by
      have : (Ax * Bx) * (Ax * By) = (Ax * Ax) * (Bx * By) := by
        calc (Ax * Bx) * (Ax * By) = Ax * (Bx * Ax) * By := by noncomm_ring
          _ = Ax * (Ax * Bx) * By := by rw [hAB_xx]
          _ = (Ax * Ax) * (Bx * By) := by noncomm_ring
      have : (Ax * By) * (Ax * Bx) = (Ax * Ax) * (By * Bx) := by
        calc (Ax * By) * (Ax * Bx) = Ax * (By * Ax) * Bx := by noncomm_ring
          _ = Ax * (Ax * By) * Bx := by rw [hAB_xy]
          _ = (Ax * Ax) * (By * Bx) := by noncomm_ring
      rw [‹(Ax * Bx) * (Ax * By) = _›, ‹(Ax * By) * (Ax * Bx) = _›, ← mul_sub, hBxy,
          Algebra.mul_smul_comm]
    calc (Ax * Bx) * (Ay * Bx - Ax * By) - (Ay * Bx - Ax * By) * (Ax * Bx)
        = ((Ax * Bx) * (Ay * Bx) - (Ay * Bx) * (Ax * Bx)) -
          ((Ax * Bx) * (Ax * By) - (Ax * By) * (Ax * Bx)) := by noncomm_ring
      _ = Complex.I • (Az * Bx * Bx) - Complex.I • (Ax * Ax * Bz) := by rw [e1, e2]
      _ = Complex.I • (Az * Bx * Bx - Ax * Ax * Bz) := by rw [smul_sub]
  -- Term 2: `[Ay * By, Ay * Bx - Ax * By] = I • (Az * By * By - Ay * Ay * Bz)`
  have hT2 : (Ay * By) * (Ay * Bx - Ax * By) - (Ay * Bx - Ax * By) * (Ay * By) =
      Complex.I • (Az * By * By - Ay * Ay * Bz) := by
    have e1 : (Ay * By) * (Ay * Bx) - (Ay * Bx) * (Ay * By) = -(Complex.I • (Ay * Ay * Bz)) := by
      have : (Ay * By) * (Ay * Bx) = (Ay * Ay) * (By * Bx) := by
        calc (Ay * By) * (Ay * Bx) = Ay * (By * Ay) * Bx := by noncomm_ring
          _ = Ay * (Ay * By) * Bx := by rw [hAB_yy]
          _ = (Ay * Ay) * (By * Bx) := by noncomm_ring
      have : (Ay * Bx) * (Ay * By) = (Ay * Ay) * (Bx * By) := by
        calc (Ay * Bx) * (Ay * By) = Ay * (Bx * Ay) * By := by noncomm_ring
          _ = Ay * (Ay * Bx) * By := by rw [hAB_yx]
          _ = (Ay * Ay) * (Bx * By) := by noncomm_ring
      rw [‹(Ay * By) * (Ay * Bx) = _›, ‹(Ay * Bx) * (Ay * By) = _›, ← mul_sub]
      have : By * Bx - Bx * By = -(Complex.I • Bz) := by rw [← hBxy]; abel
      rw [this, mul_neg, Algebra.mul_smul_comm]
    have e2 : (Ay * By) * (Ax * By) - (Ax * By) * (Ay * By) = -(Complex.I • (Az * By * By)) := by
      have : (Ay * By) * (Ax * By) = (Ay * Ax) * (By * By) := by
        calc (Ay * By) * (Ax * By) = Ay * (By * Ax) * By := by noncomm_ring
          _ = Ay * (Ax * By) * By := by rw [hAB_xy]
          _ = (Ay * Ax) * (By * By) := by noncomm_ring
      have : (Ax * By) * (Ay * By) = (Ax * Ay) * (By * By) := by
        calc (Ax * By) * (Ay * By) = Ax * (By * Ay) * By := by noncomm_ring
          _ = Ax * (Ay * By) * By := by rw [hAB_yy]
          _ = (Ax * Ay) * (By * By) := by noncomm_ring
      rw [‹(Ay * By) * (Ax * By) = _›, ‹(Ax * By) * (Ay * By) = _›, ← sub_mul]
      have : Ay * Ax - Ax * Ay = -(Complex.I • Az) := by rw [← hAxy]; abel
      rw [this, neg_mul, Algebra.smul_mul_assoc, mul_assoc]
    calc (Ay * By) * (Ay * Bx - Ax * By) - (Ay * Bx - Ax * By) * (Ay * By)
        = ((Ay * By) * (Ay * Bx) - (Ay * Bx) * (Ay * By)) -
          ((Ay * By) * (Ax * By) - (Ax * By) * (Ay * By)) := by noncomm_ring
      _ = -(Complex.I • (Ay * Ay * Bz)) - -(Complex.I • (Az * By * By)) := by rw [e1, e2]
      _ = Complex.I • (Az * By * By - Ay * Ay * Bz) := by rw [smul_sub]; abel
  -- Term 3: `[Az * Bz, Ay * Bx - Ax * By] = -I • ((Ax*Bx + Ay*By)*Bz + Bz*(Ax*Bx + Ay*By)) + I • ((Ax*Bx + Ay*By)*Az + ...)`
  -- Even cleaner: `[Az*Bz, Ay*Bx] = [Az, Ay]*Bz*Bx + Ay*Az*[Bz, Bx]`
  --                               = -I*Ax*Bz*Bx + I*Ay*Az*By
  --               `[Az*Bz, -Ax*By] = -[Az, Ax]*Bz*By - Ax*Az*[Bz, By]`
  --                                = -I*Ay*Bz*By + I*Ax*Az*Bx
  -- Sum = I * (Ax*Az*Bx + Ay*Az*By - Ax*Bz*Bx - Ay*Bz*By)
  --     = I * (K * Az - Az * Az * Bz - K * Bz + Az * Bz * Bz)? Wait: check order of Ax*Az vs Az*Ax!
  -- Actually: `Ax*Bx*Az = (Ax*Az)*Bx` and `Bz*Ax*Bx = Ax*(Bz*Bx)`!
  -- Check: `Az*Bx*Bx + Az*By*By = Az*(c - Bz^2)` and `Ax*Ax*Bz + Ay*Ay*Bz = (c - Az^2)*Bz`!
  -- Combine ALL THREE:
  -- `[K, Ay*Bx - Ax*By] = I • (Az*(c - Bz^2) - (c - Az^2)*Bz + (Ax*Az*Bx + Ay*Az*By - Ax*Bz*Bx - Ay*Bz*By))`
  -- Now compare `(Ax*Az*Bx + Ay*Az*By) + Az*Az*Bz = (Ax*Bx + Ay*By + Az*Bz)*Az ?` NO: `Ax*Az*Bx = (Ax*Bx)*Az` (since `[Az, Bx] = 0`!)
  -- WAIT A SECOND!! `[Az, Bx] = 0` AND `[Az, By] = 0` AND `[Ax, Bz] = 0` AND `[Ay, Bz] = 0`!!
  -- SO:
  --   `Ax*Az*Bx + Ay*Az*By + Az*Az*Bz = K * Az`? Wait: `Az*Az*Bz = Az*Bz*Az`! YES!!
  --   `-Ax*Bz*Bx - Ay*Bz*By - Az*Bz*Bz = -Bz * K`!! (since `[Ax, Bz] = 0, [Ay, Bz] = 0, [Az, Bz] = 0`!!)
  -- Wait: we ALSO have `K * Bz`? Let's check exact order!
  have hT3 : (Az * Bz) * (Ay * Bx - Ax * By) - (Ay * Bx - Ax * By) * (Az * Bz) =
      Complex.I • (Ax * Az * Bx + Ay * Az * By - Ax * Bz * Bx - Ay * Bz * By) := by
    have e1 : (Az * Bz) * (Ay * Bx) - (Ay * Bx) * (Az * Bz) =
        Complex.I • (Ay * Az * By - Ax * Bz * Bx) := by
      have hL : (Az * Bz) * (Ay * Bx) = (Az * Ay) * (Bz * Bx) := by
        calc (Az * Bz) * (Ay * Bx) = Az * (Bz * Ay) * Bx := by noncomm_ring
          _ = Az * (Ay * Bz) * Bx := by rw [← hAB_yz]
          _ = (Az * Ay) * (Bz * Bx) := by noncomm_ring
      have hR : (Ay * Bx) * (Az * Bz) = (Ay * Az) * (Bx * Bz) := by
        calc (Ay * Bx) * (Az * Bz) = Ay * (Bx * Az) * Bz := by noncomm_ring
          _ = Ay * (Az * Bx) * Bz := by rw [← hAB_zx]
          _ = (Ay * Az) * (Bx * Bz) := by noncomm_ring
      rw [hL, hR]
      calc (Az * Ay) * (Bz * Bx) - (Ay * Az) * (Bx * Bz)
          = (Az * Ay - Ay * Az) * (Bz * Bx) + (Ay * Az) * (Bz * Bx - Bx * Bz) := by noncomm_ring
        _ = (-(Complex.I • Ax)) * (Bz * Bx) + (Ay * Az) * (Complex.I • By) := by
            have : Az * Ay - Ay * Az = -(Complex.I • Ax) := by rw [← hAyz]; abel
            rw [this, hBzx]
        _ = Complex.I • (Ay * Az * By - Ax * Bz * Bx) := by
            simp only [neg_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub, mul_assoc]
            abel
    have e2 : (Az * Bz) * (Ax * By) - (Ax * By) * (Az * Bz) =
        Complex.I • (Ay * Bz * By - Ax * Az * Bx) := by
      have hL : (Az * Bz) * (Ax * By) = (Az * Ax) * (Bz * By) := by
        calc (Az * Bz) * (Ax * By) = Az * (Bz * Ax) * By := by noncomm_ring
          _ = Az * (Ax * Bz) * By := by rw [← hAB_xz]
          _ = (Az * Ax) * (Bz * By) := by noncomm_ring
      have hR : (Ax * By) * (Az * Bz) = (Ax * Az) * (By * Bz) := by
        calc (Ax * By) * (Az * Bz) = Ax * (By * Az) * Bz := by noncomm_ring
          _ = Ax * (Az * By) * Bz := by rw [← hAB_zy]
          _ = (Ax * Az) * (By * Bz) := by noncomm_ring
      rw [hL, hR]
      calc (Az * Ax) * (Bz * By) - (Ax * Az) * (By * Bz)
          = (Az * Ax - Ax * Az) * (Bz * By) + (Ax * Az) * (Bz * By - By * Bz) := by noncomm_ring
        _ = (Complex.I • Ay) * (Bz * By) + (Ax * Az) * (-(Complex.I • Bx)) := by
            have : Bz * By - By * Bz = -(Complex.I • Bx) := by rw [← hByz]; abel
            rw [hAzx, this]
        _ = Complex.I • (Ay * Bz * By - Ax * Az * Bx) := by
            simp only [mul_neg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub, mul_assoc]
            abel
    calc (Az * Bz) * (Ay * Bx - Ax * By) - (Ay * Bx - Ax * By) * (Az * Bz)
        = ((Az * Bz) * (Ay * Bx) - (Ay * Bx) * (Az * Bz)) -
          ((Az * Bz) * (Ax * By) - (Ax * By) * (Az * Bz)) := by noncomm_ring
      _ = Complex.I • (Ay * Az * By - Ax * Bz * Bx) -
          Complex.I • (Ay * Bz * By - Ax * Az * Bx) := by rw [e1, e2]
      _ = Complex.I • (Ax * Az * Bx + Ay * Az * By - Ax * Bz * Bx - Ay * Bz * By) := by
          rw [← smul_sub]; congr 1; abel
  -- Combine T1 + T2 + T3:
  have hK2 : K * (Ay * Bx - Ax * By) - (Ay * Bx - Ax * By) * K =
      Complex.I • (c • (Az - Bz) + K * Az - Bz * K) := by
    have hsum :
        (Az * Bx * Bx - Ax * Ax * Bz) + (Az * By * By - Ay * Ay * Bz) +
        (Ax * Az * Bx + Ay * Az * By - Ax * Bz * Bx - Ay * Bz * By) =
        c • (Az - Bz) + K * Az - Bz * K := by
      have hBxy2 : Bx * Bx + By * By = c • (1 : R) - Bz * Bz := by rw [← hB2]; abel
      have hAxy2 : Ax * Ax + Ay * Ay = c • (1 : R) - Az * Az := by rw [← hA2]; abel
      have hKAz : K * Az = Ax * Az * Bx + Ay * Az * By + Az * Az * Bz := by
        dsimp only [K]
        calc (Ax * Bx + Ay * By + Az * Bz) * Az
            = Ax * (Bx * Az) + Ay * (By * Az) + Az * (Bz * Az) := by noncomm_ring
          _ = Ax * (Az * Bx) + Ay * (Az * By) + Az * (Az * Bz) := by rw [← hAB_zx, ← hAB_zy, ← hAB_zz]
          _ = Ax * Az * Bx + Ay * Az * By + Az * Az * Bz := by noncomm_ring
      have hBzK : Bz * K = Ax * Bz * Bx + Ay * Bz * By + Az * Bz * Bz := by
        dsimp only [K]
        calc Bz * (Ax * Bx + Ay * By + Az * Bz)
            = (Bz * Ax) * Bx + (Bz * Ay) * By + (Bz * Az) * Bz := by noncomm_ring
          _ = (Ax * Bz) * Bx + (Ay * Bz) * By + (Az * Bz) * Bz := by rw [← hAB_xz, ← hAB_yz, ← hAB_zz]
          _ = Ax * Bz * Bx + Ay * Bz * By + Az * Bz * Bz := by noncomm_ring
      calc (Az * Bx * Bx - Ax * Ax * Bz) + (Az * By * By - Ay * Ay * Bz) +
            (Ax * Az * Bx + Ay * Az * By - Ax * Bz * Bx - Ay * Bz * By)
          = Az * (Bx * Bx + By * By) - (Ax * Ax + Ay * Ay) * Bz +
            (Ax * Az * Bx + Ay * Az * By - Ax * Bz * Bx - Ay * Bz * By) := by noncomm_ring
        _ = Az * (c • (1 : R) - Bz * Bz) - (c • (1 : R) - Az * Az) * Bz +
            (Ax * Az * Bx + Ay * Az * By - Ax * Bz * Bx - Ay * Bz * By) := by rw [hBxy2, hAxy2]
        _ = c • (Az - Bz) + (Ax * Az * Bx + Ay * Az * By + Az * Az * Bz) -
            (Ax * Bz * Bx + Ay * Bz * By + Az * Bz * Bz) := by
            simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
              mul_one, one_mul, smul_sub, mul_assoc]
            abel
        _ = c • (Az - Bz) + K * Az - Bz * K := by rw [hKAz, hBzK]
    calc K * (Ay * Bx - Ax * By) - (Ay * Bx - Ax * By) * K
        = ((Ax * Bx) * (Ay * Bx - Ax * By) - (Ay * Bx - Ax * By) * (Ax * Bx)) +
          ((Ay * By) * (Ay * Bx - Ax * By) - (Ay * Bx - Ax * By) * (Ay * By)) +
          ((Az * Bz) * (Ay * Bx - Ax * By) - (Ay * Bx - Ax * By) * (Az * Bz)) := by
            dsimp only [K]; noncomm_ring
      _ = Complex.I • (Az * Bx * Bx - Ax * Ax * Bz) +
          Complex.I • (Az * By * By - Ay * Ay * Bz) +
          Complex.I • (Ax * Az * Bx + Ay * Az * By - Ax * Bz * Bx - Ay * Bz * By) := by
            rw [hT1, hT2, hT3]
      _ = Complex.I • (c • (Az - Bz) + K * Az - Bz * K) := by
            rw [← smul_add, ← smul_add, hsum]
  -- Wait: notice `K * (Az + Bz) = (Az + Bz) * K`? YES! Because `C` commutes with `Az + Bz`!
  -- Let's verify `K * Az + K * Bz = Az * K + Bz * K` (so `K * Az - Bz * K = -(K * Bz + Bz * K) + K * (Az + Bz)`!!):
  -- YES! `K * Az - Bz * K = K * (Az + Bz) - (K * Bz + Bz * K)` — NO COMMUTATION NEEDED, THAT'S JUST `abel`!!
  -- Wait: check the sign!
  -- `C * [C, Bz] - [C, Bz] * C = (2 • K) * ((2 * I) • X) - ... = (4 * I) • [K, X]`
  -- `= (4 * I) • (I • (c • (Az - Bz) + K * Az - Bz * K))`
  -- `= (-4) • (c • (Az - Bz) + K * (Az + Bz) - (K * Bz + Bz * K))`
  -- `= 4 • (K * Bz + Bz * K) - 4 • (K * (Az + Bz)) + (4 * c) • (Bz - Az)`
  -- Meanwhile RHS:
  -- `2 • (C * Bz + Bz * C) - 2 • (C * (Az + Bz))`
  -- `= 2 • ((4*c) • Bz + 2 • (K * Bz + Bz * K)) - 2 • ((2*c) • (Az + Bz) + 2 • (K * (Az + Bz)))`
  -- `= 4 • (K * Bz + Bz * K) - 4 • (K * (Az + Bz)) + (4 * c) • (Bz - Az)`!!
  -- EXACT MATCH!!
  rw [hCBz]
  have hLHS :
      C * ((2 * Complex.I) • (Ay * Bx - Ax * By)) - ((2 * Complex.I) • (Ay * Bx - Ax * By)) * C =
      (-4 : ℂ) • (c • (Az - Bz) + K * Az - Bz * K) := by
    rw [hC]
    set X := Ay * Bx - Ax * By
    have h1 : ((2 * c) • (1 : R)) * ((2 * Complex.I) • X) -
              ((2 * Complex.I) • X) * ((2 * c) • (1 : R)) = 0 := by
      simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm]
    calc ((2 * c) • (1 : R) + (2 : ℂ) • K) * ((2 * Complex.I) • X) -
          ((2 * Complex.I) • X) * ((2 * c) • (1 : R) + (2 : ℂ) • K)
        = (((2 * c) • (1 : R)) * ((2 * Complex.I) • X) -
           ((2 * Complex.I) • X) * ((2 * c) • (1 : R))) +
          (4 * Complex.I) • (K * X - X * K) := by
            have ha : (2 : ℂ) • K * ((2 * Complex.I) • X) = (4 * Complex.I) • (K * X) := by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; congr 1; ring
            have hb : ((2 * Complex.I) • X) * ((2 : ℂ) • K) = (4 * Complex.I) • (X * K) := by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; congr 1; ring
            simp only [add_mul, mul_add, ha, hb, smul_sub]
            abel
      _ = (4 * Complex.I) • (Complex.I • (c • (Az - Bz) + K * Az - Bz * K)) := by
            rw [h1, zero_add, hK2]
      _ = (-4 : ℂ) • (c • (Az - Bz) + K * Az - Bz * K) := by
            rw [smul_smul]
            congr 1
            have : Complex.I * Complex.I = -1 := Complex.I_mul_I
            linear_combination 4 * this
  rw [hLHS, hC]
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    one_mul, mul_one, smul_add, smul_sub, smul_smul]
  have h1 : (-4 : ℂ) * c = -(4 * c) := by ring
  have h2 : (2 : ℂ) * (2 * c) = 4 * c := by ring
  have h3 : (2 : ℂ) * 2 = 4 := by ring
  rw [h1, h2, h3]
  module

/-! ### 2. Three-Site Spin Components & `C23` Tridiagonality on `H_{n, d}` -/

/-- Site-1, Site-2, Site-3 single-site operator embeddings on `Site3 n`. -/
def op1 (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Site3 n) (Site3 n) ℂ :=
  embed12 n (kron A 1)

def op2 (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Site3 n) (Site3 n) ℂ :=
  embed12 n (kron 1 A)

lemma op1_mul (n : ℕ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    op1 n A * op1 n B = op1 n (A * B) := by
  simp only [op1, ← embed12_mul, kron_mul, Matrix.one_mul]

lemma op2_mul (n : ℕ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    op2 n A * op2 n B = op2 n (A * B) := by
  simp only [op2, ← embed12_mul, kron_mul, Matrix.one_mul]

lemma op3_mul (n : ℕ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    op3 n A * op3 n B = op3 n (A * B) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [op3, mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, one_mul, ← Finset.mul_sum]
      by_cases h : a = a' ∧ b = b' <;> simp [h]
    · intro y _ hy; simp [hy, Ne.symm hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; simp [hx, Ne.symm hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma op1_comm_op2 (n : ℕ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    op1 n A * op2 n B = op2 n B * op1 n A := by
  simp only [op1, op2, ← embed12_mul, kron_mul, Matrix.one_mul, Matrix.mul_one]

lemma embed12_comm_op3 (n : ℕ) (A : Matrix (Site2 n) (Site2 n) ℂ)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    embed12 n A * op3 n B = op3 n B * embed12 n A := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [mul_apply, embed12, op3, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a']
  · rw [Finset.sum_eq_single b']
    · rw [Finset.sum_eq_single c]
      · simp only [↓reduceIte, mul_one, one_mul]
        symm
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single c']
            · simp; ring
            · intro z _ hz; simp [hz, Ne.symm hz]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro y _ hy; simp [hy, Ne.symm hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hx; simp [hx, Ne.symm hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hz; simp [hz, Ne.symm hz]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y _ hy; simp [hy, Ne.symm hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; simp [hx, Ne.symm hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma op1_add_op2_eq_embed12 (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    op1 n A + op2 n A = embed12 n (kron A 1 + kron 1 A) := by
  simp only [op1, op2, ← embed12_add]

lemma op1_casimir (n : ℕ) :
    op1 n (SxMat n) * op1 n (SxMat n) + op1 n (SyMat n) * op1 n (SyMat n) +
      op1 n (SzMat n) * op1 n (SzMat n) =
    ((((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) : ℝ) : ℂ) • (1 : Matrix (Site3 n) (Site3 n) ℂ) := by
  have hcas : SxMat n * SxMat n + SyMat n * SyMat n + SzMat n * SzMat n =
      ((((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) : ℝ) : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    simpa [pow_two] using casimir_eq n
  rw [op1_mul, op1_mul, op1_mul]; dsimp only [op1]; rw [← embed12_add, ← embed12_add]
  have hk : kron (SxMat n * SxMat n) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) +
      kron (SyMat n * SyMat n) 1 + kron (SzMat n * SzMat n) 1 =
      kron (SxMat n * SxMat n + SyMat n * SyMat n + SzMat n * SzMat n) 1 := by
    ext ⟨a, b⟩ ⟨a', b'⟩; simp [kron, add_mul]
  rw [hk, hcas]
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [embed12, kron, Matrix.of_apply, Matrix.smul_apply, one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : c = c' <;> simp [h1, h2, h3]

lemma op2_casimir (n : ℕ) :
    op2 n (SxMat n) * op2 n (SxMat n) + op2 n (SyMat n) * op2 n (SyMat n) +
      op2 n (SzMat n) * op2 n (SzMat n) =
    ((((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) : ℝ) : ℂ) • (1 : Matrix (Site3 n) (Site3 n) ℂ) := by
  have hcas : SxMat n * SxMat n + SyMat n * SyMat n + SzMat n * SzMat n =
      ((((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) : ℝ) : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    simpa [pow_two] using casimir_eq n
  rw [op2_mul, op2_mul, op2_mul]; dsimp only [op2]; rw [← embed12_add, ← embed12_add]
  have hk : kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (SxMat n * SxMat n) +
      kron 1 (SyMat n * SyMat n) + kron 1 (SzMat n * SzMat n) =
      kron 1 (SxMat n * SxMat n + SyMat n * SyMat n + SzMat n * SzMat n) := by
    ext ⟨a, b⟩ ⟨a', b'⟩; simp [kron, mul_add]
  rw [hk, hcas]
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [embed12, kron, Matrix.of_apply, Matrix.smul_apply, one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : c = c' <;> simp [h1, h2, h3]

lemma op3_casimir (n : ℕ) :
    op3 n (SxMat n) * op3 n (SxMat n) + op3 n (SyMat n) * op3 n (SyMat n) +
      op3 n (SzMat n) * op3 n (SzMat n) =
    ((((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) : ℝ) : ℂ) • (1 : Matrix (Site3 n) (Site3 n) ℂ) := by
  have hcas : SxMat n * SxMat n + SyMat n * SyMat n + SzMat n * SzMat n =
      ((((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) : ℝ) : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    simpa [pow_two] using casimir_eq n
  simp only [op3_mul]
  have hsum : op3 n (SxMat n * SxMat n) + op3 n (SyMat n * SyMat n) + op3 n (SzMat n * SzMat n) =
      op3 n (SxMat n * SxMat n + SyMat n * SyMat n + SzMat n * SzMat n) := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩; simp [op3, mul_add]
  rw [hsum, hcas]
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [op3, Matrix.of_apply, Matrix.smul_apply, one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : c = c' <;> simp [h1, h2, h3]

/-- Total three-site Casimir `C_{123} = (S_1 + S_2 + S_3)²`. -/
def casimir3 (n : ℕ) : Matrix (Site3 n) (Site3 n) ℂ :=
  (op1 n (SxMat n) + op2 n (SxMat n) + op3 n (SxMat n)) ^ 2 +
  (op1 n (SyMat n) + op2 n (SyMat n) + op3 n (SyMat n)) ^ 2 +
  (op1 n (SzMat n) + op2 n (SzMat n) + op3 n (SzMat n)) ^ 2

lemma casimir3_eq_pm (n : ℕ) :
    casimir3 n = S3m n * S3p n + S3z n ^ 2 + S3z n := by
  have hx : op1 n (SxMat n) + op2 n (SxMat n) + op3 n (SxMat n) =
      (1 / 2 : ℂ) • (S3p n + S3m n) := by
    rw [op1_add_op2_eq_embed12]
    have h2x : kron (SxMat n) 1 + kron 1 (SxMat n) = (1 / 2 : ℂ) • (S2p n + S2m n) := by
      simpa [S2x] using S2x_eq_pm n
    rw [h2x, embed12_smul, embed12_add, SxMat]
    have h3x : op3 n ((1 / 2 : ℂ) • (SpMat n + SmMat n)) = (1 / 2 : ℂ) • (op3 n (SpMat n) + op3 n (SmMat n)) := by
      ext ⟨a, b, c⟩ ⟨a', b', c'⟩; simp [op3, mul_add]
    rw [h3x, ← smul_add]; dsimp only [S3p, S3m]; congr 1; abel
  have hy : op1 n (SyMat n) + op2 n (SyMat n) + op3 n (SyMat n) =
      (1 / (2 * Complex.I)) • (S3p n - S3m n) := by
    rw [op1_add_op2_eq_embed12]
    have h2y : kron (SyMat n) 1 + kron 1 (SyMat n) = (1 / (2 * Complex.I)) • (S2p n - S2m n) := by
      simpa [S2y] using S2y_eq_pm n
    rw [h2y, embed12_smul]
    have hsub12 : embed12 n (S2p n - S2m n) = embed12 n (S2p n) - embed12 n (S2m n) := by
      ext ⟨a, b, c⟩ ⟨a', b', c'⟩; simp only [embed12, Matrix.sub_apply, Matrix.of_apply]; by_cases hc : c = c' <;> simp [hc]
    rw [hsub12, SyMat]
    have h3y : op3 n ((1 / (2 * Complex.I)) • (SpMat n - SmMat n)) =
        (1 / (2 * Complex.I)) • (op3 n (SpMat n) - op3 n (SmMat n)) := by
      ext ⟨a, b, c⟩ ⟨a', b', c'⟩; by_cases hab : a = a' ∧ b = b' <;> simp [op3, hab] <;> ring
    rw [h3y, ← smul_add]; dsimp only [S3p, S3m]; congr 1; abel
  have hz : op1 n (SzMat n) + op2 n (SzMat n) + op3 n (SzMat n) = S3z n := by
    simp only [S3z, S2z, ← op1_add_op2_eq_embed12]
  have hcomm_pm : S3p n * S3m n - S3m n * S3p n = (2 : ℂ) • S3z n := by
    have h12 : embed12 n (S2p n) * embed12 n (S2m n) - embed12 n (S2m n) * embed12 n (S2p n) =
        (2 : ℂ) • embed12 n (S2z n) := by
      rw [← embed12_mul, ← embed12_mul, ← embed12_smul]
      have h := comm_S2p_S2m n
      dsimp only [comm] at h
      ext ⟨a, b, c⟩ ⟨a', b', c'⟩
      have hab := congrFun (congrFun h (a, b)) (a', b')
      simp only [Matrix.sub_apply, Matrix.smul_apply, embed12, Matrix.of_apply, smul_eq_mul] at hab ⊢
      by_cases hc : c = c' <;> simp [hc, hab]
    have h3 : op3 n (SpMat n) * op3 n (SmMat n) - op3 n (SmMat n) * op3 n (SpMat n) =
        (2 : ℂ) • op3 n (SzMat n) := by
      rw [op3_mul, op3_mul]
      have h := comm_Sp_Sm n
      dsimp only [comm] at h
      ext ⟨a, b, c⟩ ⟨a', b', c'⟩
      have hcc := congrFun (congrFun h c) c'
      simp only [Matrix.sub_apply, Matrix.smul_apply, op3, Matrix.of_apply, smul_eq_mul] at hcc ⊢
      by_cases hab : a = a' ∧ b = b' <;> simp [hab, hcc]
    have hc1 := embed12_comm_op3 n (S2p n) (SmMat n)
    have hc2 := embed12_comm_op3 n (S2m n) (SpMat n)
    calc S3p n * S3m n - S3m n * S3p n
        = (embed12 n (S2p n) * embed12 n (S2m n) - embed12 n (S2m n) * embed12 n (S2p n)) +
          (op3 n (SpMat n) * op3 n (SmMat n) - op3 n (SmMat n) * op3 n (SpMat n)) +
          (embed12 n (S2p n) * op3 n (SmMat n) - op3 n (SmMat n) * embed12 n (S2p n)) +
          (op3 n (SpMat n) * embed12 n (S2m n) - embed12 n (S2m n) * op3 n (SpMat n)) := by
            dsimp only [S3p, S3m]; noncomm_ring
      _ = (2 : ℂ) • embed12 n (S2z n) + (2 : ℂ) • op3 n (SzMat n) + 0 + 0 := by
            rw [h12, h3, hc1, hc2, sub_self, sub_self]
      _ = (2 : ℂ) • S3z n := by rw [add_zero, add_zero, ← smul_add]; rfl
  unfold casimir3
  rw [hx, hy, hz, pow_two, pow_two]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h1 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by norm_num
  have h2 : (1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) = -(1 / 4 : ℂ) := by
    rw [div_mul_div_comm, one_mul,
      show (2 * Complex.I) * (2 * Complex.I) = (-4 : ℂ) by linear_combination 4 * Complex.I_mul_I]
    ring
  rw [h1, h2]
  have hpm : (1 / 4 : ℂ) • ((S3p n + S3m n) * (S3p n + S3m n)) +
      (-(1 / 4 : ℂ)) • ((S3p n - S3m n) * (S3p n - S3m n)) =
      (1 / 2 : ℂ) • (S3p n * S3m n + S3m n * S3p n) := by
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hpm]
  ext p q
  have hc := congrFun (congrFun hcomm_pm p) q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hc ⊢
  linear_combination (1 / 2 : ℂ) * hc

lemma casimir3_mulVec_e3L (n d i : ℕ) (hd : d ≤ n) (hi : i ≤ d) :
    casimir3 n *ᵥ e3L n d i =
      (((3 * (n : ℝ) / 2 - (d : ℝ)) * (3 * (n : ℝ) / 2 - (d : ℝ) + 1) : ℝ) : ℂ) • e3L n d i := by
  rw [casimir3_eq_pm]
  simp only [add_mulVec, ← mulVec_mulVec, S3p_mulVec_e3L n d i hd hi, mulVec_zero, zero_add,
    pow_two, S3z_mulVec_e3L n d i hd hi, mulVec_smul, smul_smul, ← add_smul]
  congr 1; push_cast; ring

/-- Key dot-product decomposition: `C_{12} + C_{23} + C_{13} = C_{123} + 3 S(S+1) I` where
`C_{13} = swap12 * C_{23} * swap12`. -/
lemma C12_add_C23_add_C13 (n : ℕ) :
    embed12 n (casimir2 n) + embed23 n (casimir2 n) +
      embed12 n (swapOp n) * embed23 n (casimir2 n) * embed12 n (swapOp n) =
    casimir3 n + ((3 * (((n : ℝ) / 2) * ((n : ℝ) / 2 + 1)) : ℝ) : ℂ) •
      (1 : Matrix (Site3 n) (Site3 n) ℂ) := by
  set c : ℂ := ((((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) : ℝ) : ℂ)
  have h1sq : op1 n (SxMat n) ^ 2 + op1 n (SyMat n) ^ 2 + op1 n (SzMat n) ^ 2 = c • 1 := by
    simp only [pow_two]; exact op1_casimir n
  have h2sq : op2 n (SxMat n) ^ 2 + op2 n (SyMat n) ^ 2 + op2 n (SzMat n) ^ 2 = c • 1 := by
    simp only [pow_two]; exact op2_casimir n
  have h3sq : op3 n (SxMat n) ^ 2 + op3 n (SyMat n) ^ 2 + op3 n (SzMat n) ^ 2 = c • 1 := by
    simp only [pow_two]; exact op3_casimir n
  have hC12 : embed12 n (casimir2 n) =
      (op1 n (SxMat n) + op2 n (SxMat n)) ^ 2 +
      (op1 n (SyMat n) + op2 n (SyMat n)) ^ 2 +
      (op1 n (SzMat n) + op2 n (SzMat n)) ^ 2 := by
    simp only [casimir2, S2x, S2y, S2z, pow_two, op1_add_op2_eq_embed12, ← embed12_mul,
      ← embed12_add]
  have hC23 : embed23 n (casimir2 n) =
      (op2 n (SxMat n) + op3 n (SxMat n)) ^ 2 +
      (op2 n (SyMat n) + op3 n (SyMat n)) ^ 2 +
      (op2 n (SzMat n) + op3 n (SzMat n)) ^ 2 := by
    have hop23 : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        op2 n A + op3 n A = embed23 n (kron A 1 + kron 1 A) := by
      intro A; ext ⟨a, b, c'⟩ ⟨a', b', c''⟩
      simp only [op2, op3, embed12, embed23, kron, Matrix.add_apply, Matrix.of_apply, one_apply]
      by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c' = c'' <;>
        simp [ha, hb, hc]
    simp only [casimir2, S2x, S2y, S2z, pow_two, hop23, ← embed23_mul, ← embed23_add]
  have hswap_op2 : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      embed12 n (swapOp n) * op2 n A * embed12 n (swapOp n) = op1 n A := by
    intro A
    rw [op2, ← embed12_mul, ← embed12_mul, op1]
    congr 1
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [mul_apply, swapOp, kron, Matrix.of_apply, one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b']
    · rw [Finset.sum_eq_single a']
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro k _ hk; simp [hk, Ne.symm hk]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro k _ hk; simp [hk, Ne.symm hk]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro k _ hk; simp [hk, Ne.symm hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro k _ hk; simp [hk, Ne.symm hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hswap_op3 : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      embed12 n (swapOp n) * op3 n A * embed12 n (swapOp n) = op3 n A := by
    intro A
    rw [embed12_comm_op3, Matrix.mul_assoc, ← embed12_mul, swapOp_sq]
    have h1 : embed12 n 1 = 1 := by
      ext ⟨a, b, c'⟩ ⟨a', b', c''⟩
      simp only [embed12, Matrix.of_apply, one_apply, Prod.mk.injEq]
      by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : c' = c'' <;> simp [h1, h2, h3]
    rw [h1, Matrix.mul_one]
  have hC13 : embed12 n (swapOp n) * embed23 n (casimir2 n) * embed12 n (swapOp n) =
      (op1 n (SxMat n) + op3 n (SxMat n)) ^ 2 +
      (op1 n (SyMat n) + op3 n (SyMat n)) ^ 2 +
      (op1 n (SzMat n) + op3 n (SzMat n)) ^ 2 := by
    have hsq : embed12 n (swapOp n) * embed12 n (swapOp n) = 1 := by
      rw [← embed12_mul, swapOp_sq]
      ext ⟨a, b, c'⟩ ⟨a', b', c''⟩
      simp only [embed12, Matrix.of_apply, one_apply, Prod.mk.injEq]
      by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : c' = c'' <;> simp [h1, h2, h3]
    have hconj_sq : ∀ M : Matrix (Site3 n) (Site3 n) ℂ,
        embed12 n (swapOp n) * (M ^ 2) * embed12 n (swapOp n) =
        (embed12 n (swapOp n) * M * embed12 n (swapOp n)) ^ 2 := by
      intro M
      simp only [pow_two]
      calc embed12 n (swapOp n) * (M * M) * embed12 n (swapOp n)
          = (embed12 n (swapOp n) * M) * (embed12 n (swapOp n) * embed12 n (swapOp n)) * (M * embed12 n (swapOp n)) := by
            rw [hsq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (embed12 n (swapOp n) * M * embed12 n (swapOp n)) *
            (embed12 n (swapOp n) * M * embed12 n (swapOp n)) := by simp only [Matrix.mul_assoc]
    have hconj_add : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        embed12 n (swapOp n) * (op2 n A + op3 n A) * embed12 n (swapOp n) = op1 n A + op3 n A := by
      intro A; simp only [Matrix.mul_add, Matrix.add_mul, hswap_op2, hswap_op3]
    rw [hC23]
    simp only [Matrix.mul_add, Matrix.add_mul]
    rw [hconj_sq, hconj_sq, hconj_sq, hconj_add, hconj_add, hconj_add]
  -- Now expand `hC12 + hC23 + hC13 = casimir3 + (h1sq + h2sq + h3sq)` using pairwise commutativity!
  rw [hC13, hC12, hC23]
  unfold casimir3
  have h12x := op1_comm_op2 n (SxMat n) (SxMat n)
  have h12y := op1_comm_op2 n (SyMat n) (SyMat n)
  have h12z := op1_comm_op2 n (SzMat n) (SzMat n)
  have h13x : op1 n (SxMat n) * op3 n (SxMat n) = op3 n (SxMat n) * op1 n (SxMat n) := embed12_comm_op3 _ _ _
  have h13y : op1 n (SyMat n) * op3 n (SyMat n) = op3 n (SyMat n) * op1 n (SyMat n) := embed12_comm_op3 _ _ _
  have h13z : op1 n (SzMat n) * op3 n (SzMat n) = op3 n (SzMat n) * op1 n (SzMat n) := embed12_comm_op3 _ _ _
  have h23x : op2 n (SxMat n) * op3 n (SxMat n) = op3 n (SxMat n) * op2 n (SxMat n) := embed12_comm_op3 _ _ _
  have h23y : op2 n (SyMat n) * op3 n (SyMat n) = op3 n (SyMat n) * op2 n (SyMat n) := embed12_comm_op3 _ _ _
  have h23z : op2 n (SzMat n) * op3 n (SzMat n) = op3 n (SzMat n) * op2 n (SzMat n) := embed12_comm_op3 _ _ _
  have h3c : ((3 * (((n : ℝ) / 2) * ((n : ℝ) / 2 + 1)) : ℝ) : ℂ) • (1 : Matrix (Site3 n) (Site3 n) ℂ) =
      (op1 n (SxMat n) ^ 2 + op1 n (SyMat n) ^ 2 + op1 n (SzMat n) ^ 2) +
      (op2 n (SxMat n) ^ 2 + op2 n (SyMat n) ^ 2 + op2 n (SzMat n) ^ 2) +
      (op3 n (SxMat n) ^ 2 + op3 n (SyMat n) ^ 2 + op3 n (SzMat n) ^ 2) := by
    rw [h1sq, h2sq, h3sq, ← add_smul, ← add_smul]; congr 1; dsimp [c]; push_cast; ring
  rw [h3c]
  simp only [pow_two, add_mul, mul_add]
  rw [h12x, h12y, h12z, h13x, h13y, h13z, h23x, h23y, h23z]
  abel

/-- Exact diagonal entry `⟨e3L i, C23 *ᵥ e3L i⟩ = T_diag n d i`. -/
lemma C23_diag (n d i : ℕ) (hd : d ≤ n) (hi : i ≤ d) :
    star (e3L n d i) ⬝ᵥ (embed23 n (casimir2 n) *ᵥ e3L n d i) = (T_diag n d i : ℂ) := by
  have h := congrArg (fun M => star (e3L n d i) ⬝ᵥ (M *ᵥ e3L n d i)) (C12_add_C23_add_C13 n)
  simp only [add_mulVec, dotProduct_add, Matrix.smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    embed12_casimir2_mulVec_e3L n d i hd hi, casimir3_mulVec_e3L n d i hd hi,
    e3L_dot_self n d i hd hi, mul_one] at h
  -- Evaluate the `C_{13}` term: `⟨e3L i, swap12 * C23 * swap12 *ᵥ e3L i⟩ = ⟨e3L i, C23 *ᵥ e3L i⟩`!
  have hswap_herm : (embed12 n (swapOp n))ᴴ = embed12 n (swapOp n) := by
    rw [embed12_conjTranspose]; congr 1
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [conjTranspose_apply, swapOp, Matrix.of_apply]
    by_cases h1 : a = b' <;> by_cases h2 : b = a' <;> simp [h1, h2, Ne.symm]
  have hC13_eq :
      star (e3L n d i) ⬝ᵥ ((embed12 n (swapOp n) * embed23 n (casimir2 n) * embed12 n (swapOp n)) *ᵥ e3L n d i) =
      star (e3L n d i) ⬝ᵥ (embed23 n (casimir2 n) *ᵥ e3L n d i) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        embed12_swapOp_mulVec_e3L n d i hd hi, mulVec_smul, mulVec_smul, dotProduct_smul,
        smul_eq_mul, ← dotProduct_mulVec_hermitian (embed12 n (swapOp n)) hswap_herm,
        embed12_swapOp_mulVec_e3L n d i hd hi]
    have hst : star (((-1 : ℂ) ^ i) • e3L n d i) = ((-1 : ℂ) ^ i) • star (e3L n d i) := by
      ext p; simp [star_mul']
    rw [hst, smul_dotProduct, smul_eq_mul]
    have hsgn : ((-1 : ℂ) ^ i) * ((-1 : ℂ) ^ i) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (star (e3L n d i) ⬝ᵥ (embed23 n (casimir2 n) *ᵥ e3L n d i)) * hsgn
  rw [hC13_eq] at h
  unfold T_diag
  have hni : ((n - i : ℕ) : ℂ) = (n : ℂ) - (i : ℂ) := Nat.cast_sub (by omega)
  have hcast : (((n - i) * (n - i + 1) : ℕ) : ℂ) = ((n : ℂ) - (i : ℂ)) * (((n : ℂ) - (i : ℂ)) + 1) := by
    push_cast; rw [hni]
  rw [hcast] at h
  dsimp only
  push_cast at h ⊢
  linear_combination (1 / 2 : ℂ) * h

/-- Tridiagonality of `embed23 (casimir2 n)` on `H_{n, d}`:
if `|i - j| ≥ 2` (i.e. `i ≠ j`, `i + 1 ≠ j`, `j + 1 ≠ i`), then `⟨e3L i, C23 *ᵥ e3L j⟩ = 0`! -/
lemma C23_tridiag_zero (n d i j : ℕ) (hd : d ≤ n) (hi : i ≤ d) (hj : j ≤ d)
    (hne0 : i ≠ j) (hne1 : i + 1 ≠ j) (hne2 : j + 1 ≠ i) :
    star (e3L n d i) ⬝ᵥ (embed23 n (casimir2 n) *ᵥ e3L n d j) = 0 := by
  set c : ℂ := ((((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) : ℝ) : ℂ)
  set C12 := embed12 n (casimir2 n)
  -- Helper: apply `su2_pair_double_comm` to each component `α ∈ {x, y, z}`!
  have hop1_comm : ∀ A B, op1 n A * op1 n B - op1 n B * op1 n A = op1 n (comm A B) := by
    intro A B; rw [op1_mul, op1_mul]; ext ⟨a, b, c'⟩ ⟨a', b', c''⟩
    by_cases h1 : b = b' <;> by_cases h2 : c' = c'' <;> simp [op1, embed12, kron, comm, h1, h2]
  have hop2_comm : ∀ A B, op2 n A * op2 n B - op2 n B * op2 n A = op2 n (comm A B) := by
    intro A B; rw [op2_mul, op2_mul]; ext ⟨a, b, c'⟩ ⟨a', b', c''⟩
    by_cases h1 : a = a' <;> by_cases h2 : c' = c'' <;> simp [op2, embed12, kron, comm, h1, h2]
  have hop1_smul : ∀ (z : ℂ) A, op1 n (z • A) = z • op1 n A := by
    intro z A; ext ⟨a, b, c'⟩ ⟨a', b', c''⟩; simp [op1, embed12, kron]; ring
  have hop2_smul : ∀ (z : ℂ) A, op2 n (z • A) = z • op2 n A := by
    intro z A; ext ⟨a, b, c'⟩ ⟨a', b', c''⟩; simp [op2, embed12, kron]; ring
  have h1xy : op1 n (SxMat n) * op1 n (SyMat n) - op1 n (SyMat n) * op1 n (SxMat n) = Complex.I • op1 n (SzMat n) := by
    rw [hop1_comm, comm_Sx_Sy, hop1_smul]
  have h1yz : op1 n (SyMat n) * op1 n (SzMat n) - op1 n (SzMat n) * op1 n (SyMat n) = Complex.I • op1 n (SxMat n) := by
    rw [hop1_comm, comm_Sy_Sz, hop1_smul]
  have h1zx : op1 n (SzMat n) * op1 n (SxMat n) - op1 n (SxMat n) * op1 n (SzMat n) = Complex.I • op1 n (SyMat n) := by
    rw [hop1_comm, comm_Sz_Sx, hop1_smul]
  have h2xy : op2 n (SxMat n) * op2 n (SyMat n) - op2 n (SyMat n) * op2 n (SxMat n) = Complex.I • op2 n (SzMat n) := by
    rw [hop2_comm, comm_Sx_Sy, hop2_smul]
  have h2yz : op2 n (SyMat n) * op2 n (SzMat n) - op2 n (SzMat n) * op2 n (SyMat n) = Complex.I • op2 n (SxMat n) := by
    rw [hop2_comm, comm_Sy_Sz, hop2_smul]
  have h2zx : op2 n (SzMat n) * op2 n (SxMat n) - op2 n (SxMat n) * op2 n (SzMat n) = Complex.I • op2 n (SyMat n) := by
    rw [hop2_comm, comm_Sz_Sx, hop2_smul]
  have h1sq : op1 n (SxMat n) * op1 n (SxMat n) + op1 n (SyMat n) * op1 n (SyMat n) +
      op1 n (SzMat n) * op1 n (SzMat n) = c • 1 := op1_casimir n
  have h2sq : op2 n (SxMat n) * op2 n (SxMat n) + op2 n (SyMat n) * op2 n (SyMat n) +
      op2 n (SzMat n) * op2 n (SzMat n) = c • 1 := op2_casimir n
  have hC12_def : C12 =
      (op1 n (SxMat n) + op2 n (SxMat n)) * (op1 n (SxMat n) + op2 n (SxMat n)) +
      (op1 n (SyMat n) + op2 n (SyMat n)) * (op1 n (SyMat n) + op2 n (SyMat n)) +
      (op1 n (SzMat n) + op2 n (SzMat n)) * (op1 n (SzMat n) + op2 n (SzMat n)) := by
    simp only [C12, casimir2, S2x, S2y, S2z, pow_two, op1_add_op2_eq_embed12, ← embed12_mul, ← embed12_add]
  have hdz := su2_pair_double_comm (op1 n (SxMat n)) (op1 n (SyMat n)) (op1 n (SzMat n))
    (op2 n (SxMat n)) (op2 n (SyMat n)) (op2 n (SzMat n)) c
    h1xy h1yz h1zx h2xy h2yz h2zx
    (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _)
    (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _)
    (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _) h1sq h2sq
  have hdx := su2_pair_double_comm (op1 n (SyMat n)) (op1 n (SzMat n)) (op1 n (SxMat n))
    (op2 n (SyMat n)) (op2 n (SzMat n)) (op2 n (SxMat n)) c
    h1yz h1zx h1xy h2yz h2zx h2xy
    (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _)
    (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _)
    (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _)
    (by rw [← h1sq]; abel) (by rw [← h2sq]; abel)
  have hdy := su2_pair_double_comm (op1 n (SzMat n)) (op1 n (SxMat n)) (op1 n (SyMat n))
    (op2 n (SzMat n)) (op2 n (SxMat n)) (op2 n (SyMat n)) c
    h1zx h1xy h1yz h2zx h2xy h2yz
    (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _)
    (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _)
    (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _) (op1_comm_op2 _ _ _)
    (by rw [← h1sq]; abel) (by rw [← h2sq]; abel)
  -- Rewrite the `let C` in `hdx, hdy, hdz` as `C12`
  have hC12_x : (op1 n (SyMat n) + op2 n (SyMat n)) * (op1 n (SyMat n) + op2 n (SyMat n)) +
      (op1 n (SzMat n) + op2 n (SzMat n)) * (op1 n (SzMat n) + op2 n (SzMat n)) +
      (op1 n (SxMat n) + op2 n (SxMat n)) * (op1 n (SxMat n) + op2 n (SxMat n)) = C12 := by
    rw [hC12_def]; abel
  have hC12_y : (op1 n (SzMat n) + op2 n (SzMat n)) * (op1 n (SzMat n) + op2 n (SzMat n)) +
      (op1 n (SxMat n) + op2 n (SxMat n)) * (op1 n (SxMat n) + op2 n (SxMat n)) +
      (op1 n (SyMat n) + op2 n (SyMat n)) * (op1 n (SyMat n) + op2 n (SyMat n)) = C12 := by
    rw [hC12_def]; abel
  dsimp only at hdx hdy hdz
  rw [← hC12_def] at hdz
  rw [hC12_x] at hdx
  rw [hC12_y] at hdy
  -- Multiply each by `2 • op3 Sα` (which commutes with `C12`!) and sum to get `2 S_2 · S_3`!
  set D23 := (2 : ℂ) • (op2 n (SxMat n) * op3 n (SxMat n) + op2 n (SyMat n) * op3 n (SyMat n) +
                        op2 n (SzMat n) * op3 n (SzMat n))
  set D123 := (2 : ℂ) • ((op1 n (SxMat n) + op2 n (SxMat n)) * op3 n (SxMat n) +
                         (op1 n (SyMat n) + op2 n (SyMat n)) * op3 n (SyMat n) +
                         (op1 n (SzMat n) + op2 n (SzMat n)) * op3 n (SzMat n))
  have hcomm_C12_op3 : ∀ A, C12 * op3 n A = op3 n A * C12 := fun A => embed12_comm_op3 _ _ _
  have hD23_id :
      C12 * (C12 * D23 - D23 * C12) - (C12 * D23 - D23 * C12) * C12 =
      (2 : ℂ) • (C12 * D23 + D23 * C12) - (2 : ℂ) • (C12 * D123) := by
    have hstep : ∀ (B S : Matrix (Site3 n) (Site3 n) ℂ),
        C12 * (C12 * B - B * C12) - (C12 * B - B * C12) * C12 =
          (2 : ℂ) • (C12 * B + B * C12) - (2 : ℂ) • (C12 * S) →
        ∀ A, C12 * (C12 * (B * op3 n A) - (B * op3 n A) * C12) -
             (C12 * (B * op3 n A) - (B * op3 n A) * C12) * C12 =
             (2 : ℂ) • (C12 * (B * op3 n A) + (B * op3 n A) * C12) -
             (2 : ℂ) • (C12 * (S * op3 n A)) := by
      intro B S hBS A
      have hc := hcomm_C12_op3 A
      have hL : C12 * (C12 * (B * op3 n A) - (B * op3 n A) * C12) -
                (C12 * (B * op3 n A) - (B * op3 n A) * C12) * C12 =
                (C12 * (C12 * B - B * C12) - (C12 * B - B * C12) * C12) * op3 n A := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, ← hc]
      have hR : (2 : ℂ) • (C12 * (B * op3 n A) + (B * op3 n A) * C12) -
                (2 : ℂ) • (C12 * (S * op3 n A)) =
                ((2 : ℂ) • (C12 * B + B * C12) - (2 : ℂ) • (C12 * S)) * op3 n A := by
        simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, ← hc]
      rw [hL, hR, hBS]
    have hx3 := hstep _ _ hdx (SxMat n)
    have hy3 := hstep _ _ hdy (SyMat n)
    have hz3 := hstep _ _ hdz (SzMat n)
    have hsum := congrArg ((2 : ℂ) • ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) hx3 hy3) hz3)
    dsimp only [D23, D123]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, smul_add, smul_sub] at hsum ⊢
    ext p q
    have hpq := congrFun (congrFun hsum p) q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hpq ⊢
    linear_combination hpq
  -- Note `embed23 (casimir2 n) = D23 + (2 * c) • 1` and `D123 = casimir3 n - C12 - c • 1`!
  have hC23_D23 : embed23 n (casimir2 n) = D23 + (2 * c) • 1 := by
    have h3sq : op3 n (SxMat n) * op3 n (SxMat n) + op3 n (SyMat n) * op3 n (SyMat n) +
        op3 n (SzMat n) * op3 n (SzMat n) = c • 1 := op3_casimir n
    have hC23 : embed23 n (casimir2 n) =
        (op2 n (SxMat n) + op3 n (SxMat n)) * (op2 n (SxMat n) + op3 n (SxMat n)) +
        (op2 n (SyMat n) + op3 n (SyMat n)) * (op2 n (SyMat n) + op3 n (SyMat n)) +
        (op2 n (SzMat n) + op3 n (SzMat n)) * (op2 n (SzMat n) + op3 n (SzMat n)) := by
      have hop23 : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
          op2 n A + op3 n A = embed23 n (kron A 1 + kron 1 A) := by
        intro A; ext ⟨a, b, c'⟩ ⟨a', b', c''⟩
        simp only [op2, op3, embed12, embed23, kron, Matrix.add_apply, Matrix.of_apply, one_apply]
        by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c' = c'' <;>
          simp [ha, hb, hc]
      simp only [casimir2, S2x, S2y, S2z, pow_two, hop23, ← embed23_mul, ← embed23_add]
    have h23x : op2 n (SxMat n) * op3 n (SxMat n) = op3 n (SxMat n) * op2 n (SxMat n) := embed12_comm_op3 _ _ _
    have h23y : op2 n (SyMat n) * op3 n (SyMat n) = op3 n (SyMat n) * op2 n (SyMat n) := embed12_comm_op3 _ _ _
    have h23z : op2 n (SzMat n) * op3 n (SzMat n) = op3 n (SzMat n) * op2 n (SzMat n) := embed12_comm_op3 _ _ _
    have h2c : (2 * c) • (1 : Matrix (Site3 n) (Site3 n) ℂ) = c • (1 : Matrix (Site3 n) (Site3 n) ℂ) + c • 1 := by
      rw [← add_smul]; congr 1; ring
    rw [hC23, h2c]
    nth_rw 1 [← h2sq]
    rw [← h3sq]
    dsimp only [D23]
    simp only [add_mul, mul_add, two_smul, h23x, h23y, h23z]
    abel
  have hD123_diag : star (e3L n d i) ⬝ᵥ ((C12 * D123) *ᵥ e3L n d j) = 0 := by
    have hD123_eq : D123 = casimir3 n - C12 - c • 1 := by
      have h3sq : op3 n (SxMat n) * op3 n (SxMat n) + op3 n (SyMat n) * op3 n (SyMat n) +
          op3 n (SzMat n) * op3 n (SzMat n) = c • 1 := op3_casimir n
      have h13x : (op1 n (SxMat n) + op2 n (SxMat n)) * op3 n (SxMat n) =
          op3 n (SxMat n) * (op1 n (SxMat n) + op2 n (SxMat n)) := by
        rw [op1_add_op2_eq_embed12]; exact embed12_comm_op3 _ _ _
      have h13y : (op1 n (SyMat n) + op2 n (SyMat n)) * op3 n (SyMat n) =
          op3 n (SyMat n) * (op1 n (SyMat n) + op2 n (SyMat n)) := by
        rw [op1_add_op2_eq_embed12]; exact embed12_comm_op3 _ _ _
      have h13z : (op1 n (SzMat n) + op2 n (SzMat n)) * op3 n (SzMat n) =
          op3 n (SzMat n) * (op1 n (SzMat n) + op2 n (SzMat n)) := by
        rw [op1_add_op2_eq_embed12]; exact embed12_comm_op3 _ _ _
      unfold casimir3
      rw [hC12_def, ← h3sq]
      dsimp only [D123]
      simp only [pow_two, add_mul, mul_add, two_smul, h13x, h13y, h13z]
      abel
    rw [hD123_eq, ← mulVec_mulVec]
    have hDvec : (casimir3 n - C12 - c • 1) *ᵥ e3L n d j =
        ((((3 * (n : ℝ) / 2 - (d : ℝ)) * (3 * (n : ℝ) / 2 - (d : ℝ) + 1) : ℝ) : ℂ) -
         (((n - j) * (n - j + 1) : ℕ) : ℂ) - c) • e3L n d j := by
      simp only [sub_mulVec, Matrix.smul_mulVec, one_mulVec, casimir3_mulVec_e3L n d j hd hj,
        embed12_casimir2_mulVec_e3L n d j hd hj, C12, ← sub_smul]
    rw [hDvec, mulVec_smul, embed12_casimir2_mulVec_e3L n d j hd hj, smul_smul, dotProduct_smul, smul_eq_mul]
    have horth := e3L_orthonormal n d hd ⟨i, by omega⟩ ⟨j, by omega⟩
    have hne : (⟨i, by omega⟩ : Fin (d + 1)) ≠ ⟨j, by omega⟩ := fun h => hne0 (congrArg Fin.val h)
    simp only [hne, ↓reduceIte] at horth
    rw [horth, mul_zero]
  -- Take `⟨e3L i, · *ᵥ e3L j⟩` of `hD23_id`!
  have hC12_herm : C12ᴴ = C12 := by rw [embed12_conjTranspose, casimir2_conjTranspose]
  set li : ℂ := (((n - i) * (n - i + 1) : ℕ) : ℂ)
  set lj : ℂ := (((n - j) * (n - j + 1) : ℕ) : ℂ)
  have hCi : ∀ v, star (e3L n d i) ⬝ᵥ (C12 *ᵥ v) = li * (star (e3L n d i) ⬝ᵥ v) := by
    intro v
    rw [← dotProduct_mulVec_hermitian C12 hC12_herm, embed12_casimir2_mulVec_e3L n d i hd hi]
    have hst : star (li • e3L n d i) = li • star (e3L n d i) := by
      ext p; simp [li, star_mul']
    rw [hst, smul_dotProduct, smul_eq_mul]
  have hCj : C12 *ᵥ e3L n d j = lj • e3L n d j := embed12_casimir2_mulVec_e3L n d j hd hj
  have hev := congrArg (fun M => star (e3L n d i) ⬝ᵥ (M *ᵥ e3L n d j)) hD23_id
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    sub_mulVec, add_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hD123_diag, mul_zero, sub_zero] at hev
  simp only [Matrix.mul_assoc, ← mulVec_mulVec, hCi, hCj, mulVec_smul, dotProduct_smul,
    smul_eq_mul] at hev
  have hfac : ((li - lj) ^ 2 - 2 * (li + lj)) * (star (e3L n d i) ⬝ᵥ (D23 *ᵥ e3L n d j)) = 0 := by
    linear_combination hev
  have hfac_ne : (li - lj) ^ 2 - 2 * (li + lj) ≠ 0 := by
    intro hz
    dsimp only [li, lj] at hz
    have hreal :
        ((((n - i : ℕ) : ℝ) * (((n - i : ℕ) : ℝ) + 1) - ((n - j : ℕ) : ℝ) * (((n - j : ℕ) : ℝ) + 1)) ^ 2 -
          2 * (((n - i : ℕ) : ℝ) * (((n - i : ℕ) : ℝ) + 1) + ((n - j : ℕ) : ℝ) * (((n - j : ℕ) : ℝ) + 1))) = 0 := by
      have : ((((n - i) * (n - i + 1) : ℕ) : ℝ) - (((n - j) * (n - j + 1) : ℕ) : ℝ)) ^ 2 -
          2 * ((((n - i) * (n - i + 1) : ℕ) : ℝ) + (((n - j) * (n - j + 1) : ℕ) : ℝ)) = 0 := by
        exact_mod_cast hz
      push_cast at this; exact this
    set a : ℝ := ((n - i : ℕ) : ℝ)
    set b : ℝ := ((n - j : ℕ) : ℝ)
    have hfact : (a * (a + 1) - b * (b + 1)) ^ 2 - 2 * (a * (a + 1) + b * (b + 1)) =
        ((a - b) ^ 2 - 1) * ((a + b + 1) ^ 2 - 1) := by ring
    rw [hfact] at hreal
    rcases mul_eq_zero.mp hreal with h1 | h2
    · have hab : a - b = 1 ∨ a - b = -1 := by
        have : (a - b - 1) * (a - b + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      rcases hab with h | h
      · have : (((n - i : ℕ) : ℤ) : ℝ) - (((n - j : ℕ) : ℤ) : ℝ) = (1 : ℤ) := by simpa [a, b] using h
        have : ((n - i : ℕ) : ℤ) - ((n - j : ℕ) : ℤ) = 1 := by exact_mod_cast this
        omega
      · have : (((n - i : ℕ) : ℤ) : ℝ) - (((n - j : ℕ) : ℤ) : ℝ) = (-1 : ℤ) := by simpa [a, b] using h
        have : ((n - i : ℕ) : ℤ) - ((n - j : ℕ) : ℤ) = -1 := by exact_mod_cast this
        omega
    · have ha0 : 0 ≤ a := Nat.cast_nonneg _
      have hb0 : 0 ≤ b := Nat.cast_nonneg _
      have hab_pos : 0 < a + b := by
        by_contra hle
        have ha_z : n - i = 0 := by
          have : ((n - i : ℕ) : ℝ) = 0 := by dsimp [a] at *; linarith
          exact Nat.cast_eq_zero.mp this
        have hb_z : n - j = 0 := by
          have : ((n - j : ℕ) : ℝ) = 0 := by dsimp [b] at *; linarith
          exact Nat.cast_eq_zero.mp this
        omega
      nlinarith
  have hD23_zero : star (e3L n d i) ⬝ᵥ (D23 *ᵥ e3L n d j) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hfac_ne
  simp only [hC23_D23, add_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hD23_zero, zero_add]
  have horth := e3L_orthonormal n d hd ⟨i, by omega⟩ ⟨j, by omega⟩
  have hne : (⟨i, by omega⟩ : Fin (d + 1)) ≠ ⟨j, by omega⟩ := fun h => hne0 (congrArg Fin.val h)
  simp only [hne, ↓reduceIte] at horth
  rw [horth, mul_zero]

/-- Exact off-diagonal entry `⟨e3L i, C23 *ᵥ e3L (i+1)⟩ = T_off n d i` from the single-point
evaluation at `(0, i, d - i)`! -/
lemma C23_off_diag (n d i : ℕ) (hd : d ≤ n) (hi : i < d) :
    star (e3L n d i) ⬝ᵥ (embed23 n (casimir2 n) *ᵥ e3L n d (i + 1)) = (T_off n d i : ℂ) := by
  -- Step 1: `embed23 (casimir2 n) *ᵥ e3L (i+1)` lies in `H_{n, d}` (since `C23 = reverse3 * C12 * reverse3`
  -- commutes with `S3p` and `S3z`!).
  have hC23_S3p : embed23 n (casimir2 n) * S3p n = S3p n * embed23 n (casimir2 n) := by
    have hC12_S3p : embed12 n (casimir2 n) * S3p n = S3p n * embed12 n (casimir2 n) := by
      simp only [S3p, Matrix.mul_add, Matrix.add_mul, ← embed12_mul, embed12_comm_op3]
      congr 1
      rw [sub_eq_zero.mp (comm_casimir2_S2p n)]
    rw [← reverse3_mul_embed12_mul_reverse3 n (casimir2 n) (comm_swapOp_casimir2 n)]
    calc reverse3 n * embed12 n (casimir2 n) * reverse3 n * S3p n
        = reverse3 n * embed12 n (casimir2 n) * (reverse3 n * S3p n) := by simp only [Matrix.mul_assoc]
      _ = reverse3 n * embed12 n (casimir2 n) * (S3p n * reverse3 n) := by rw [reverse3_mul_S3p]
      _ = reverse3 n * (embed12 n (casimir2 n) * S3p n) * reverse3 n := by simp only [Matrix.mul_assoc]
      _ = reverse3 n * (S3p n * embed12 n (casimir2 n)) * reverse3 n := by rw [hC12_S3p]
      _ = (reverse3 n * S3p n) * embed12 n (casimir2 n) * reverse3 n := by simp only [Matrix.mul_assoc]
      _ = (S3p n * reverse3 n) * embed12 n (casimir2 n) * reverse3 n := by rw [reverse3_mul_S3p]
      _ = S3p n * (reverse3 n * embed12 n (casimir2 n) * reverse3 n) := by simp only [Matrix.mul_assoc]
  have hC23_S3z : embed23 n (casimir2 n) * S3z n = S3z n * embed23 n (casimir2 n) := by
    have hC12_S3z : embed12 n (casimir2 n) * S3z n = S3z n * embed12 n (casimir2 n) := by
      simp only [S3z, Matrix.mul_add, Matrix.add_mul, ← embed12_mul, embed12_comm_op3]
      congr 1
      rw [sub_eq_zero.mp (comm_casimir2_S2z n)]
    rw [← reverse3_mul_embed12_mul_reverse3 n (casimir2 n) (comm_swapOp_casimir2 n)]
    calc reverse3 n * embed12 n (casimir2 n) * reverse3 n * S3z n
        = reverse3 n * embed12 n (casimir2 n) * (reverse3 n * S3z n) := by simp only [Matrix.mul_assoc]
      _ = reverse3 n * embed12 n (casimir2 n) * (S3z n * reverse3 n) := by rw [reverse3_mul_S3z]
      _ = reverse3 n * (embed12 n (casimir2 n) * S3z n) * reverse3 n := by simp only [Matrix.mul_assoc]
      _ = reverse3 n * (S3z n * embed12 n (casimir2 n)) * reverse3 n := by rw [hC12_S3z]
      _ = (reverse3 n * S3z n) * embed12 n (casimir2 n) * reverse3 n := by simp only [Matrix.mul_assoc]
      _ = (S3z n * reverse3 n) * embed12 n (casimir2 n) * reverse3 n := by rw [reverse3_mul_S3z]
      _ = S3z n * (reverse3 n * embed12 n (casimir2 n) * reverse3 n) := by simp only [Matrix.mul_assoc]
  have hSp : S3p n *ᵥ (embed23 n (casimir2 n) *ᵥ e3L n d (i + 1)) = 0 := by
    rw [mulVec_mulVec, ← hC23_S3p, ← mulVec_mulVec, S3p_mulVec_e3L n d (i + 1) hd (by omega), mulVec_zero]
  have hSz : S3z n *ᵥ (embed23 n (casimir2 n) *ᵥ e3L n d (i + 1)) =
      (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) • (embed23 n (casimir2 n) *ᵥ e3L n d (i + 1)) := by
    rw [mulVec_mulVec, ← hC23_S3z, ← mulVec_mulVec, S3z_mulVec_e3L n d (i + 1) hd (by omega), mulVec_smul]
  have hexp := e3L_expansion n d hd (embed23 n (casimir2 n) *ᵥ e3L n d (i + 1)) hSp hSz
  -- Step 2: Evaluate `hexp` at the single point `p₀ = (0, i, d - i)`!
  set p₀ : Site3 n := (⟨0, Nat.succ_pos n⟩, ⟨i, by omega⟩, ⟨d - i, by omega⟩)
  have hRHS : (embed23 n (casimir2 n) *ᵥ e3L n d (i + 1)) p₀ =
      (star (e3L n d i) ⬝ᵥ (embed23 n (casimir2 n) *ᵥ e3L n d (i + 1))) * e3L n d i p₀ := by
    conv_lhs => rw [hexp]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨i, by omega⟩]
    · intro k _ hk
      by_cases hki : k.val ≥ i + 1
      · -- For `k ≥ i + 1`, `d - i > d - k`, so `e3L n d k p₀ = 0`!
        have hz : e3L n d k.val p₀ = 0 := by
          simp only [e3L, Pi.smul_apply, Complex.real_smul, v3L, p₀, Fin.val_mk]
          rw [if_neg (by omega), mul_zero]
        rw [hz, mul_zero]
      · -- For `k < i`, `|k - (i+1)| ≥ 2`, so `⟨e3L k, C23 e3L (i+1)⟩ = 0`!
        have hz := C23_tridiag_zero n d k.val (i + 1) hd (by omega) (by omega)
          (by omega) (by have : k.val ≠ i := fun h => hk (Fin.ext h); omega) (by omega)
        rw [hz, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Step 3: Evaluate LHS `(embed23 (casimir2 n) *ᵥ e3L (i+1)) p₀` directly!
  -- `casimir2 n = S2m * S2p + S2z^2 + S2z`: on `p₀ = (0, i, d - i)`, since `e3L (i+1)` vanishes
  -- whenever `c' ≥ d - i`, ONLY the `S2p_site2 * S2m_site3` term contributes (taking `(0, i+1, d-i-1)` to `(0, i, d-i)`)!
  have hLHS : (embed23 n (casimir2 n) *ᵥ e3L n d (i + 1)) p₀ =
      (Real.sqrt (((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ))) : ℂ) *
      (Real.sqrt (((d - i - 1 : ℕ) + 1 : ℝ) * ((n : ℝ) - ((d - i - 1 : ℕ) : ℝ))) : ℂ) *
      e3L n d (i + 1) (⟨0, Nat.succ_pos n⟩, ⟨i + 1, by omega⟩, ⟨d - i - 1, by omega⟩) := by
    -- Compute `embed23 (casimir2 n)` entry `(0, i, d - i) (a', b', c')` for `c' ≤ d - i - 1`!
    -- Since `casimir2 = S2m * S2p + S2z^2 + S2z = (kron Sm 1 + kron 1 Sm) * (kron Sp 1 + kron 1 Sp) + S2z^2 + S2z`,
    -- for `c' < c = d - i`, ONLY `kron 1 Sm * kron Sp 1 = kron Sp Sm` has `(c, c')` nonzero (`c = c' + 1`),
    -- and it has `(b, b')` nonzero only at `b' = b + 1 = i + 1`!
    simp only [mulVec, dotProduct, embed23, Matrix.of_apply, p₀, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ⟨0, Nat.succ_pos n⟩]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single ⟨i + 1, by omega⟩]
      · rw [Finset.sum_eq_single ⟨d - i - 1, by omega⟩]
        · -- Entry `(i, d - i) (i + 1, d - i - 1)` of `casimir2 n`:
          have hentry : casimir2 n (⟨i, by omega⟩, ⟨d - i, by omega⟩)
              (⟨i + 1, by omega⟩, ⟨d - i - 1, by omega⟩) =
              (Real.sqrt (((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ))) : ℂ) *
              (Real.sqrt (((d - i - 1 : ℕ) + 1 : ℝ) * ((n : ℝ) - ((d - i - 1 : ℕ) : ℝ))) : ℂ) := by
            rw [casimir2_eq_pm]
            -- Diagonal terms `S2z^2 + S2z` vanish at distinct `(i, d-i) ≠ (i+1, d-i-1)`!
            have hS2z_diag : ∀ p q : Site2 n, p ≠ q → S2z n p q = 0 := by
              intro ⟨x, y⟩ ⟨x', y'⟩ hpq
              simp only [S2z, kron, SzMat, Matrix.add_apply, Matrix.of_apply, diagonal_apply, one_apply]
              by_cases hx : x = x'
              · subst hx; have hy : y ≠ y' := fun h => hpq (by rw [h]); simp [hy]
              · simp [hx]
            have hSz1 : S2z n (⟨i, by omega⟩, ⟨d - i, by omega⟩) (⟨i + 1, by omega⟩, ⟨d - i - 1, by omega⟩) = 0 :=
              hS2z_diag _ _ (fun h => by have := congrArg (fun x => x.1.val) h; dsimp at this; omega)
            have hSz2 : (S2z n ^ 2) (⟨i, by omega⟩, ⟨d - i, by omega⟩) (⟨i + 1, by omega⟩, ⟨d - i - 1, by omega⟩) = 0 := by
              rw [pow_two, mul_apply]; apply Finset.sum_eq_zero; intro r _
              by_cases hr : (⟨i, by omega⟩, ⟨d - i, by omega⟩) = r
              · rw [← hr, hSz1, mul_zero]
              · rw [hS2z_diag _ _ hr, zero_mul]
            simp only [Matrix.add_apply, hSz1, hSz2, add_zero]
            -- Evaluate `(S2m n * S2p n) (i, d-i) (i+1, d-i-1)`:
            -- `S2m` maps `(x, y)` to `(x, y)` with `(x, y) ∈ {(i-1, d-i), (i, d-i-1)}`,
            -- and `S2p` maps `(i+1, d-i-1)` to `(i, d-i-1)`! Only intermediate `(i, d-i-1)` survives!
            rw [mul_apply, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single ⟨i, by omega⟩]
            · rw [Finset.sum_eq_single ⟨d - i - 1, by omega⟩]
              · simp only [S2m, S2p, kron, SmMat, SpMat, transpose_apply, Matrix.add_apply,
                  Matrix.of_apply, one_apply, Fin.val_mk]
                have e1 : d - i - 1 + 1 = d - i := by omega
                have hne_i : ¬(i + 1 = i) := by omega
                have hne_c : (⟨d - i, by omega⟩ : Fin (n + 1)) ≠ ⟨d - i - 1, by omega⟩ :=
                  fun h => by have := congrArg Fin.val h; dsimp at this; omega
                have hne_i2 : (⟨i, by omega⟩ : Fin (n + 1)) ≠ ⟨i + 1, by omega⟩ :=
                  fun h => by have := congrArg Fin.val h; dsimp at this; omega
                have hne_c2 : ¬(d - i - 1 + 1 = d - i - 1) := by omega
                simp only [e1, hne_i, hne_c, hne_c.symm, hne_i2, hne_i2.symm, hne_c2, ↓reduceIte,
                  mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
                ring
              · intro y _ hy
                simp only [S2m, S2p, kron, SmMat, SpMat, transpose_apply, Matrix.add_apply,
                  Matrix.of_apply, one_apply, Fin.val_mk]
                have hne_i : ¬(i + 1 = i) := by omega
                have hne_y : y.val + 1 ≠ d - i := fun h => hy (Fin.ext (by dsimp; omega))
                have hne_i2 : (⟨i, by omega⟩ : Fin (n + 1)) ≠ ⟨i + 1, by omega⟩ :=
                  fun h => by have := congrArg Fin.val h; dsimp at this; omega
                have hne_y2 : y ≠ ⟨d - i - 1, by omega⟩ := hy
                simp [hne_i, hne_y, hne_i2, hne_i2.symm, hne_y2, hne_y2.symm]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro x _ hx
              apply Finset.sum_eq_zero; intro y _
              simp only [S2m, S2p, kron, SmMat, SpMat, transpose_apply, Matrix.add_apply,
                Matrix.of_apply, one_apply, Fin.val_mk]
              have hne_x : (⟨i, by omega⟩ : Fin (n + 1)) ≠ x := fun h => hx h.symm
              by_cases hx1 : x.val + 1 = i
              · have hne_x2 : x.val + 1 ≠ i + 1 := by omega
                have hne_x3 : x ≠ ⟨i + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                have hne_x4 : ¬(i + 1 = x.val) := fun h => hne_x3 (Fin.ext h.symm)
                simp only [hne_x, hne_x.symm, hne_x2, hne_x3, hne_x3.symm, hne_x4, ↓reduceIte,
                  mul_zero, zero_mul, add_zero, zero_add]
              · simp [hne_x, hne_x.symm, hx1]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hentry, mul_assoc]
        · intro c' _ hc'
          by_cases hcle : c'.val ≤ d - (i + 1)
          · -- `c' < d - i - 1`, so `casimir2 (i, d-i) (i+1, c') = 0` (since `c'` changes by ≥ 2!)
            have hz : casimir2 n (⟨i, by omega⟩, ⟨d - i, by omega⟩) (⟨i + 1, by omega⟩, c') = 0 := by
              have hlt : c'.val + 1 < d - i := by
                have : c'.val ≠ d - i - 1 := fun h => hc' (Fin.ext h)
                omega
              rw [casimir2_eq_pm]
              have hS2z_diag : ∀ p q : Site2 n, p ≠ q → S2z n p q = 0 := by
                intro ⟨x, y⟩ ⟨x', y'⟩ hpq
                simp only [S2z, kron, SzMat, Matrix.add_apply, Matrix.of_apply, diagonal_apply, one_apply]
                by_cases hx : x = x'
                · subst hx; have hy : y ≠ y' := fun h => hpq (by rw [h]); simp [hy]
                · simp [hx]
              have hSz1 : S2z n (⟨i, by omega⟩, ⟨d - i, by omega⟩) (⟨i + 1, by omega⟩, c') = 0 :=
                hS2z_diag _ _ (fun h => by have := congrArg (fun x => x.1.val) h; dsimp at this; omega)
              have hSz2 : (S2z n ^ 2) (⟨i, by omega⟩, ⟨d - i, by omega⟩) (⟨i + 1, by omega⟩, c') = 0 := by
                rw [pow_two, mul_apply]; apply Finset.sum_eq_zero; intro r _
                by_cases hr : (⟨i, by omega⟩, ⟨d - i, by omega⟩) = r
                · rw [← hr, hSz1, mul_zero]
                · rw [hS2z_diag _ _ hr, zero_mul]
              simp only [Matrix.add_apply, hSz1, hSz2, add_zero, mul_apply, Fintype.sum_prod_type]
              apply Finset.sum_eq_zero; intro x _
              apply Finset.sum_eq_zero; intro y _
              simp only [S2m, S2p, kron, SmMat, SpMat, transpose_apply, Matrix.add_apply,
                Matrix.of_apply, one_apply, Fin.val_mk]
              by_cases hy1 : y.val + 1 = d - i
              · have hy2 : y ≠ c' := fun h => by subst h; omega
                have hy3 : y.val + 1 ≠ c'.val := by omega
                simp [hy2, hy3]
              · by_cases hy2 : (⟨d - i, by omega⟩ : Fin (n + 1)) = y
                · have hy3 : y ≠ c' := fun h => by rw [← hy2] at h; have := congrArg Fin.val h; dsimp at this; omega
                  have hy4 : y.val + 1 ≠ c'.val := by rw [← hy2]; dsimp; omega
                  simp [hy3, hy4]
                · simp [hy1, hy2]
            rw [hz, zero_mul]
          · -- `c' > d - (i + 1)`, so `e3L n d (i + 1) (0, i + 1, c') = 0`!
            have hz : e3L n d (i + 1) (⟨0, Nat.succ_pos n⟩, ⟨i + 1, by omega⟩, c') = 0 := by
              simp only [e3L, Pi.smul_apply, Complex.real_smul, v3L]; rw [if_neg hcle, mul_zero]
            rw [hz, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro b' _ hb'
        apply Finset.sum_eq_zero; intro c' _
        by_cases hcle : c'.val ≤ d - (i + 1)
        · -- `e3L n d (i + 1)` is supported on `0 + b' + c' = d`, so if `c' ≤ d - i - 1` and `b' ≠ i + 1`,
          -- either `b' + c' ≠ d` (so `e3L = 0`) OR `b' > i + 1` (so `c' < d - i - 1`, hence `casimir2 = 0`)!
          by_cases hsum : b'.val + c'.val = d
          · have hlt : c'.val + 1 < d - i := by
              have : b'.val ≠ i + 1 := fun h => hb' (Fin.ext h)
              omega
            have hz : casimir2 n (⟨i, by omega⟩, ⟨d - i, by omega⟩) (b', c') = 0 := by
              rw [casimir2_eq_pm]
              have hS2z_diag : ∀ p q : Site2 n, p ≠ q → S2z n p q = 0 := by
                intro ⟨x, y⟩ ⟨x', y'⟩ hpq
                simp only [S2z, kron, SzMat, Matrix.add_apply, Matrix.of_apply, diagonal_apply, one_apply]
                by_cases hx : x = x'
                · subst hx; have hy : y ≠ y' := fun h => hpq (by rw [h]); simp [hy]
                · simp [hx]
              have hne_c : (⟨d - i, by omega⟩ : Fin (n + 1)) ≠ c' :=
                fun h => by have := congrArg Fin.val h; dsimp at this; omega
              have hSz1 : S2z n (⟨i, by omega⟩, ⟨d - i, by omega⟩) (b', c') = 0 :=
                hS2z_diag _ _ (fun h => hne_c (congrArg Prod.snd h))
              have hSz2 : (S2z n ^ 2) (⟨i, by omega⟩, ⟨d - i, by omega⟩) (b', c') = 0 := by
                rw [pow_two, mul_apply]; apply Finset.sum_eq_zero; intro r _
                by_cases hr : (⟨i, by omega⟩, ⟨d - i, by omega⟩) = r
                · rw [← hr, hSz1, mul_zero]
                · rw [hS2z_diag _ _ hr, zero_mul]
              simp only [Matrix.add_apply, hSz1, hSz2, add_zero, mul_apply, Fintype.sum_prod_type]
              apply Finset.sum_eq_zero; intro x _
              apply Finset.sum_eq_zero; intro y _
              simp only [S2m, S2p, kron, SmMat, SpMat, transpose_apply, Matrix.add_apply,
                Matrix.of_apply, one_apply, Fin.val_mk]
              by_cases hy1 : y.val + 1 = d - i
              · have hy2 : y ≠ c' := fun h => by subst h; omega
                have hy3 : y.val + 1 ≠ c'.val := by omega
                simp [hy2, hy3]
              · by_cases hy2 : (⟨d - i, by omega⟩ : Fin (n + 1)) = y
                · have hy3 : y ≠ c' := fun h => by rw [← hy2] at h; exact hne_c h
                  have hy4 : y.val + 1 ≠ c'.val := by rw [← hy2]; dsimp; omega
                  simp [hy3, hy4]
                · simp [hy1, hy2]
            rw [hz, zero_mul]
          · have hz := hwSpace_support n d (e3L n d (i + 1)) (S3z_mulVec_e3L n d (i + 1) hd (by omega))
              ⟨0, Nat.succ_pos n⟩ b' c' (by dsimp; omega)
            rw [hz, mul_zero]
        · have hz : e3L n d (i + 1) (⟨0, Nat.succ_pos n⟩, b', c') = 0 := by
            simp only [e3L, Pi.smul_apply, Complex.real_smul, v3L]; rw [if_neg hcle, mul_zero]
          rw [hz, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a' _ ha'
      apply Finset.sum_eq_zero; intro b' _
      apply Finset.sum_eq_zero; intro c' _
      simp only [ha', Ne.symm ha', ↓reduceIte, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Step 4: Divide `hLHS = hRHS` by `e3L n d i p₀ ≠ 0` and match the exact square root `T_off n d i`!
  have he_i : e3L n d i p₀ =
      ((Real.sqrt (v3LNormSq n d i))⁻¹ * (Real.sqrt (hwVecNormSq n i))⁻¹ *
       Real.sqrt (((Nat.factorial n : ℝ) * (Nat.factorial (n - i) : ℝ)) /
                  ((Nat.factorial 0 : ℝ) * (Nat.factorial i : ℝ))) : ℝ) := by
    simp only [e3L, Pi.smul_apply, Complex.real_smul, v3L, p₀, Fin.val_mk, le_rfl, ↓reduceIte,
      Nat.sub_self, coeff3L_zero, Complex.ofReal_one, one_mul, pow_zero, one_mulVec, e2hw,
      hwVec, zero_add, Nat.sub_zero]
    push_cast; ring
  have he_ip1 : e3L n d (i + 1) (⟨0, Nat.succ_pos n⟩, ⟨i + 1, by omega⟩, ⟨d - i - 1, by omega⟩) =
      ((Real.sqrt (v3LNormSq n d (i + 1)))⁻¹ * (Real.sqrt (hwVecNormSq n (i + 1)))⁻¹ *
       Real.sqrt (((Nat.factorial n : ℝ) * (Nat.factorial (n - (i + 1)) : ℝ)) /
                  ((Nat.factorial 0 : ℝ) * (Nat.factorial (i + 1) : ℝ))) : ℝ) := by
    have hsub : d - (i + 1) = d - i - 1 := by omega
    simp only [e3L, v3L, Fin.val_mk, hsub, le_rfl, ↓reduceIte, Nat.sub_self, coeff3L_zero,
      Complex.ofReal_one, one_mul, pow_zero, one_mulVec, e2hw, Pi.smul_apply, Complex.real_smul,
      hwVec, zero_add, pow_zero, Nat.sub_zero]
    push_cast; ring
  have hratio_real :
      Real.sqrt (((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ))) *
      Real.sqrt (((d - i - 1 : ℕ) + 1 : ℝ) * ((n : ℝ) - ((d - i - 1 : ℕ) : ℝ))) *
      ((Real.sqrt (v3LNormSq n d (i + 1)))⁻¹ * (Real.sqrt (hwVecNormSq n (i + 1)))⁻¹ *
       Real.sqrt (((Nat.factorial n : ℝ) * (Nat.factorial (n - (i + 1)) : ℝ)) /
                  ((Nat.factorial 0 : ℝ) * (Nat.factorial (i + 1) : ℝ)))) =
      T_off n d i *
      ((Real.sqrt (v3LNormSq n d i))⁻¹ * (Real.sqrt (hwVecNormSq n i))⁻¹ *
       Real.sqrt (((Nat.factorial n : ℝ) * (Nat.factorial (n - i) : ℝ)) /
                  ((Nat.factorial 0 : ℝ) * (Nat.factorial i : ℝ)))) := by
    have hL_nn : 0 ≤ Real.sqrt (((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ))) *
        Real.sqrt (((d - i - 1 : ℕ) + 1 : ℝ) * ((n : ℝ) - ((d - i - 1 : ℕ) : ℝ))) *
        ((Real.sqrt (v3LNormSq n d (i + 1)))⁻¹ * (Real.sqrt (hwVecNormSq n (i + 1)))⁻¹ *
         Real.sqrt (((Nat.factorial n : ℝ) * (Nat.factorial (n - (i + 1)) : ℝ)) /
                    ((Nat.factorial 0 : ℝ) * (Nat.factorial (i + 1) : ℝ)))) := by positivity
    have hR_nn : 0 ≤ T_off n d i *
        ((Real.sqrt (v3LNormSq n d i))⁻¹ * (Real.sqrt (hwVecNormSq n i))⁻¹ *
         Real.sqrt (((Nat.factorial n : ℝ) * (Nat.factorial (n - i) : ℝ)) /
                    ((Nat.factorial 0 : ℝ) * (Nat.factorial i : ℝ)))) := by
      have := le_of_lt (T_off_pos hd hi); positivity
    have hsq :
        (Real.sqrt (((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ))) *
         Real.sqrt (((d - i - 1 : ℕ) + 1 : ℝ) * ((n : ℝ) - ((d - i - 1 : ℕ) : ℝ))) *
         ((Real.sqrt (v3LNormSq n d (i + 1)))⁻¹ * (Real.sqrt (hwVecNormSq n (i + 1)))⁻¹ *
          Real.sqrt (((Nat.factorial n : ℝ) * (Nat.factorial (n - (i + 1)) : ℝ)) /
                     ((Nat.factorial 0 : ℝ) * (Nat.factorial (i + 1) : ℝ))))) ^ 2 =
        (T_off n d i *
         ((Real.sqrt (v3LNormSq n d i))⁻¹ * (Real.sqrt (hwVecNormSq n i))⁻¹ *
          Real.sqrt (((Nat.factorial n : ℝ) * (Nat.factorial (n - i) : ℝ)) /
                     ((Nat.factorial 0 : ℝ) * (Nat.factorial i : ℝ))))) ^ 2 := by
      have hpos1 : 0 ≤ ((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ)) := by
        have : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show i ≤ n by omega)
        nlinarith
      have hpos2 : 0 ≤ (((d - i - 1 : ℕ) : ℝ) + 1) * ((n : ℝ) - ((d - i - 1 : ℕ) : ℝ)) := by
        have : ((d - i - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show d - i - 1 ≤ n by omega)
        nlinarith
      simp only [mul_pow, inv_pow, Real.sq_sqrt hpos1, Real.sq_sqrt hpos2,
        Real.sq_sqrt (le_of_lt v3LNormSq_pos),
        Real.sq_sqrt (le_of_lt (hwVecNormSq_pos (show i ≤ n by omega))),
        Real.sq_sqrt (le_of_lt (hwVecNormSq_pos (show i + 1 ≤ n by omega))),
        Real.sq_sqrt (show 0 ≤ ((Nat.factorial n : ℝ) * (Nat.factorial (n - (i + 1)) : ℝ)) /
          ((Nat.factorial 0 : ℝ) * (Nat.factorial (i + 1) : ℝ)) by positivity),
        Real.sq_sqrt (show 0 ≤ ((Nat.factorial n : ℝ) * (Nat.factorial (n - i) : ℝ)) /
          ((Nat.factorial 0 : ℝ) * (Nat.factorial i : ℝ)) by positivity)]
      unfold T_off v3LNormSq hwVecNormSq
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      -- Rewrite all `(Nat.factorial _ : ℝ)` as `factR _` and step factorials by 1
      change _ = _
      have hf_eq : ∀ m, (Nat.factorial m : ℝ) = factR m := fun _ => rfl
      simp only [hf_eq, factR_zero, one_mul]
      have s1 : factR (i + 1) = ((i + 1 : ℕ) : ℝ) * factR i := factR_succ i
      have s2 : factR (n - i) = ((n - i : ℕ) : ℝ) * factR (n - (i + 1)) := by
        have h : n - (i + 1) + 1 = n - i := by omega
        rw [← h, factR_succ, h]
      have s3 : factR (2 * n - i + 1) = ((2 * n - i + 1 : ℕ) : ℝ) * factR (2 * n - (i + 1) + 1) := by
        have h : 2 * n - (i + 1) + 1 + 1 = 2 * n - i + 1 := by omega
        rw [← h, factR_succ, h]
      have s4 : factR (3 * n - d - i + 1) = ((3 * n - d - i + 1 : ℕ) : ℝ) * factR (3 * n - d - (i + 1) + 1) := by
        have h : 3 * n - d - (i + 1) + 1 + 1 = 3 * n - d - i + 1 := by omega
        rw [← h, factR_succ, h]
      have s5 : factR (2 * n - d - i) = ((2 * n - d - i : ℕ) : ℝ) * factR (2 * n - d - (i + 1)) := by
        have h : 2 * n - d - (i + 1) + 1 = 2 * n - d - i := by omega
        rw [← h, factR_succ, h]
      have s6 : factR (2 * (n - i)) = ((2 * (n - i) : ℕ) : ℝ) * ((2 * (n - i) - 1 : ℕ) : ℝ) *
          factR (2 * (n - (i + 1))) := by
        have h1 : 2 * (n - (i + 1)) + 1 = 2 * (n - i) - 1 := by omega
        have h2 : (2 * (n - i) - 1) + 1 = 2 * (n - i) := by omega
        rw [← h2, factR_succ, h2, ← h1, factR_succ, h1]; ring
      have s7 : factR (2 * n - 2 * i + 1) =
          ((2 * (n - i) + 1 : ℕ) : ℝ) * ((2 * (n - i) : ℕ) : ℝ) *
          factR (2 * n - 2 * (i + 1) + 1) := by
        have h1 : 2 * n - 2 * (i + 1) + 1 + 1 = 2 * (n - i) := by omega
        have h2 : 2 * (n - i) + 1 = 2 * n - 2 * i + 1 := by omega
        rw [← h2, factR_succ, ← h1, factR_succ, h1]; ring
      have c1 : (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
      have c2 : (n : ℝ) - (i : ℝ) = ((n - i : ℕ) : ℝ) := (Nat.cast_sub (by omega)).symm
      have c3 : ((d - i - 1 : ℕ) : ℝ) + 1 = ((d - i : ℕ) : ℝ) := by
        have h : d - i - 1 + 1 = d - i := by omega
        rw [← h]; push_cast; ring
      have c4 : (n : ℝ) - ((d - i - 1 : ℕ) : ℝ) = ((n - d + i + 1 : ℕ) : ℝ) := by
        have h : n - (d - i - 1) = n - d + i + 1 := by omega
        rw [← h, Nat.cast_sub (show d - i - 1 ≤ n by omega)]
      have c5 : ((2 * (n - i) : ℕ) : ℝ) = 2 * ((n - i : ℕ) : ℝ) := by push_cast; ring
      rw [s1, s2, s3, s4, s5, s6, s7, c1, c2, c3, c4, c5]
      have hp1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hp2 : ((n - i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - i ≠ 0 by omega)
      have hp3 : ((2 * (n - i) - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 2 * (n - i) - 1 ≠ 0 by omega)
      have hp4 : ((2 * (n - i) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hp5 : ((2 * n - i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hp6 : ((3 * n - d - i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hp7 : ((2 * n - d - i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 2 * n - d - i ≠ 0 by omega)
      have hf1 := factR_ne_zero i
      have hf2 := factR_ne_zero (n - (i + 1))
      have hf3 := factR_ne_zero (2 * n - (i + 1) + 1)
      have hf4 := factR_ne_zero (3 * n - d - (i + 1) + 1)
      have hf5 := factR_ne_zero (2 * n - d - (i + 1))
      have hf6 := factR_ne_zero (2 * (n - (i + 1)))
      have hf7 := factR_ne_zero (2 * n - 2 * (i + 1) + 1)
      have hf8 := factR_ne_zero (3 * n - 2 * d + 1)
      generalize factR n = Fn, factR i = Fi, factR (n - (i + 1)) = Fni,
        factR (2 * n - (i + 1) + 1) = F2ni, factR (3 * n - d - (i + 1) + 1) = F3ndi,
        factR (2 * n - d - (i + 1)) = F2ndi, factR (2 * (n - (i + 1))) = F22ni,
        factR (2 * n - 2 * (i + 1) + 1) = F2n2i, factR (3 * n - 2 * d + 1) = F3n2d
        at hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 ⊢
      clear * - hp1 hp2 hp3 hp4 hp5 hp6 hp7 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8
      field_simp [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8]
    nlinarith [sq_nonneg (
      Real.sqrt (((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ))) *
      Real.sqrt (((d - i - 1 : ℕ) + 1 : ℝ) * ((n : ℝ) - ((d - i - 1 : ℕ) : ℝ))) *
      ((Real.sqrt (v3LNormSq n d (i + 1)))⁻¹ * (Real.sqrt (hwVecNormSq n (i + 1)))⁻¹ *
       Real.sqrt (((Nat.factorial n : ℝ) * (Nat.factorial (n - (i + 1)) : ℝ)) /
                  ((Nat.factorial 0 : ℝ) * (Nat.factorial (i + 1) : ℝ)))) -
      T_off n d i *
      ((Real.sqrt (v3LNormSq n d i))⁻¹ * (Real.sqrt (hwVecNormSq n i))⁻¹ *
       Real.sqrt (((Nat.factorial n : ℝ) * (Nat.factorial (n - i) : ℝ)) /
                  ((Nat.factorial 0 : ℝ) * (Nat.factorial i : ℝ)))))]
  have he_i_ne : e3L n d i p₀ ≠ 0 := by
    rw [he_i, Complex.ofReal_ne_zero]
    have h1 := Real.sqrt_pos.mpr (v3LNormSq_pos (n := n) (d := d) (i := i))
    have h2 := Real.sqrt_pos.mpr (hwVecNormSq_pos (show i ≤ n by omega))
    have h3 : 0 < Real.sqrt (((Nat.factorial n : ℝ) * (Nat.factorial (n - i) : ℝ)) /
        ((Nat.factorial 0 : ℝ) * (Nat.factorial i : ℝ))) :=
      Real.sqrt_pos.mpr (by positivity)
    positivity
  have heq : (star (e3L n d i) ⬝ᵥ (embed23 n (casimir2 n) *ᵥ e3L n d (i + 1))) * e3L n d i p₀ =
      (T_off n d i : ℂ) * e3L n d i p₀ := by
    rw [← hRHS, hLHS, he_i, he_ip1]
    exact_mod_cast hratio_real
  exact mul_right_cancel₀ he_i_ne heq

/-! ### 3. Main Identification: `F_phys n d = Matrix.of (recouplingF n d)` -/

/-- `F_phys n d` satisfies the exact same tridiagonal recurrence as `recouplingF n d`. -/
lemma F_phys_tridiag (n d : ℕ) (hd : d ≤ n) (i : Fin (d + 1)) (hi : i.val < d) (l : Fin (d + 1)) :
    (if h0 : 0 < i.val then
        T_off n d (i.val - 1) * F_phys n d ⟨i.val - 1, by omega⟩ l
      else 0) +
    T_diag n d i.val * F_phys n d i l +
    T_off n d i.val * F_phys n d ⟨i.val + 1, by omega⟩ l =
    (((n - l.val) * (n - l.val + 1) : ℕ) : ℝ) * F_phys n d i l := by
  apply Complex.ofReal_injective
  have hC23_herm : (embed23 n (casimir2 n))ᴴ = embed23 n (casimir2 n) := by
    rw [embed23_conjTranspose, casimir2_conjTranspose]
  -- Compute `⟨e3L i, C23 *ᵥ e3R l⟩` in two ways!
  -- Way 1: `C23 *ᵥ e3R l = (reverse3 * C12 * reverse3) *ᵥ (reverse3 *ᵥ e3L l) = (n-l)(n-l+1) • e3R l`!
  have hW1 : star (e3L n d i.val) ⬝ᵥ (embed23 n (casimir2 n) *ᵥ e3R n d l.val) =
      (((n - l.val) * (n - l.val + 1) : ℕ) : ℂ) * (star (e3L n d i.val) ⬝ᵥ e3R n d l.val) := by
    rw [← reverse3_mul_embed12_mul_reverse3 n (casimir2 n) (comm_swapOp_casimir2 n)]
    dsimp only [e3R]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        show reverse3 n *ᵥ (reverse3 n *ᵥ e3L n d l.val) = e3L n d l.val from by
          rw [mulVec_mulVec, reverse3_sq, one_mulVec],
        embed12_casimir2_mulVec_e3L n d l.val hd (by omega), mulVec_smul, dotProduct_smul, smul_eq_mul]
  -- Way 2: Expand `e3R l` in `e3L` basis and use `C23_diag`, `C23_off_diag`, `C23_tridiag_zero`!
  have hW2 : star (e3L n d i.val) ⬝ᵥ (embed23 n (casimir2 n) *ᵥ e3R n d l.val) =
      ((if h0 : 0 < i.val then (T_off n d (i.val - 1) : ℂ) * (star (e3L n d (i.val - 1)) ⬝ᵥ e3R n d l.val) else 0) +
       (T_diag n d i.val : ℂ) * (star (e3L n d i.val) ⬝ᵥ e3R n d l.val) +
       (T_off n d i.val : ℂ) * (star (e3L n d (i.val + 1)) ⬝ᵥ e3R n d l.val)) := by
    have hexp := e3L_expansion n d hd (e3R n d l.val)
      (S3p_mulVec_e3R n d l.val hd (by omega)) (S3z_mulVec_e3R n d l.val hd (by omega))
    conv_lhs => rw [hexp]
    rw [mulVec_sum, dotProduct_sum]
    have hterm : ∀ k : Fin (d + 1),
        star (e3L n d i.val) ⬝ᵥ (embed23 n (casimir2 n) *ᵥ ((star (e3L n d k.val) ⬝ᵥ e3R n d l.val) • e3L n d k.val)) =
        (if k.val = i.val then (T_diag n d i.val : ℂ) * (star (e3L n d i.val) ⬝ᵥ e3R n d l.val)
         else if k.val = i.val + 1 then (T_off n d i.val : ℂ) * (star (e3L n d (i.val + 1)) ⬝ᵥ e3R n d l.val)
         else if k.val + 1 = i.val then (T_off n d (i.val - 1) : ℂ) * (star (e3L n d (i.val - 1)) ⬝ᵥ e3R n d l.val)
         else 0) := by
      intro k
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
      by_cases h0 : k.val = i.val
      · simp only [h0, ↓reduceIte]; rw [C23_diag n d i.val hd (by omega)]; ring
      · by_cases h1 : k.val = i.val + 1
        · simp only [h0, h1, ↓reduceIte]; rw [C23_off_diag n d i.val hd hi, if_neg (by omega)]; ring
        · by_cases h2 : k.val + 1 = i.val
          · simp only [h0, h1, h2, ↓reduceIte]
            have hk_eq : k.val = i.val - 1 := by omega
            have hsym : star (e3L n d i.val) ⬝ᵥ (embed23 n (casimir2 n) *ᵥ e3L n d (i.val - 1)) =
                (T_off n d (i.val - 1) : ℂ) := by
              have h1' := dotProduct_mulVec_hermitian (embed23 n (casimir2 n)) hC23_herm
                (e3L n d (i.val - 1)) (e3L n d i.val)
              -- Since both vectors and C23 are real, `⟨e3L i, C23 e3L (i-1)⟩ = conj ⟨e3L (i-1), C23 e3L i⟩ = T_off (i-1)`!
              have hconj : star (star (e3L n d (i.val - 1)) ⬝ᵥ (embed23 n (casimir2 n) *ᵥ e3L n d i.val)) =
                  star (e3L n d i.val) ⬝ᵥ (embed23 n (casimir2 n) *ᵥ e3L n d (i.val - 1)) := by
                rw [← h1']
                simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
                apply Finset.sum_congr rfl; intro p _; ring
              have hoff := C23_off_diag n d (i.val - 1) hd (by omega)
              have hi_eq : i.val - 1 + 1 = i.val := by omega
              rw [hi_eq] at hoff
              rw [← hconj, hoff]; simp
            rw [hk_eq, hsym]; ring
          · simp only [h0, h1, h2, ↓reduceIte]
            rw [C23_tridiag_zero n d i.val k.val hd (by omega) (by omega)
              (Ne.symm h0) (Ne.symm h1) h2, mul_zero]
    simp_rw [hterm]
    -- Sum of 3 delta functions over `Fin (d + 1)`
    have hsplit :
        (∑ k : Fin (d + 1),
          (if k.val = i.val then (T_diag n d i.val : ℂ) * (star (e3L n d i.val) ⬝ᵥ e3R n d l.val)
           else if k.val = i.val + 1 then (T_off n d i.val : ℂ) * (star (e3L n d (i.val + 1)) ⬝ᵥ e3R n d l.val)
           else if k.val + 1 = i.val then (T_off n d (i.val - 1) : ℂ) * (star (e3L n d (i.val - 1)) ⬝ᵥ e3R n d l.val)
           else 0)) =
        (∑ k : Fin (d + 1), if k = i then (T_diag n d i.val : ℂ) * (star (e3L n d i.val) ⬝ᵥ e3R n d l.val) else 0) +
        (∑ k : Fin (d + 1), if k = ⟨i.val + 1, by omega⟩ then (T_off n d i.val : ℂ) * (star (e3L n d (i.val + 1)) ⬝ᵥ e3R n d l.val) else 0) +
        (∑ k : Fin (d + 1), if k.val + 1 = i.val then (T_off n d (i.val - 1) : ℂ) * (star (e3L n d (i.val - 1)) ⬝ᵥ e3R n d l.val) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      by_cases h0 : k = i
      · subst h0
        have h1 : ¬(k.val = k.val + 1) := by omega
        have h2 : ¬(k.val + 1 = k.val) := by omega
        have h3 : k ≠ ⟨k.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [h1, h2, h3]
      · have h0v : k.val ≠ i.val := fun h => h0 (Fin.ext h)
        by_cases h1 : k = ⟨i.val + 1, by omega⟩
        · subst h1
          have h2 : ¬(i.val + 1 + 1 = i.val) := by omega
          simp [h0, h0v, h2]
        · have h1v : k.val ≠ i.val + 1 := fun h => h1 (Fin.ext h)
          by_cases h2 : k.val + 1 = i.val <;> simp [h0, h0v, h1, h1v, h2]
    rw [hsplit]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hthird :
        (∑ k : Fin (d + 1), if k.val + 1 = i.val then (T_off n d (i.val - 1) : ℂ) * (star (e3L n d (i.val - 1)) ⬝ᵥ e3R n d l.val) else 0) =
        if h0 : 0 < i.val then (T_off n d (i.val - 1) : ℂ) * (star (e3L n d (i.val - 1)) ⬝ᵥ e3R n d l.val) else 0 := by
      by_cases h0 : 0 < i.val
      · simp only [h0, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · simp [show i.val - 1 + 1 = i.val by omega]
        · intro k _ hk
          have : k.val + 1 ≠ i.val := fun h => hk (Fin.ext (by dsimp; omega))
          simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [h0, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro k _
        have : k.val + 1 ≠ i.val := by omega
        simp [this]
    rw [hthird]; ring
  -- Multiply `hW2 = hW1` by `(-1)^d` and rewrite via `F_phys_cast`!
  have hEq : ((-1 : ℂ) ^ d) * (star (e3L n d i.val) ⬝ᵥ (embed23 n (casimir2 n) *ᵥ e3R n d l.val)) =
      ((-1 : ℂ) ^ d) * (star (e3L n d i.val) ⬝ᵥ (embed23 n (casimir2 n) *ᵥ e3R n d l.val)) := rfl
  conv_lhs at hEq => rw [hW2]
  conv_rhs at hEq => rw [hW1]
  by_cases h0 : 0 < i.val
  · simp only [h0, ↓reduceDIte] at hEq ⊢
    push_cast at hEq ⊢
    simp only [F_phys_cast]
    linear_combination hEq
  · simp only [h0, ↓reduceDIte] at hEq ⊢
    push_cast at hEq ⊢
    simp only [F_phys_cast]
    linear_combination hEq

/-- **Main Identification Theorem (`R01`)**: The concrete physical three-site recoupling matrix
`F_phys n d` on `H_{n, d} ⊂ V_S^{\otimes 3}` equals `Matrix.of (recouplingF n d)` for ALL
`n : ℕ` and `0 ≤ d ≤ n`! -/
theorem F_phys_eq_recouplingF (n d : ℕ) (hd : d ≤ n) :
    F_phys n d = Matrix.of (recouplingF n d) := by
  apply tridiag_symm_eq (T_diag n d) (T_off n d) (fun l : Fin (d + 1) => (((n - l.val) * (n - l.val + 1) : ℕ) : ℝ))
  · intro i hi; exact T_off_pos hd hi
  · exact F_phys_symm n d
  · ext i l; simp [recouplingF_symm]
  · intro i hi l; exact F_phys_tridiag n d hd i hi l
  · intro i hi l; simpa using recouplingF_tridiag n d hd i hi l
  · intro l; simpa using recouplingF_first_row_ne_zero n d hd l
  · simpa using recouplingF_last_diag_ne_zero n d hd
  · simpa using F_phys_last_diag n d hd

/-- Corollary: `Matrix.of (recouplingF n d)` is a `SymmInvolution (d + 1)` and satisfies the
exact cycle identity `parityDiag d * (F * parityDiag d * F) * parityDiag d = (-1)^d • F`! -/
def physicalFblock (n d : ℕ) (hd : d ≤ n) : SymmInvolution (d + 1) where
  mat := Matrix.of (recouplingF n d)
  symm := by rw [← F_phys_eq_recouplingF n d hd]; exact F_phys_symm n d
  sq := by rw [← F_phys_eq_recouplingF n d hd]; exact F_phys_sq n d hd

theorem recouplingF_cycle (n d : ℕ) (hd : d ≤ n) :
    parityDiag d * (Matrix.of (recouplingF n d) * parityDiag d * Matrix.of (recouplingF n d)) *
      parityDiag d = ((-1 : ℝ) ^ d) • Matrix.of (recouplingF n d) := by
  rw [← F_phys_eq_recouplingF n d hd]
  exact F_phys_cycle n d hd

/-! ### 4. Physical-to-Block Projection (`physicalRC_to_blockRC` & `ybe_to_block_ybe`) -/

/-- Matrix representation of `embed12 n (∑ j, c_j • pairProj n j)` on `H_{n, d}` in the `e3L` basis. -/
lemma embed12_spectral_mulVec_e3L (n d : ℕ) (hd : d ≤ n) (a : Fin (n + 1) → ℝ) (i : Fin (d + 1)) :
    embed12 n (∑ j : Fin (n + 1), (a ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j) *ᵥ e3L n d i.val =
    (a ⟨i.val, by omega⟩ : ℂ) • e3L n d i.val := by
  have hsum : embed12 n (∑ j : Fin (n + 1), (a ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j) =
      ∑ j : Fin (n + 1), (a ⟨n - j.val, by omega⟩ : ℂ) • embed12 n (pairProj n j) := by
    ext ⟨x, y, z⟩ ⟨x', y', z'⟩
    simp only [embed12, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hz : z = z' <;> simp [hz]
  rw [hsum, Matrix.sum_mulVec]
  rw [Finset.sum_eq_single ⟨n - i.val, by omega⟩]
  · rw [Matrix.smul_mulVec, embed12_pairProj_mulVec_e3L n d i.val hd (by omega) ⟨n - i.val, by omega⟩]
    simp only [↓reduceIte, one_smul]
    have hidx : (⟨n - (n - i.val), by omega⟩ : Fin (n + 1)) = ⟨i.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
  · intro j _ hj
    rw [Matrix.smul_mulVec, embed12_pairProj_mulVec_e3L n d i.val hd (by omega) j]
    have hne : j.val ≠ n - i.val := fun h => hj (Fin.ext h)
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Matrix representation of `embed23 n (∑ j, c_j • pairProj n j)` on `H_{n, d}` in the `e3L` basis. -/
lemma embed23_spectral_mulVec_e3L (n d : ℕ) (hd : d ≤ n) (a : Fin (n + 1) → ℝ) (i : Fin (d + 1)) :
    embed23 n (∑ j : Fin (n + 1), (a ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j) *ᵥ e3L n d i.val =
    ∑ k : Fin (d + 1),
      (((Matrix.of (recouplingF n d) * diagonal (fun r : Fin (d + 1) => a ⟨r.val, by omega⟩) *
         Matrix.of (recouplingF n d)) k i : ℝ) : ℂ) • e3L n d k.val := by
  set H : Matrix (Site2 n) (Site2 n) ℂ :=
    ∑ j : Fin (n + 1), (a ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j
  have hH_swap : comm (swapOp n) H = 0 := by
    apply sub_eq_zero.mpr
    dsimp only [H]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.mul_smul, Matrix.smul_mul, sub_eq_zero.mp (comm_swapOp_pairProj n j)]
  rw [← reverse3_mul_embed12_mul_reverse3 n H hH_swap, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  change reverse3 n *ᵥ (embed12 n H *ᵥ e3R n d i.val) = _
  have hexp := e3L_expansion n d hd (e3R n d i.val)
    (S3p_mulVec_e3R n d i.val hd (by omega)) (S3z_mulVec_e3R n d i.val hd (by omega))
  have hstep1 : embed12 n H *ᵥ e3R n d i.val =
      ∑ r : Fin (d + 1), ((star (e3L n d r.val) ⬝ᵥ e3R n d i.val) * (a ⟨r.val, by omega⟩ : ℂ)) • e3L n d r.val := by
    conv_lhs => rw [hexp]
    rw [mulVec_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [mulVec_smul, embed12_spectral_mulVec_e3L n d hd a r, smul_smul, mul_comm]
  rw [hstep1, mulVec_sum]
  have hstep2 : ∀ r : Fin (d + 1),
      reverse3 n *ᵥ (((star (e3L n d r.val) ⬝ᵥ e3R n d i.val) * (a ⟨r.val, by omega⟩ : ℂ)) • e3L n d r.val) =
      ∑ k : Fin (d + 1),
        (((star (e3L n d k.val) ⬝ᵥ e3R n d r.val) * (a ⟨r.val, by omega⟩ : ℂ) *
          (star (e3L n d r.val) ⬝ᵥ e3R n d i.val))) • e3L n d k.val := by
    intro r
    rw [mulVec_smul]
    change _ • e3R n d r.val = _
    have hexp_r := e3L_expansion n d hd (e3R n d r.val)
      (S3p_mulVec_e3R n d r.val hd (by omega)) (S3z_mulVec_e3R n d r.val hd (by omega))
    conv_lhs => rw [hexp_r]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [smul_smul]; congr 1; ring
  simp_rw [hstep2]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [← Finset.sum_smul]
  congr 1
  rw [← F_phys_eq_recouplingF n d hd, mul_apply]
  simp only [Matrix.mul_diagonal, Complex.ofReal_sum, Complex.ofReal_mul, F_phys_cast]
  apply Finset.sum_congr rfl; intro r _
  have hsgn : ((-1 : ℂ) ^ d) * ((-1 : ℂ) ^ d) = 1 := by rw [← mul_pow]; norm_num
  linear_combination -(star (e3L n d k.val) ⬝ᵥ e3R n d r.val) * (a ⟨r.val, by omega⟩ : ℂ) *
    (star (e3L n d r.val) ⬝ᵥ e3R n d i.val) * hsgn

/-- **Operator-to-Block-Matrix Projection Homomorphism**:
For any operator `M` preserving the span of `e3L n d` with matrix `A` (`M *ᵥ e3L i = ∑ k, A k i • e3L k`)
and `N` with matrix `B`, `M * N` has matrix `A * B`, `M + N` has `A + B`, `M - N` has `A - B`. -/
lemma block_mat_mul {n d : ℕ} (hd : d ≤ n) (M N : Matrix (Site3 n) (Site3 n) ℂ)
    (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hM : ∀ i : Fin (d + 1), M *ᵥ e3L n d i.val = ∑ k : Fin (d + 1), (A k i : ℂ) • e3L n d k.val)
    (hN : ∀ i : Fin (d + 1), N *ᵥ e3L n d i.val = ∑ k : Fin (d + 1), (B k i : ℂ) • e3L n d k.val) :
    ∀ i : Fin (d + 1), (M * N) *ᵥ e3L n d i.val = ∑ k : Fin (d + 1), (((A * B) k i : ℝ) : ℂ) • e3L n d k.val := by
  intro i
  rw [← mulVec_mulVec, hN i, mulVec_sum]
  have h1 : ∀ r : Fin (d + 1),
      M *ᵥ ((B r i : ℂ) • e3L n d r.val) =
      ∑ k : Fin (d + 1), ((A k r : ℂ) * (B r i : ℂ)) • e3L n d k.val := by
    intro r
    rw [mulVec_smul, hM r, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [smul_smul, mul_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [← Finset.sum_smul]
  congr 1
  simp [mul_apply]

lemma block_mat_eq_of_mulVec {n d : ℕ} (hd : d ≤ n)
    (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (h : ∀ i : Fin (d + 1),
      (∑ k : Fin (d + 1), (A k i : ℂ) • e3L n d k.val) =
      (∑ k : Fin (d + 1), (B k i : ℂ) • e3L n d k.val)) :
    A = B := by
  ext k i
  apply Complex.ofReal_injective
  have hi := congrArg (star (e3L n d k.val) ⬝ᵥ ·) (h i)
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at hi
  rw [Finset.sum_eq_single k, Finset.sum_eq_single k] at hi
  · rw [e3L_orthonormal n d hd k k, if_pos rfl, mul_one, mul_one] at hi
    exact hi
  · intro r _ hr; rw [e3L_orthonormal n d hd k r, if_neg (Ne.symm hr), mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro r _ hr; rw [e3L_orthonormal n d hd k r, if_neg (Ne.symm hr), mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Physical RC to BlockRC Projection Theorem (`R01`)**:
If `h = ∑ j, a_{n-j} P_j` and `E = ∑ j, e_{n-j} P_j` satisfy the full three-site physical
Reshetikhin equation `reshetikhinD (embed12 n h) (embed23 n h) = embed23 n E - embed12 n E`,
then `(a, e)` satisfies `BlockRC (Matrix.of (recouplingF n d))` on EVERY block `0 ≤ d ≤ n`! -/
theorem physicalRC_to_blockRC (n d : ℕ) (hd : d ≤ n) (a e : Fin (n + 1) → ℝ)
    (hrc : reshetikhinD
      (embed12 n (∑ j : Fin (n + 1), (a ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j))
      (embed23 n (∑ j : Fin (n + 1), (a ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j)) =
      embed23 n (∑ j : Fin (n + 1), (e ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j) -
      embed12 n (∑ j : Fin (n + 1), (e ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j)) :
    BlockRC (Matrix.of (recouplingF n d))
      (fun i : Fin (d + 1) => a ⟨i.val, by omega⟩)
      (fun i : Fin (d + 1) => e ⟨i.val, by omega⟩) := by
  set H := ∑ j : Fin (n + 1), (a ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j
  set E := ∑ j : Fin (n + 1), (e ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j
  set A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := diagonal (fun i : Fin (d + 1) => a ⟨i.val, by omega⟩)
  set F : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of (recouplingF n d)
  set B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := F * A * F
  set EA : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := diagonal (fun i : Fin (d + 1) => e ⟨i.val, by omega⟩)
  set EB : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := F * EA * F
  have h12 : ∀ i : Fin (d + 1), embed12 n H *ᵥ e3L n d i.val = ∑ k : Fin (d + 1), (A k i : ℂ) • e3L n d k.val := by
    intro i
    rw [embed12_spectral_mulVec_e3L n d hd a i]
    rw [Finset.sum_eq_single i]
    · simp [A, diagonal_apply]
    · intro k _ hk; simp [A, diagonal_apply, hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h23 : ∀ i : Fin (d + 1), embed23 n H *ᵥ e3L n d i.val = ∑ k : Fin (d + 1), (B k i : ℂ) • e3L n d k.val :=
    fun i => embed23_spectral_mulVec_e3L n d hd a i
  have hE12 : ∀ i : Fin (d + 1), embed12 n E *ᵥ e3L n d i.val = ∑ k : Fin (d + 1), (EA k i : ℂ) • e3L n d k.val := by
    intro i
    rw [embed12_spectral_mulVec_e3L n d hd e i]
    rw [Finset.sum_eq_single i]
    · simp [EA, diagonal_apply]
    · intro k _ hk; simp [EA, diagonal_apply, hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hE23 : ∀ i : Fin (d + 1), embed23 n E *ᵥ e3L n d i.val = ∑ k : Fin (d + 1), (EB k i : ℂ) • e3L n d k.val :=
    fun i => embed23_spectral_mulVec_e3L n d hd e i
  have hadd : ∀ {M N : Matrix (Site3 n) (Site3 n) ℂ} {X Y : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ},
      (∀ i, M *ᵥ e3L n d i.val = ∑ k, (X k i : ℂ) • e3L n d k.val) →
      (∀ i, N *ᵥ e3L n d i.val = ∑ k, (Y k i : ℂ) • e3L n d k.val) →
      ∀ i, (M + N) *ᵥ e3L n d i.val = ∑ k, (((X + Y) k i : ℝ) : ℂ) • e3L n d k.val := by
    intro M N X Y hX hY i
    rw [add_mulVec, hX i, hY i, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; rw [← add_smul]; simp
  have hsub : ∀ {M N : Matrix (Site3 n) (Site3 n) ℂ} {X Y : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ},
      (∀ i, M *ᵥ e3L n d i.val = ∑ k, (X k i : ℂ) • e3L n d k.val) →
      (∀ i, N *ᵥ e3L n d i.val = ∑ k, (Y k i : ℂ) • e3L n d k.val) →
      ∀ i, (M - N) *ᵥ e3L n d i.val = ∑ k, (((X - Y) k i : ℝ) : ℂ) • e3L n d k.val := by
    intro M N X Y hX hY i
    rw [sub_mulVec, hX i, hY i, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; rw [← sub_smul]; simp
  have hcomm_mat := hsub (block_mat_mul hd _ _ _ _ h12 h23) (block_mat_mul hd _ _ _ _ h23 h12)
  have hD_mat := hsub (block_mat_mul hd _ _ _ _ hcomm_mat (hadd h12 h23))
                      (block_mat_mul hd _ _ _ _ (hadd h12 h23) hcomm_mat)
  have hR_mat := hsub hE23 hE12
  change reshetikhinD A B = EB - EA
  unfold reshetikhinD comm
  apply block_mat_eq_of_mulVec hd
  intro i
  rw [← hD_mat i, ← hR_mat i]
  exact congrArg (· *ᵥ e3L n d i.val) hrc

/-- **Physical Braided YBE to Block Braided YBE Projection**:
Projects any spectral braided YBE identity on `Site3 n` directly onto block `d ≤ n`. -/
theorem ybe_to_block_ybe (n d : ℕ) (hd : d ≤ n) (a b c : Fin (n + 1) → ℝ)
    (hybe :
      embed12 n (∑ j : Fin (n + 1), (a ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j) *
      embed23 n (∑ j : Fin (n + 1), (b ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j) *
      embed12 n (∑ j : Fin (n + 1), (c ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j) =
      embed23 n (∑ j : Fin (n + 1), (c ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j) *
      embed12 n (∑ j : Fin (n + 1), (b ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j) *
      embed23 n (∑ j : Fin (n + 1), (a ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j)) :
    let F : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of (recouplingF n d)
    let DA := diagonal (fun i : Fin (d + 1) => a ⟨i.val, by omega⟩)
    let DB := diagonal (fun i : Fin (d + 1) => b ⟨i.val, by omega⟩)
    let DC := diagonal (fun i : Fin (d + 1) => c ⟨i.val, by omega⟩)
    DA * (F * DB * F) * DC = (F * DC * F) * DB * (F * DA * F) := by
  intro F DA DB DC
  have h12 : ∀ (f : Fin (n + 1) → ℝ) (i : Fin (d + 1)),
      embed12 n (∑ j : Fin (n + 1), (f ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j) *ᵥ e3L n d i.val =
      ∑ k : Fin (d + 1), ((diagonal (fun r : Fin (d + 1) => f ⟨r.val, by omega⟩) k i : ℝ) : ℂ) • e3L n d k.val := by
    intro f i
    rw [embed12_spectral_mulVec_e3L n d hd f i, Finset.sum_eq_single i]
    · simp [diagonal_apply]
    · intro k _ hk; simp [diagonal_apply, hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hL := block_mat_mul hd _ _ _ _
    (block_mat_mul hd _ _ _ _ (h12 a) (embed23_spectral_mulVec_e3L n d hd b)) (h12 c)
  have hR := block_mat_mul hd _ _ _ _
    (block_mat_mul hd _ _ _ _ (embed23_spectral_mulVec_e3L n d hd c) (h12 b))
    (embed23_spectral_mulVec_e3L n d hd a)
  apply block_mat_eq_of_mulVec hd
  intro i
  have hLi := hL i
  have hRi := hR i
  dsimp only [F, DA, DB, DC] at hLi hRi ⊢
  rw [← hLi, ← hRi]
  exact congrArg (· *ᵥ e3L n d i.val) hybe

end AllSpin
