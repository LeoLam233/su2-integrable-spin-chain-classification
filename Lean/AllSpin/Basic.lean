import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# AllSpin.Basic

Core algebraic definitions for the paper
*All-spin classification of isotropic nearest-neighbour integrable chains*
(frozen manuscript `AllSpin_Classification_Final.tex`, Nov 24, 2026).

Covers:
- Reshetikhin cubic bracket `D(A, B) = [[A, B], A + B]` and its expansion (eqs. (1), (3), lines 35-37, 85-86).
- Affine invariance of `D` and the Reshetikhin condition (line 39).
- Harmonic numbers `H_j` and the five spectral families I--V in both pair-spin order `λ_j`
  and deficit order `a_i = λ_{n-i}` (eq. (list), lines 44-49, 71).
- Real affine equivalence of spectra.
-/

noncomputable section

namespace AllSpin

/-- Lie commutator `[A, B] = A * B - B * A` in an associative ring. -/
def comm {R : Type*} [Ring R] (A B : R) : R := A * B - B * A

/-- The Reshetikhin cubic bracket `𝒟(A, B) = [[A, B], A + B]` (eq. (1), line 36). -/
def reshetikhinD {R : Type*} [Ring R] (A B : R) : R :=
  comm (comm A B) (A + B)

/-- Expansion of `𝒟(A, B)` (eq. (3), line 86):
`𝒟(A, B) = 2ABA - 2BAB - BA^2 - A^2B + AB^2 + B^2A`. -/
theorem reshetikhinD_expand {R : Type*} [Ring R] (A B : R) :
    reshetikhinD A B =
      2 * (A * B * A) - 2 * (B * A * B)
        - B * A ^ 2 - A ^ 2 * B + A * B ^ 2 + B ^ 2 * A := by
  unfold reshetikhinD comm
  simp only [sq]
  noncomm_ring

/-- Antisymmetry of `𝒟(A, B)` under swapping `A` and `B`. -/
theorem reshetikhinD_swap {R : Type*} [Ring R] (A B : R) :
    reshetikhinD B A = -reshetikhinD A B := by
  unfold reshetikhinD comm
  noncomm_ring

/-- Scaling invariance: `𝒟(a • A, a • B) = a^3 • 𝒟(A, B)` in an algebra over a commutative ring. -/
theorem reshetikhinD_smul {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    (a : k) (A B : R) :
    reshetikhinD (a • A) (a • B) = (a ^ 3) • reshetikhinD A B := by
  unfold reshetikhinD comm
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_add, ← smul_sub, smul_smul]
  rw [show a * (a * a) = a ^ 3 by ring, show a * a * a = a ^ 3 by ring, smul_sub]

/-- Shift invariance: adding a scalar multiple of `1` to both `A` and `B` preserves `𝒟(A, B)`. -/
theorem reshetikhinD_add_scalar {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    (b : k) (A B : R) :
    reshetikhinD (A + algebraMap k R b) (B + algebraMap k R b) = reshetikhinD A B := by
  have hcomm : comm (A + algebraMap k R b) (B + algebraMap k R b) = comm A B := by
    unfold comm
    have hA : A * algebraMap k R b = algebraMap k R b * A := (Algebra.commutes b A).symm
    have hB : B * algebraMap k R b = algebraMap k R b * B := (Algebra.commutes b B).symm
    calc
      (A + algebraMap k R b) * (B + algebraMap k R b) -
          (B + algebraMap k R b) * (A + algebraMap k R b)
          = (A * B + A * algebraMap k R b + algebraMap k R b * B + algebraMap k R b * algebraMap k R b) -
            (B * A + B * algebraMap k R b + algebraMap k R b * A + algebraMap k R b * algebraMap k R b) := by
              noncomm_ring
      _ = A * B - B * A := by rw [hA, hB]; abel
  unfold reshetikhinD
  rw [hcomm]
  unfold comm
  have h1 : (A * B - B * A) * (algebraMap k R b + algebraMap k R b) =
      (algebraMap k R b + algebraMap k R b) * (A * B - B * A) := by
    have := Algebra.commutes (b + b) (A * B - B * A)
    simpa [map_add] using this.symm
  calc
    (A * B - B * A) * (A + algebraMap k R b + (B + algebraMap k R b)) -
        (A + algebraMap k R b + (B + algebraMap k R b)) * (A * B - B * A)
        = (A * B - B * A) * (A + B) + (A * B - B * A) * (algebraMap k R b + algebraMap k R b) -
          ((A + B) * (A * B - B * A) + (algebraMap k R b + algebraMap k R b) * (A * B - B * A)) := by
            noncomm_ring
    _ = (A * B - B * A) * (A + B) - (A + B) * (A * B - B * A) := by rw [h1]; abel

/-- Combined affine transformation law for `𝒟` (line 39):
`𝒟(a • A + b • 1, a • B + b • 1) = a^3 • 𝒟(A, B)`. -/
theorem reshetikhinD_affine {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    (a b : k) (A B : R) :
    reshetikhinD (a • A + algebraMap k R b) (a • B + algebraMap k R b) =
      (a ^ 3) • reshetikhinD A B := by
  rw [reshetikhinD_add_scalar, reshetikhinD_smul]

/-- Harmonic numbers `H_j = ∑_{r=1}^j 1/r` with `H_0 = 0` (line 46). -/
def harmonic (j : ℕ) : ℝ :=
  ∑ r ∈ Finset.range j, (1 : ℝ) / ((r + 1 : ℕ) : ℝ)

@[simp] theorem harmonic_zero : harmonic 0 = 0 := by simp [harmonic]

theorem harmonic_succ (j : ℕ) :
    harmonic (j + 1) = harmonic j + 1 / ((j + 1 : ℕ) : ℝ) := by
  simp [harmonic, Finset.sum_range_succ]

/-- Family I (permutation) pair-spin eigenvalues `λ_j^I = (-1)^{n-j}` (line 44). -/
def familyI (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (-1 : ℝ) ^ (n - j.val)

/-- Family II (orthogonal/symplectic) pair-spin eigenvalues (line 45):
`λ_j^II = ((n+1)/2 - (-1)^n) * (-1)^{n-j} - (-1)^n * (n+1) * δ_{j,0}`. -/
def familyII (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (((n + 1 : ℕ) : ℝ) / 2 - (-1 : ℝ) ^ n) * (-1 : ℝ) ^ (n - j.val) -
    if j.val = 0 then (-1 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ) else 0

/-- Family III (rational XXX) pair-spin eigenvalues `λ_j^III = H_j` (line 46). -/
def familyIII (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  harmonic j.val

/-- Family IV (singlet projector) pair-spin eigenvalues `λ_j^IV = δ_{j,0}` (line 47). -/
def familyIV (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  if j.val = 0 then 1 else 0

/-- Family V (spin-3 `G_2` exception, `n = 6` only) pair-spin eigenvalues (line 48):
`(11, 7, -17, -11, -17, 7, -17)` for `j = 0, 1, 2, 3, 4, 5, 6`. -/
def familyV (j : Fin 7) : ℝ :=
  match j.val with
  | 0 => 11
  | 1 => 7
  | 2 => -17
  | 3 => -11
  | 4 => -17
  | 5 => 7
  | _ => -17

/-- Deficit-indexed spectrum `a_i = λ_{n-i}` (line 71). -/
def toDeficit {n : ℕ} (lam : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  lam ⟨n - i.val, by omega⟩

/-- Pair-spin spectrum `λ_j = a_{n-j}` recovered from deficit indexing. -/
def fromDeficit {n : ℕ} (a : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  a ⟨n - j.val, by omega⟩

@[simp] theorem fromDeficit_toDeficit {n : ℕ} (lam : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    fromDeficit (toDeficit lam) j = lam j := by
  unfold fromDeficit toDeficit
  dsimp only
  congr 1
  apply Fin.ext
  dsimp only
  omega

@[simp] theorem toDeficit_fromDeficit {n : ℕ} (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    toDeficit (fromDeficit a) i = a i := by
  unfold fromDeficit toDeficit
  dsimp only
  congr 1
  apply Fin.ext
  dsimp only
  omega

/-- Real nonzero affine equivalence of two spectra on `Fin (n + 1)` (line 39). -/
def AffineEquivSpec {n : ℕ} (lam mu : Fin (n + 1) → ℝ) : Prop :=
  ∃ (a b : ℝ), a ≠ 0 ∧ ∀ j, lam j = a * mu j + b

theorem AffineEquivSpec.refl {n : ℕ} (lam : Fin (n + 1) → ℝ) : AffineEquivSpec lam lam :=
  ⟨1, 0, one_ne_zero, fun j => by ring⟩

theorem AffineEquivSpec.symm {n : ℕ} {lam mu : Fin (n + 1) → ℝ}
    (h : AffineEquivSpec lam mu) : AffineEquivSpec mu lam := by
  rcases h with ⟨a, b, ha, hEq⟩
  refine ⟨a⁻¹, -b / a, inv_ne_zero ha, fun j => ?_⟩
  have := hEq j
  field_simp [ha]
  linarith

theorem AffineEquivSpec.trans {n : ℕ} {lam mu nu : Fin (n + 1) → ℝ}
    (h1 : AffineEquivSpec lam mu) (h2 : AffineEquivSpec mu nu) : AffineEquivSpec lam nu := by
  rcases h1 with ⟨a1, b1, ha1, hEq1⟩
  rcases h2 with ⟨a2, b2, ha2, hEq2⟩
  refine ⟨a1 * a2, a1 * b2 + b1, mul_ne_zero ha1 ha2, fun j => ?_⟩
  rw [hEq1 j, hEq2 j]
  ring

/-- A spectrum is nonconstant if it takes at least two distinct values. -/
def NonconstantSpec {n : ℕ} (lam : Fin (n + 1) → ℝ) : Prop :=
  ∃ j₁ j₂ : Fin (n + 1), lam j₁ ≠ lam j₂

/-- Membership in one of the five families of Theorem 1 up to real nonzero affine equivalence. -/
def InFiveFamilies (n : ℕ) (lam : Fin (n + 1) → ℝ) : Prop :=
  AffineEquivSpec lam (familyI n) ∨
  AffineEquivSpec lam (familyII n) ∨
  AffineEquivSpec lam (familyIII n) ∨
  AffineEquivSpec lam (familyIV n) ∨
  ∃ hn : n = 6, AffineEquivSpec lam (fun j => familyV ⟨j.val, by omega⟩)

/-- Normalized permutation deficit spectrum `a_i^{perm} = (1 - (-1)^i) / 2` (line 184). -/
def aPerm (i : ℕ) : ℝ := (1 - (-1 : ℝ) ^ i) / 2

/-- Normalized rational XXX deficit spectrum `a_i^{XXX} = n * (H_n - H_{n-i})` (line 185). -/
def aXXX (n i : ℕ) : ℝ := (n : ℝ) * (harmonic n - harmonic (n - i))

/-- Family I is affinely equivalent to `aPerm` in deficit indexing. -/
theorem affineEquiv_familyI_aPerm (n : ℕ) :
    AffineEquivSpec (fromDeficit (fun i : Fin (n + 1) => aPerm i.val)) (familyI n) := by
  refine ⟨-1 / 2, 1 / 2, by norm_num, fun j => ?_⟩
  simp only [fromDeficit, aPerm, familyI]
  ring

/-- Family III is affinely equivalent to `aXXX` in deficit indexing for `n > 0`. -/
theorem affineEquiv_familyIII_aXXX (n : ℕ) (hn : 0 < n) :
    AffineEquivSpec (fromDeficit (fun i : Fin (n + 1) => aXXX n i.val)) (familyIII n) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  refine ⟨-(n : ℝ), (n : ℝ) * harmonic n, neg_ne_zero.mpr hnR, fun j => ?_⟩
  simp only [fromDeficit, aXXX, familyIII]
  have hsub : n - (n - j.val) = j.val := by omega
  rw [hsub]
  ring

/-- Family V in deficit order `(0, 1, 0, 1/4, 0, 1, 7/6)` maps to `familyV` under `a ↦ 24a - 17` (line 438). -/
theorem affineEquiv_familyV_deficit :
    AffineEquivSpec
      (fromDeficit (n := 6) (fun i =>
        match i.val with
        | 0 => 0
        | 1 => 1
        | 2 => 0
        | 3 => (1 : ℝ) / 4
        | 4 => 0
        | 5 => 1
        | _ => (7 : ℝ) / 6))
      familyV := by
  refine ⟨(1 : ℝ) / 24, (17 : ℝ) / 24, by norm_num, fun j => ?_⟩
  fin_cases j <;> simp [fromDeficit, familyV] <;> norm_num

end AllSpin
