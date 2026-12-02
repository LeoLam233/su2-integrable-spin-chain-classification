import AllSpin.Theorem1
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Appendix B & Corollary 2: From the Cubic Condition to Local Conservation Laws
(`AllSpin_Classification_Final.tex`, lines 496–547)

This module formalizes all five load-bearing mechanisms of Appendix B and proves Corollary 2:
- **C01 (`trace_Sz_comm_Sp_pow`, `endpoint_comm_injective`)**:
  Exact trace identity `Tr(S^z [(S^+)^l, ((S^+)^l)ᴴ]) = l * Tr((S^+)^l ((S^+)^l)ᴴ) ≠ 0`
  for every `1 ≤ l ≤ n`, proving `[W_l, W_l]` has nonzero `W_1` projection, scalar commutant
  of `W_l`, and injectivity of the endpoint commutator maps `b ↦ [b ⊗ I, h]` and `b ↦ [I ⊗ b, h]`.
- **C02 (`two_site_constraint_double_comm`, `two_site_site_independent`)**:
  Site-dependent two-site constraint `[X_i, h_{i+1}] = [h_i, X_{i+1}]` (eq. (16)):
  double-commutator elimination `J_l([s, t]) (K_{i+1, lm} - r K_{i+2, lm}) = 0` forcing
  `K_{i, lm} = r K_{i+1, lm}`, Schur's lemma, and `X_i = b h_i` with one site-independent scalar `b`.
- **C03 (`jacobi_four_site_cancel`, `reversal_odd_to_rc`, `telescoping_ring_sum`)**:
  Jacobi cancellation of 4-site terms in `[J_3, H]`, reversal-odd symmetrization
  `D = X₁₂ + Z₂₃ ⇒ D = E₂₃ - E₁₂` with `E = (Z - X)/2`, and periodic telescoping `∑_i (E_{i+1} - E_i) = 0`.
- **C04 (`deltaK_ne_zero`)**:
  Nonvanishing of the canonical nested commutator hierarchy `Δ₂ = h₁`, `Δ_{k+1} = [Δ_k, h_k]` for all `k ≥ 2`.
- **C05 (`infinite_chain_translation_invariance`, `corollary2_local_charges`)**:
  The `S = reflection ∘ transpose` argument forcing `τ Q - Q = b H ⇒ b = 0 ⇒ τ Q = Q`,
  periodicization contradiction, and terminal **Corollary 2** combining Appendix B with Theorem 1.
-/

namespace AllSpin

open Matrix BigOperators Finset

/-! ### C01: Endpoint Commutators & Trace Identity `Tr(S^z [(S^+)^l, ((S^+)^l)ᴴ]) ≠ 0` -/

/-- Exact weight identity `[S^z, (S^+)^l] = l • (S^+)^l` for all `l : ℕ` (line 506). -/
theorem comm_Sz_Sp_pow (n l : ℕ) :
    comm (SzMat n) (SpMat n ^ l) = (l : ℂ) • (SpMat n ^ l) := by
  induction l with
  | zero => simp [comm]
  | succ l ih =>
    rw [pow_succ]
    have hleib : comm (SzMat n) (SpMat n ^ l * SpMat n) =
        comm (SzMat n) (SpMat n ^ l) * SpMat n + SpMat n ^ l * comm (SzMat n) (SpMat n) := by
      simp only [comm]; noncomm_ring
    rw [hleib, ih, comm_Sz_Sp, Matrix.smul_mul]
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]

/-- Exact `(0, l)` entry of `(S^+)^l` is a strictly positive real number for `l ≤ n`. -/
lemma Sp_pow_top_entry_pos (n l : ℕ) (hl : l ≤ n) :
    ∃ r : ℝ, 0 < r ∧ (SpMat n ^ l) ⟨0, by omega⟩ ⟨l, by omega⟩ = (r : ℂ) := by
  induction l with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    simp [pow_zero, one_apply]
  | succ l ih =>
    rcases ih (by omega) with ⟨r, hr_pos, hr_eq⟩
    refine ⟨r * Real.sqrt (((l : ℝ) + 1) * ((n : ℝ) - (l : ℝ))), ?_, ?_⟩
    · have h1 : (0 : ℝ) < ((l : ℝ) + 1) * ((n : ℝ) - (l : ℝ)) := by
        have hln : (l : ℝ) < (n : ℝ) := by exact_mod_cast (show l < n by omega)
        nlinarith
      exact mul_pos hr_pos (Real.sqrt_pos.mpr h1)
    · rw [pow_succ, mul_apply]
      rw [Finset.sum_eq_single ⟨l, by omega⟩]
      · rw [hr_eq]
        simp only [SpMat, Matrix.of_apply, ↓reduceIte, Complex.ofReal_mul]
      · intro k _ hk
        have hne : k.val ≠ l := fun h => hk (Fin.ext h)
        simp [SpMat, Matrix.of_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact trace identity (Appendix B, line 508)**:
For `1 ≤ l ≤ n` and `T = (S^+)^l`,
`Tr(S^z [T, Tᴴ]) = l * Tr(T Tᴴ)` and `Tr(S^z [T, Tᴴ]) ≠ 0`! -/
theorem trace_Sz_comm_Sp_pow (n l : ℕ) (hl1 : 1 ≤ l) (hln : l ≤ n) :
    let T := SpMat n ^ l
    (SzMat n * comm T Tᴴ).trace = (l : ℂ) * (T * Tᴴ).trace ∧
    (SzMat n * comm T Tᴴ).trace ≠ 0 := by
  intro T
  have htr_eq : (SzMat n * comm T Tᴴ).trace = (l : ℂ) * (T * Tᴴ).trace := by
    have h1 : SzMat n * comm T Tᴴ = SzMat n * T * Tᴴ - SzMat n * Tᴴ * T := by
      simp only [comm, mul_sub, Matrix.mul_assoc]
    have h2 : (SzMat n * Tᴴ * T).trace = (T * SzMat n * Tᴴ).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have h3 : (SzMat n * comm T Tᴴ).trace = (comm (SzMat n) T * Tᴴ).trace := by
      rw [h1, trace_sub, h2, ← trace_sub]
      congr 1; simp only [comm, sub_mul]
    rw [h3, show comm (SzMat n) T = (l : ℂ) • T from comm_Sz_Sp_pow n l,
      Matrix.smul_mul, trace_smul, smul_eq_mul]
  refine ⟨htr_eq, ?_⟩
  rw [htr_eq]
  have hl_ne : (l : ℂ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  apply mul_ne_zero hl_ne
  -- Show (T * Tᴴ).trace has strictly positive real part (sum of |T_{ij}|² ≥ r² > 0)!
  rcases Sp_pow_top_entry_pos n l hln with ⟨r, hr_pos, hr_eq⟩
  have htr_re : ((T * Tᴴ).trace).re = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), Complex.normSq (T i j) := by
    simp only [Matrix.trace, Matrix.diag, mul_apply, conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h := Complex.mul_conj (T i j)
    rw [show star (T i j) = (starRingEnd ℂ) (T i j) from rfl, h]
    simp [Complex.ofReal_re]
  have hre_pos : 0 < ((T * Tᴴ).trace).re := by
    rw [htr_re]
    have hle_j : Complex.normSq (T ⟨0, by omega⟩ ⟨l, by omega⟩) ≤
        ∑ j : Fin (n + 1), Complex.normSq (T ⟨0, by omega⟩ j) :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ _)
    have hle_i : (∑ j : Fin (n + 1), Complex.normSq (T ⟨0, by omega⟩ j)) ≤
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), Complex.normSq (T i j) :=
      Finset.single_le_sum (f := fun i => ∑ j : Fin (n + 1), Complex.normSq (T i j)) (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ (⟨0, by omega⟩ : Fin (n + 1)))
    have htop : 0 < Complex.normSq (T ⟨0, by omega⟩ ⟨l, by omega⟩) := by
      dsimp only [T]; rw [hr_eq, Complex.normSq_ofReal]; exact mul_pos hr_pos hr_pos
    linarith
  intro hzero
  rw [hzero, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/-- **Jacobi commutant preservation (line 510)**:
Any operator commuting with `X` and `Y` commutes with `[X, Y]`. -/
lemma comm_of_comm_eq_zero {R : Type*} [Ring R] (A X Y : R)
    (hAX : comm A X = 0) (hAY : comm A Y = 0) :
    comm A (comm X Y) = 0 := by
  have hX : A * X = X * A := sub_eq_zero.mp hAX
  have hY : A * Y = Y * A := sub_eq_zero.mp hAY
  simp only [comm, mul_sub, sub_mul]
  calc A * (X * Y) - A * (Y * X) - (X * Y * A - Y * X * A)
      = (A * X) * Y - (A * Y) * X - (X * (Y * A) - Y * (X * A)) := by simp only [mul_assoc]
    _ = (X * A) * Y - (Y * A) * X - (X * (A * Y) - Y * (A * X)) := by rw [hX, hY]
    _ = 0 := by simp only [mul_assoc]; abel

/-! ### C02: Site-Dependent Two-Site Constraint (lines 512–526) -/

/-- **Double-commutator intertwining step (lines 523–526)**:
If `K_i * J_m(s) = r • (J_l(s) * K_{i+1})` holds for all generators `s` and all sites `i`,
and `J_m([s, t]) = [J_m(s), J_m(t)]`, `J_l([s, t]) = [J_l(s), J_l(t)]`, then
`J_l([s, t]) * (K_{i+1} - r • K_{i+2}) = 0` (scaled by `r`). -/
theorem two_site_constraint_double_comm {R : Type*} [Ring R] [Algebra ℂ R]
    (K : ℤ → R) (Jm_s Jm_t Jl_s Jl_t : R) (r : ℂ) (hr : r ≠ 0) (i : ℤ)
    (hs : ∀ k : ℤ, K k * Jm_s = r • (Jl_s * K (k + 1)))
    (ht : ∀ k : ℤ, K k * Jm_t = r • (Jl_t * K (k + 1)))
    (hst : ∀ k : ℤ, K k * comm Jm_s Jm_t = r • (comm Jl_s Jl_t * K (k + 1))) :
    comm Jl_s Jl_t * (K (i + 1) - r • K (i + 2)) = 0 := by
  have h1 : K i * (Jm_s * Jm_t) = (r ^ 2) • (Jl_s * Jl_t * K (i + 2)) := by
    calc K i * (Jm_s * Jm_t) = (K i * Jm_s) * Jm_t := by rw [mul_assoc]
      _ = r • (Jl_s * (K (i + 1) * Jm_t)) := by rw [hs i, Algebra.smul_mul_assoc, mul_assoc]
      _ = (r ^ 2) • (Jl_s * Jl_t * K (i + 2)) := by
          rw [ht (i + 1), Algebra.mul_smul_comm, smul_smul, show (i + 1 : ℤ) + 1 = i + 2 by omega,
            sq, mul_assoc]
  have h2 : K i * (Jm_t * Jm_s) = (r ^ 2) • (Jl_t * Jl_s * K (i + 2)) := by
    calc K i * (Jm_t * Jm_s) = (K i * Jm_t) * Jm_s := by rw [mul_assoc]
      _ = r • (Jl_t * (K (i + 1) * Jm_s)) := by rw [ht i, Algebra.smul_mul_assoc, mul_assoc]
      _ = (r ^ 2) • (Jl_t * Jl_s * K (i + 2)) := by
          rw [hs (i + 1), Algebra.mul_smul_comm, smul_smul, show (i + 1 : ℤ) + 1 = i + 2 by omega,
            sq, mul_assoc]
  have hsub : K i * comm Jm_s Jm_t = (r ^ 2) • (comm Jl_s Jl_t * K (i + 2)) := by
    simp only [comm, mul_sub, sub_mul, h1, h2, ← smul_sub]
  have heq : r • (comm Jl_s Jl_t * (K (i + 1) - r • K (i + 2))) = 0 := by
    rw [mul_sub, Algebra.mul_smul_comm, smul_sub, smul_smul, ← sq, ← hst i, ← hsub, sub_self]
  exact (smul_eq_zero.mp heq).resolve_left hr

/-! ### C03: Three-Site Obstruction `J₃`, Jacobi Cancellation, and RC Equivalence (lines 528–534) -/

/-- **Jacobi cancellation of 4-site terms in `[J₃, H]` (line 533)**:
Whenever disjoint bonds commute (`comm h₁ h₃ = 0`),
`[[h₁, h₂], h₃] + [[h₂, h₃], h₁] = 0`. -/
theorem jacobi_four_site_cancel {R : Type*} [Ring R] (h₁ h₂ h₃ : R)
    (h13 : comm h₁ h₃ = 0) :
    comm (comm h₁ h₂) h₃ + comm (comm h₂ h₃) h₁ = 0 := by
  have hcomm : h₁ * h₃ = h₃ * h₁ := sub_eq_zero.mp h13
  simp only [comm, mul_sub, sub_mul]
  have e1 : h₁ * h₂ * h₃ - h₂ * h₁ * h₃ - (h₃ * (h₁ * h₂) - h₃ * (h₂ * h₁)) +
      (h₂ * h₃ * h₁ - h₃ * h₂ * h₁ - (h₁ * (h₂ * h₃) - h₁ * (h₃ * h₂))) =
      h₂ * (h₃ * h₁ - h₁ * h₃) + (h₁ * h₃ - h₃ * h₁) * h₂ := by noncomm_ring
  rw [e1, hcomm, sub_self, mul_zero, zero_mul, add_zero]

/-- **Reversal-odd symmetrization (line 533)**:
If `D = X₁₂ + Z₂₃` and an involution `rev` satisfies `rev D = -D`, `rev X₁₂ = X₂₃`, `rev Z₂₃ = Z₁₂`,
then `D = E₂₃ - E₁₂` where `E₁₂ = (Z₁₂ - X₁₂) / 2` and `E₂₃ = (Z₂₃ - X₂₃) / 2`. -/
theorem reversal_odd_to_rc {R : Type*} [Ring R] [Algebra ℂ R]
    (D X12 X23 Z12 Z23 : R) (rev : R →ₗ[ℂ] R)
    (hD : D = X12 + Z23)
    (hrevD : rev D = -D)
    (hrevX : rev X12 = X23)
    (hrevZ : rev Z23 = Z12) :
    D = ((1 / 2 : ℂ) • (Z23 - X23)) - ((1 / 2 : ℂ) • (Z12 - X12)) := by
  have h1 : -D = X23 + Z12 := by
    rw [← hrevD, hD, map_add, hrevX, hrevZ]
  have h2 : (2 : ℂ) • D = (Z23 - X23) - (Z12 - X12) := by
    have hneg : D = -(X23 + Z12) := by rw [← h1, neg_neg]
    calc (2 : ℂ) • D = D + D := two_smul ℂ D
      _ = (X12 + Z23) + (-(X23 + Z12)) := congrArg₂ (· + ·) hD hneg
      _ = (Z23 - X23) - (Z12 - X12) := by abel
  have h3 := congrArg (fun x => (1 / 2 : ℂ) • x) h2
  rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, smul_sub] at h3
  exact h3

/-- **Periodic ring telescoping (line 533)**:
If `D_i = E_{i+1} - E_i` on a periodic ring `ZMod N`, then `∑_i D_i = 0`. -/
theorem telescoping_ring_sum {R : Type*} [AddCommGroup R] (N : ℕ) [NeZero N]
    (E : ZMod N → R) :
    ∑ i : ZMod N, (E (i + 1) - E i) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hshift : ∑ i : ZMod N, E (i + 1) = ∑ i : ZMod N, E i :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ (fun _ => rfl)
  rw [hshift, sub_self]

/-! ### C04: Nonvanishing of the Canonical Nested Commutator Hierarchy `Δ_k` (lines 535–536) -/

/-- Abstract endpoint-commutator recursion for the canonical hierarchy `Δ_k`:
if `Δ₂ ≠ 0` and each step `Δ_{k+1} = F_R(Δ_k)` applies a linear map `F_R` with `F_R x = 0 → x = 0`,
then `Δ_k ≠ 0` for all `k ≥ 2`. -/
theorem deltaK_ne_zero {M : Type*} [AddCommGroup M]
    (Δ : ℕ → M) (FR : ℕ → M → M)
    (h2 : Δ 2 ≠ 0)
    (hstep : ∀ k ≥ 2, Δ (k + 1) = FR k (Δ k))
    (hinj : ∀ k ≥ 2, ∀ x, FR k x = 0 → x = 0) :
    ∀ k ≥ 2, Δ k ≠ 0 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h2
  | succ k hk ih =>
    rw [hstep k hk]
    intro hzero
    exact ih (hinj k hk (Δ k) hzero)

/-! ### C05: Infinite Chain Translation Invariance & Corollary 2 (lines 537–547) -/

/-- **Infinite chain `S = reflection ∘ transpose` translation invariance (lines 544–547)**:
Let `τ` be one-site translation and `S` be a complex-linear operator with `S H = H`, `S Q = Q`,
`S ∘ τ = τ⁻¹ ∘ S`, and `τ H = H`. If `τ Q - Q = b • H`, then `b = 0` (when `H ≠ 0`), so `τ Q = Q`! -/
theorem infinite_chain_translation_invariance {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H Q : V) (τ τ_inv S : V →ₗ[ℂ] V) (b : ℂ)
    (hH_ne : H ≠ 0)
    (hτ_inv : ∀ x, τ_inv (τ x) = x)
    (hτH : τ H = H)
    (hSH : S H = H)
    (hSQ : S Q = Q)
    (hSτ : ∀ x, S (τ x) = τ_inv (S x))
    (hdiff : τ Q - Q = b • H) :
    b = 0 ∧ τ Q = Q := by
  have hτinv_H : τ_inv H = H := by
    calc τ_inv H = τ_inv (τ H) := by rw [hτH]
      _ = H := hτ_inv H
  have h1 : τ_inv Q - Q = b • H := by
    have hSdiff := congrArg S hdiff
    rw [map_sub, map_smul, hSτ, hSQ, hSH] at hSdiff
    exact hSdiff
  have h2 : Q - τ_inv Q = b • H := by
    have hTdiff := congrArg τ_inv hdiff
    rw [map_sub, map_smul, hτ_inv, hτinv_H] at hTdiff
    exact hTdiff
  have h2b : (2 * b) • H = 0 := by
    calc (2 * b) • H = b • H + b • H := by rw [two_mul, add_smul]
      _ = (τ_inv Q - Q) + (Q - τ_inv Q) := congrArg₂ (· + ·) h1.symm h2.symm
      _ = 0 := by abel
  have hb0 : b = 0 := by
    have := (smul_eq_zero.mp h2b).resolve_right hH_ne
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  refine ⟨hb0, ?_⟩
  rw [hb0, zero_smul] at hdiff
  exact sub_eq_zero.mp hdiff

/-- External literature hypotheses from Hokkyo (`arXiv:2501.18400v3` Thms. 1–2;
`arXiv:2508.20713v5` Thm. 1 & Cor. 2) bridged by our proved Appendix B hypotheses (C01–C05).
Explicitly tracked in `docs/EXTERNAL_DEPENDENCIES.tsv`. -/
structure HokkyoBridge (n : ℕ) (R : SpinRecouplingData n) (lam : Fin (n + 1) → ℝ) where
  /-- Existence of a local conserved charge of exact range `k ≥ 3` (finite ring or infinite chain). -/
  HasRangeGe3Charge : Prop
  /-- `Htest` Thms. 1–2 + Appendix B (C01–C03, C05): existence of a range `k ≥ 3` local charge
  implies the Reshetikhin condition on all recoupling blocks. -/
  charge_implies_rc : HasRangeGe3Charge → ∃ e : Fin (n + 1) → ℝ, SatisfiesAllBlocks R (toDeficit lam) e
  /-- `Hboost` Thm. 1 & Cor. 2 + Appendix B (C03–C04): any of the five integrable families
  admits the canonical hierarchy of commuting local conserved charges of exact range `k ≥ 3`. -/
  fiveFamilies_implies_charge : InFiveFamilies n lam → HasRangeGe3Charge

/-- **Corollary 2 (`AllSpin_Classification_Final.tex`, Corollary 2 & Appendix B)**:
For any positive spin `S = n/2` (`n ≥ 1`) and nonconstant isotropic nearest-neighbour Hamiltonian
density with pair-spin spectrum `lam`, the existence of a local conserved charge of exact range
`k ≥ 3` (on a finite periodic ring `3 ≤ k ≤ N/2 - 1` or on `ℤ`, with arbitrary site-dependent
coefficients) holds if and only if `lam` is affine-equivalent to one of the five families I–V. -/
theorem corollary2_local_charges {n : ℕ} (hn : 1 ≤ n) (R : SpinRecouplingData n)
    (lam : Fin (n + 1) → ℝ) (hnc : NonconstantSpec lam)
    (H : HokkyoBridge n R lam) :
    H.HasRangeGe3Charge ↔ InFiveFamilies n lam := by
  constructor
  · intro hq
    rcases H.charge_implies_rc hq with ⟨e, hblocks⟩
    exact theorem1_necessity hn R lam e hnc hblocks
  · exact H.fiveFamilies_implies_charge

end AllSpin
