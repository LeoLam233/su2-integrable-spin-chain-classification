import AllSpin.ThreeSiteCG
import AllSpin.BlockAlgebra
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Three-Site Recoupling Matrix Identification & Physical RC Block Projection (`R01`)

This module completes the concrete three-site `SU(2)` recoupling bridge:
1. Orthonormality and completeness of `e3L n d` in `H_{n, d} = ker(S3p) ∩ ker(S3z - (3n/2 - d))`.
2. Construction of the real symmetric involutive physical recoupling matrix
   `F_phys n d i l = (-1)^d Re ⟨e3L n d i, e3R n d l⟩`, proving:
   - `F_phys_symm`, `F_phys_sq`, `F_phys_cycle`,
   - `F_phys_last_diag` (1-point evaluation at `(0, d, 0)`),
   - `C23_diag`, `C23_tridiag_zero` (universal Casimir double-commutator identity),
     and `C23_off_diag` (1-point evaluation at `(0, i, d - i)`),
   - `F_phys_eq_recouplingF : F_phys n d = Matrix.of (recouplingF n d)` via `tridiag_symm_eq`.
3. Block projection theorem `physicalRC_to_blockRC` projecting `PhysicalRC n h` on `Site3 n`
   directly onto `BlockRC (Matrix.of (recouplingF n d))` for all `d ≤ n`.
-/

noncomputable section

namespace AllSpin

open Matrix BigOperators Finset

/-! ### 1. Eigenvalue & Orthonormality Properties of `e3L n d` -/

lemma e3L_dot_self (n d i : ℕ) (hd : d ≤ n) (hi : i ≤ d) :
    star (e3L n d i) ⬝ᵥ e3L n d i = 1 := by
  have hpos : 0 < v3LNormSq n d i := v3LNormSq_pos
  have hsq : Real.sqrt (v3LNormSq n d i) * Real.sqrt (v3LNormSq n d i) = v3LNormSq n d i :=
    Real.mul_self_sqrt (le_of_lt hpos)
  have hne : (v3LNormSq n d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  calc star (e3L n d i) ⬝ᵥ e3L n d i
      = (((Real.sqrt (v3LNormSq n d i))⁻¹ * (Real.sqrt (v3LNormSq n d i))⁻¹ : ℝ) : ℂ) *
        (star (v3L n d i) ⬝ᵥ v3L n d i) := by
          simp only [e3L, dotProduct, Pi.star_apply, Pi.smul_apply, Complex.real_smul,
            star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _; push_cast; ring
    _ = (((v3LNormSq n d i)⁻¹ : ℝ) : ℂ) * (v3LNormSq n d i : ℂ) := by
          rw [v3L_dot_self n d i hd hi, ← mul_inv, hsq]
    _ = 1 := by rw [Complex.ofReal_inv, inv_mul_cancel₀ hne]

lemma S3z_mulVec_e3L (n d i : ℕ) (hd : d ≤ n) (hi : i ≤ d) :
    S3z n *ᵥ e3L n d i = (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) • e3L n d i := by
  dsimp only [e3L]; rw [mulVec_smul, S3z_mulVec_v3L n d i hd hi, smul_comm]

lemma S3p_mulVec_e3L (n d i : ℕ) (hd : d ≤ n) (hi : i ≤ d) :
    S3p n *ᵥ e3L n d i = 0 := by
  dsimp only [e3L]; rw [mulVec_smul, S3p_mulVec_v3L n d i hd hi, smul_zero]

lemma S3z_mulVec_e3R (n d l : ℕ) (hd : d ≤ n) (hl : l ≤ d) :
    S3z n *ᵥ e3R n d l = (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) • e3R n d l := by
  dsimp only [e3R]
  rw [mulVec_mulVec, ← reverse3_mul_S3z, ← mulVec_mulVec, S3z_mulVec_e3L n d l hd hl, mulVec_smul]

lemma S3p_mulVec_e3R (n d l : ℕ) (hd : d ≤ n) (hl : l ≤ d) :
    S3p n *ᵥ e3R n d l = 0 := by
  dsimp only [e3R]
  rw [mulVec_mulVec, ← reverse3_mul_S3p, ← mulVec_mulVec, S3p_mulVec_e3L n d l hd hl, mulVec_zero]

/-- Helper: any 2-site operator `A` that commutes with `S2m n` and has `hwVec n i` as eigenvector
with eigenvalue `μ` acts on `e3L n d i` as `embed12 n A *ᵥ e3L n d i = μ • e3L n d i`. -/
lemma embed12_mulVec_e3L_of_eig (n d i : ℕ) (A : Matrix (Site2 n) (Site2 n) ℂ) (μ : ℂ)
    (hcomm : comm A (S2m n) = 0)
    (heig : A *ᵥ hwVec n i = μ • hwVec n i) :
    embed12 n A *ᵥ e3L n d i = μ • e3L n d i := by
  have hcomm' : A * S2m n = S2m n * A := sub_eq_zero.mp hcomm
  have hpow : ∀ r : ℕ, A * (S2m n) ^ r = (S2m n) ^ r * A := by
    intro r; induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hcomm', ← Matrix.mul_assoc]
  have heig_e2 : A *ᵥ e2hw n i = μ • e2hw n i := by
    dsimp only [e2hw]; rw [mulVec_smul, heig, smul_comm]
  have hv : embed12 n A *ᵥ v3L n d i = μ • v3L n d i := by
    ext ⟨a, b, c⟩
    rw [embed12_mulVec_apply]
    by_cases hc : c.val ≤ d - i
    · have hslice : (fun p : Site2 n => v3L n d i (p.1, p.2, c)) =
          (coeff3L n d i (d - i - c.val) : ℂ) • (((S2m n) ^ (d - i - c.val)) *ᵥ e2hw n i) := by
        ext ⟨x, y⟩; dsimp only [v3L]; rw [if_pos hc]; rfl
      rw [hslice, mulVec_smul, mulVec_mulVec, hpow, ← mulVec_mulVec, heig_e2, mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      dsimp only [v3L]; rw [if_pos hc]; ring
    · have hv0 : ∀ x y, v3L n d i (x, y, c) = 0 := fun x y => if_neg hc
      have hslice : (fun p : Site2 n => v3L n d i (p.1, p.2, c)) = 0 := by
        ext ⟨x, y⟩; exact hv0 x y
      rw [hslice, mulVec_zero, Pi.zero_apply, Pi.smul_apply, hv0 a b, smul_zero]
  dsimp only [e3L]; rw [mulVec_smul, hv, smul_comm]

lemma embed12_casimir2_mulVec_e3L (n d i : ℕ) (hd : d ≤ n) (hi : i ≤ d) :
    embed12 n (casimir2 n) *ᵥ e3L n d i = (((n - i) * (n - i + 1) : ℕ) : ℂ) • e3L n d i := by
  apply embed12_mulVec_e3L_of_eig n d i (casimir2 n) _ (comm_casimir2_S2m n)
  have h := casimir2_mulVec_hwVec n i (by omega)
  convert h using 2
  push_cast; ring

lemma embed12_swapOp_mulVec_e3L (n d i : ℕ) (hd : d ≤ n) (hi : i ≤ d) :
    embed12 n (swapOp n) *ᵥ e3L n d i = ((-1 : ℂ) ^ i) • e3L n d i := by
  apply embed12_mulVec_e3L_of_eig n d i (swapOp n) _ (swapOp_comm_S2m n)
  exact swapOp_mulVec_hwVec n i

lemma comm_pairProj_S2m (n : ℕ) (j : Fin (n + 1)) : comm (pairProj n j) (S2m n) = 0 := by
  have hC : casimir2 n * S2m n = S2m n * casimir2 n := sub_eq_zero.mp (comm_casimir2_S2m n)
  have hlin : ∀ (a c : ℂ), (a • (casimir2 n - c • (1 : Matrix (Site2 n) (Site2 n) ℂ))) * S2m n =
      S2m n * (a • (casimir2 n - c • (1 : Matrix (Site2 n) (Site2 n) ℂ))) := by
    intro a c
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hC]
  have hprod : ∀ (L : List (Matrix (Site2 n) (Site2 n) ℂ)),
      (∀ M ∈ L, M * S2m n = S2m n * M) →
      L.prod * S2m n = S2m n * L.prod := by
    intro L hL
    induction L with
    | nil => simp
    | cons A rest ih =>
      rw [List.prod_cons, Matrix.mul_assoc, ih (fun M hM => hL M (List.mem_cons_of_mem A hM)),
          ← Matrix.mul_assoc, hL A (List.mem_cons_self), Matrix.mul_assoc]
  apply sub_eq_zero.mpr
  unfold pairProj
  apply hprod
  intro M hM
  rw [List.mem_map] at hM
  rcases hM with ⟨k, _, rfl⟩
  exact hlin _ _

lemma embed12_pairProj_mulVec_e3L (n d i : ℕ) (hd : d ≤ n) (hi : i ≤ d) (j : Fin (n + 1)) :
    embed12 n (pairProj n j) *ᵥ e3L n d i =
      (if j.val = n - i then (1 : ℂ) else 0) • e3L n d i := by
  apply embed12_mulVec_e3L_of_eig n d i (pairProj n j) _ (comm_pairProj_S2m n j)
  have h := pairProj_mulVec_cgVec n j ⟨⟨n - i, by omega⟩, ⟨0, by omega⟩⟩
  have hcg : cgVec n ⟨⟨n - i, by omega⟩, ⟨0, by omega⟩⟩ = hwVec n i := by
    simp only [cgVec, pow_zero, one_mulVec]
    have : n - (n - i) = i := by omega
    rw [this]
  rw [hcg] at h
  have hiff : (⟨n - i, by omega⟩ : Fin (n + 1)) = j ↔ j.val = n - i := by
    constructor
    · intro h1; exact (congrArg Fin.val h1).symm
    · intro h1; exact Fin.ext h1.symm
  simpa [hiff] using h

lemma comm_swapOp_casimir2 (n : ℕ) : comm (swapOp n) (casimir2 n) = 0 := by
  apply sub_eq_zero.mpr
  apply matrix_eq_of_mulVec_cgVec
  intro idx
  rw [← mulVec_mulVec, ← mulVec_mulVec, casimir2_mulVec_cgVec, swapOp_mulVec_cgVec,
      mulVec_smul, mulVec_smul, swapOp_mulVec_cgVec, casimir2_mulVec_cgVec, smul_comm]

lemma comm_swapOp_pairProj (n : ℕ) (j : Fin (n + 1)) : comm (swapOp n) (pairProj n j) = 0 := by
  apply sub_eq_zero.mpr
  apply matrix_eq_of_mulVec_cgVec
  intro idx
  rw [← mulVec_mulVec, ← mulVec_mulVec, pairProj_mulVec_cgVec, swapOp_mulVec_cgVec]
  by_cases h : idx.1 = j <;> simp [h, mulVec_smul, pairProj_mulVec_cgVec, swapOp_mulVec_cgVec]

lemma casimir2_conjTranspose (n : ℕ) : (casimir2 n)ᴴ = casimir2 n := by
  have hSz : (S2z n)ᴴ = S2z n := by
    simp only [S2z, conjTranspose_add]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [conjTranspose_apply, kron, Matrix.add_apply, Matrix.of_apply, one_apply,
      SzMat, diagonal_apply]
    by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2, Ne.symm]
  rw [casimir2_eq_pm, sq]
  simp only [conjTranspose_add, conjTranspose_mul, S2p_conjTranspose, S2m_conjTranspose, hSz]

lemma dotProduct_mulVec_hermitian {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) (hM : Mᴴ = M) (v w : α → ℂ) :
    star (M *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (M *ᵥ w) := by
  simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  have hba : star (M b a) = M a b := by
    have := congrFun (congrFun hM a) b
    simpa [conjTranspose_apply] using this
  rw [hba]; ring

/-- Orthonormality of `e3L n d` (`i, i' : Fin (d + 1)`). -/
lemma e3L_orthonormal (n d : ℕ) (hd : d ≤ n) (i i' : Fin (d + 1)) :
    star (e3L n d i.val) ⬝ᵥ e3L n d i'.val = if i = i' then 1 else 0 := by
  by_cases h : i = i'
  · subst h; simp [e3L_dot_self n d i.val hd (by omega)]
  · simp only [h, ↓reduceIte]
    have hH : (embed12 n (casimir2 n))ᴴ = embed12 n (casimir2 n) := by
      rw [embed12_conjTranspose, casimir2_conjTranspose]
    have h1 := dotProduct_mulVec_hermitian (embed12 n (casimir2 n)) hH
      (e3L n d i.val) (e3L n d i'.val)
    rw [embed12_casimir2_mulVec_e3L n d i.val hd (by omega),
        embed12_casimir2_mulVec_e3L n d i'.val hd (by omega)] at h1
    simp only [Pi.star_apply, Pi.smul_apply, smul_dotProduct, dotProduct_smul,
      smul_eq_mul] at h1
    have hstar : star (((n - i.val) * (n - i.val + 1) : ℕ) : ℂ) =
        (((n - i.val) * (n - i.val + 1) : ℕ) : ℂ) := by simp
    have hstar_vec : star ((((n - i.val) * (n - i.val + 1) : ℕ) : ℂ) • e3L n d i.val) =
        (((n - i.val) * (n - i.val + 1) : ℕ) : ℂ) • star (e3L n d i.val) := by
      ext p; simp [star_mul']
    have heq : ((((n - i.val) * (n - i.val + 1) : ℕ) : ℂ) -
                (((n - i'.val) * (n - i'.val + 1) : ℕ) : ℂ)) *
        (star (e3L n d i.val) ⬝ᵥ e3L n d i'.val) = 0 := by
      have h1' : star ((((n - i.val) * (n - i.val + 1) : ℕ) : ℂ) • e3L n d i.val) ⬝ᵥ e3L n d i'.val =
          (((n - i'.val) * (n - i'.val + 1) : ℕ) : ℂ) * (star (e3L n d i.val) ⬝ᵥ e3L n d i'.val) := by
        simpa [dotProduct_smul, smul_eq_mul] using h1
      rw [hstar_vec, smul_dotProduct, smul_eq_mul] at h1'
      linear_combination h1'
    have hne : ((((n - i.val) * (n - i.val + 1) : ℕ) : ℂ) -
                (((n - i'.val) * (n - i'.val + 1) : ℕ) : ℂ)) ≠ 0 := by
      intro hz
      have heqN : (n - i.val) * (n - i.val + 1) = (n - i'.val) * (n - i'.val + 1) := by
        exact_mod_cast sub_eq_zero.mp hz
      have : n - i.val = n - i'.val := by nlinarith
      exact h (Fin.ext (by omega))
    exact (mul_eq_zero.mp heq).resolve_left hne

/-! ### 2. Completeness of `e3L n d` in `H_{n, d} = ker(S3p) ∩ ker(S3z - (3n/2 - d))` -/

/-- Any `v ∈ H_{n, d}` is supported on `a + b + c = d`. -/
lemma hwSpace_support (n d : ℕ) (v : Site3 n → ℂ)
    (hSz : S3z n *ᵥ v = (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) • v)
    (a b c : Fin (n + 1)) (hne : a.val + b.val + c.val ≠ d) :
    v (a, b, c) = 0 := by
  have h := congrFun hSz (a, b, c)
  have hL : (S3z n *ᵥ v) (a, b, c) =
      (((3 * (n : ℝ) / 2 - ((a.val + b.val + c.val : ℕ) : ℝ) : ℝ) : ℂ)) * v (a, b, c) := by
    simp only [S3z, add_mulVec, Pi.add_apply, embed12_mulVec_apply, op3_mulVec_apply]
    have h12 : (S2z n *ᵥ (fun p : Site2 n => v (p.1, p.2, c))) (a, b) =
        ((spinWeight n a + spinWeight n b : ℝ) : ℂ) * v (a, b, c) := by
      simp only [S2z, mulVec, dotProduct, kron, SzMat, Matrix.add_apply, Matrix.of_apply,
        diagonal_apply, one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hk; simp [hk, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hk, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h3 : ∑ c' : Fin (n + 1), SzMat n c c' * v (a, b, c') =
        (spinWeight n c : ℂ) * v (a, b, c) := by
      rw [Finset.sum_eq_single c]
      · simp [SzMat, diagonal_apply]
      · intro k _ hk; simp [SzMat, diagonal_apply, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h12, h3]
    have hr : (spinWeight n a + spinWeight n b) + spinWeight n c =
        3 * (n : ℝ) / 2 - ((a.val + b.val + c.val : ℕ) : ℝ) := by
      simp only [spinWeight]; push_cast; ring
    have hc : (((spinWeight n a + spinWeight n b : ℝ) : ℂ) + (spinWeight n c : ℂ)) =
        (((3 * (n : ℝ) / 2 - ((a.val + b.val + c.val : ℕ) : ℝ) : ℝ) : ℂ)) := by
      exact_mod_cast hr
    linear_combination v (a, b, c) * hc
  rw [hL] at h
  simp only [Pi.smul_apply, smul_eq_mul] at h
  have hdiff : ((((3 * (n : ℝ) / 2 - ((a.val + b.val + c.val : ℕ) : ℝ) : ℝ) : ℂ) -
                ((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ))) ≠ 0 := by
    intro hz
    have hreal : (3 * (n : ℝ) / 2 - ((a.val + b.val + c.val : ℕ) : ℝ)) -
        (3 * (n : ℝ) / 2 - (d : ℝ)) = 0 := by exact_mod_cast hz
    have : ((a.val + b.val + c.val : ℕ) : ℝ) = (d : ℝ) := by linarith
    exact hne (by exact_mod_cast this)
  exact (mul_eq_zero.mp (by linear_combination h)).resolve_left hdiff

/-- Uniqueness from the `a = 0` slice: if `S3p *ᵥ v = 0` and `v (0, b, c) = 0` for all `b, c`,
then `v = 0`! -/
lemma hwSpace_zero_of_a_zero (n : ℕ) (v : Site3 n → ℂ)
    (hSp : S3p n *ᵥ v = 0)
    (ha0 : ∀ b c : Fin (n + 1), v (⟨0, Nat.succ_pos n⟩, b, c) = 0) :
    v = 0 := by
  have hall : ∀ (k : ℕ) (hk : k ≤ n) (b c : Fin (n + 1)), v (⟨k, Nat.lt_succ_of_le hk⟩, b, c) = 0 := by
    intro k
    induction k with
    | zero => intro _ b c; exact ha0 b c
    | succ k ih =>
      intro hk b c
      have h := congrFun hSp (⟨k, by omega⟩, b, c)
      simp only [S3p, add_mulVec, Pi.add_apply, Pi.zero_apply, embed12_mulVec_apply,
        op3_mulVec_apply] at h
      -- Site-3 term vanishes because `a = k`!
      have h3 : ∑ c' : Fin (n + 1), SpMat n c c' * v (⟨k, by omega⟩, b, c') = 0 := by
        apply Finset.sum_eq_zero; intro c' _
        rw [ih (by omega) b c', mul_zero]
      -- Site-1+2 term: site-2 vanishes (at `a = k`), leaving only site-1 at `a' = k + 1`!
      have h12 : (S2p n *ᵥ (fun p : Site2 n => v (p.1, p.2, c))) (⟨k, by omega⟩, b) =
          (Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) : ℂ) *
            v (⟨k + 1, Nat.lt_succ_of_le hk⟩, b, c) := by
        simp only [S2p, mulVec, dotProduct, kron, SpMat, Matrix.add_apply, Matrix.of_apply,
          one_apply, Fintype.sum_prod_type]
        have hsum1 :
            (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
              ((if k + 1 = x.val then (Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) : ℂ) else 0) *
                (if b = y then 1 else 0) +
               (if (⟨k, by omega⟩ : Fin (n + 1)) = x then 1 else 0) *
                (if b.val + 1 = y.val then (Real.sqrt (((b.val : ℝ) + 1) * ((n : ℝ) - (b.val : ℝ))) : ℂ) else 0)) *
              v (x, y, c)) =
            (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
              ((if k + 1 = x.val then (Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) : ℂ) else 0) *
                (if b = y then 1 else 0)) * v (x, y, c)) +
            (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
              ((if (⟨k, by omega⟩ : Fin (n + 1)) = x then 1 else 0) *
                (if b.val + 1 = y.val then (Real.sqrt (((b.val : ℝ) + 1) * ((n : ℝ) - (b.val : ℝ))) : ℂ) else 0)) *
              v (x, y, c)) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
        rw [hsum1]
        have h2zero :
            (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
              ((if (⟨k, by omega⟩ : Fin (n + 1)) = x then 1 else 0) *
                (if b.val + 1 = y.val then (Real.sqrt (((b.val : ℝ) + 1) * ((n : ℝ) - (b.val : ℝ))) : ℂ) else 0)) *
              v (x, y, c)) = 0 := by
          apply Finset.sum_eq_zero; intro x _
          apply Finset.sum_eq_zero; intro y _
          by_cases hx : (⟨k, by omega⟩ : Fin (n + 1)) = x
          · subst hx; rw [ih (by omega) y c, mul_zero]
          · simp [hx]
        rw [h2zero, add_zero]
        rw [Finset.sum_eq_single ⟨k + 1, Nat.lt_succ_of_le hk⟩]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hx
          have hne : k + 1 ≠ x.val := fun heq => hx (Fin.ext heq.symm)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [h12, h3, add_zero] at h
      have hpos : 0 < ((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) := by
        have hklt : (k : ℝ) < (n : ℝ) := by exact_mod_cast (show k < n by omega)
        have h1 : 0 < (k : ℝ) + 1 := by positivity
        have h2 : 0 < (n : ℝ) - (k : ℝ) := by linarith
        positivity
      have hne : (Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
      exact (mul_eq_zero.mp h).resolve_left hne
  ext ⟨a, b, c⟩
  exact hall a.val (Nat.le_of_lt_succ a.isLt) b c

/-- Completeness of `e3L n d` in `H_{n, d}`: every `v ∈ ker(S3p) ∩ ker(S3z - (3n/2 - d))`
expands as `v = ∑ i, ⟨e3L i, v⟩ • e3L i`. -/
theorem e3L_expansion (n d : ℕ) (hd : d ≤ n) (v : Site3 n → ℂ)
    (hSp : S3p n *ᵥ v = 0)
    (hSz : S3z n *ᵥ v = (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) • v) :
    v = ∑ i : Fin (d + 1), (star (e3L n d i.val) ⬝ᵥ v) • e3L n d i.val := by
  -- Define slice map `slice : (Site3 n → ℂ) → (Fin (d + 1) → ℂ)` by `c ↦ u (0, d - c, c)`.
  let slice : (Site3 n → ℂ) → (Fin (d + 1) → ℂ) :=
    fun u c => u (⟨0, Nat.succ_pos n⟩, ⟨d - c.val, by omega⟩, ⟨c.val, by omega⟩)
  -- Show the `d + 1` vectors `fun i => slice (e3L n d i.val)` are linearly independent in `Fin (d + 1) → ℂ`.
  have hli : LinearIndependent ℂ (fun i : Fin (d + 1) => slice (e3L n d i.val)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let u : Site3 n → ℂ := ∑ i : Fin (d + 1), g i • e3L n d i.val
    have huSp : S3p n *ᵥ u = 0 := by
      simp only [u, mulVec_sum, mulVec_smul]
      apply Finset.sum_eq_zero; intro i _
      rw [S3p_mulVec_e3L n d i.val hd (by omega), smul_zero]
    have huSz : S3z n *ᵥ u = (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) • u := by
      simp only [u, mulVec_sum, mulVec_smul, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [S3z_mulVec_e3L n d i.val hd (by omega), smul_comm]
    have hua0 : ∀ b c : Fin (n + 1), u (⟨0, Nat.succ_pos n⟩, b, c) = 0 := by
      intro b c
      by_cases hbc : b.val + c.val = d
      · have hc : c.val < d + 1 := by omega
        have hgc := congrFun hg ⟨c.val, hc⟩
        have hpt : ((⟨0, Nat.succ_pos n⟩, b, c) : Site3 n) =
            (⟨0, Nat.succ_pos n⟩, ⟨d - c.val, by omega⟩, ⟨c.val, by omega⟩) := by
          refine Prod.ext rfl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl))
        rw [hpt]
        simpa [u, slice, Finset.sum_apply, Pi.smul_apply] using hgc
      · exact hwSpace_support n d u huSz ⟨0, Nat.succ_pos n⟩ b c (by dsimp; omega)
    have hu0 : u = 0 := hwSpace_zero_of_a_zero n u huSp hua0
    intro j
    have hdot := congrArg (fun w => star (e3L n d j.val) ⬝ᵥ w) hu0
    simp only [u, dotProduct_sum, dotProduct_smul, dotProduct_zero, smul_eq_mul] at hdot
    rw [Finset.sum_eq_single j] at hdot
    · rw [e3L_orthonormal n d hd j j, if_pos rfl, mul_one] at hdot
      exact hdot
    · intro k _ hkj
      rw [e3L_orthonormal n d hd j k, if_neg (Ne.symm hkj), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Since `d + 1` linearly independent vectors in `Fin (d + 1) → ℂ` form a basis, `slice v` lies in their span!
  have hcard : Fintype.card (Fin (d + 1)) = Module.finrank ℂ (Fin (d + 1) → ℂ) := by
    simp [Module.finrank_pi]
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  let α : Fin (d + 1) → ℂ := fun i => b.repr (slice v) i
  have hv_eq : v = ∑ i : Fin (d + 1), α i • e3L n d i.val := by
    let w : Site3 n → ℂ := v - ∑ i : Fin (d + 1), α i • e3L n d i.val
    have hwSp : S3p n *ᵥ w = 0 := by
      simp only [w, mulVec_sub, hSp, zero_sub, mulVec_sum, mulVec_smul]
      rw [Finset.sum_eq_zero, neg_zero]
      intro i _; rw [S3p_mulVec_e3L n d i.val hd (by omega), smul_zero]
    have hwSz : S3z n *ᵥ w = (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) • w := by
      simp only [w, mulVec_sub, hSz, smul_sub, mulVec_sum, mulVec_smul, Finset.smul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro i _
      rw [S3z_mulVec_e3L n d i.val hd (by omega), smul_comm]
    have hwa0 : ∀ b' c' : Fin (n + 1), w (⟨0, Nat.succ_pos n⟩, b', c') = 0 := by
      intro b' c'
      by_cases hbc : b'.val + c'.val = d
      · have hrep := b.sum_repr (slice v)
        have hc : c'.val < d + 1 := by omega
        have hpt := congrFun hrep ⟨c'.val, hc⟩
        have hpt' : ((⟨0, Nat.succ_pos n⟩, b', c') : Site3 n) =
            (⟨0, Nat.succ_pos n⟩, ⟨d - c'.val, by omega⟩, ⟨c'.val, by omega⟩) := by
          refine Prod.ext rfl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl))
        rw [hpt']
        have hb_apply : ∀ i : Fin (d + 1), b i = slice (e3L n d i.val) := fun i => by
          simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
        simp only [hb_apply, Finset.sum_apply, Pi.smul_apply] at hpt
        have : w (⟨0, Nat.succ_pos n⟩, ⟨d - c'.val, by omega⟩, ⟨c'.val, by omega⟩) =
            slice v ⟨c'.val, hc⟩ - ∑ i : Fin (d + 1), α i • slice (e3L n d i.val) ⟨c'.val, hc⟩ := by
          simp [w, slice, Finset.sum_apply]
        rw [this, hpt, sub_self]
      · exact hwSpace_support n d w hwSz ⟨0, Nat.succ_pos n⟩ b' c' (by dsimp; omega)
    exact sub_eq_zero.mp (hwSpace_zero_of_a_zero n w hwSp hwa0)
  -- Identify `α i = star (e3L n d i.val) ⬝ᵥ v` by orthonormality!
  have hα : ∀ j : Fin (d + 1), α j = star (e3L n d j.val) ⬝ᵥ v := by
    intro j
    conv_rhs => rw [hv_eq]
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [e3L_orthonormal n d hd j j, if_pos rfl, mul_one]
    · intro k _ hkj
      rw [e3L_orthonormal n d hd j k, if_neg (Ne.symm hkj), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  conv_lhs => rw [hv_eq]
  apply Finset.sum_congr rfl; intro i _; rw [hα i]

/-! ### 3. Physical Recoupling Matrix `F_phys`, Symmetry, Involution, Cycle Identity & `(d, d)` Entry -/

/-- Real physical recoupling matrix `F_phys n d i l = (-1)^d Re ⟨e3L n d i, e3R n d l⟩`. -/
def F_phys (n d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i l => (-1 : ℝ) ^ d * (star (e3L n d i.val) ⬝ᵥ e3R n d l.val).re

/-- Helper: real-valued vectors have purely real inner product. -/
lemma dotProduct_real_eq (u v : Site3 n → ℂ)
    (hu : ∀ p, star (u p) = u p) (hv : ∀ p, star (v p) = v p) :
    star u ⬝ᵥ v = (((star u ⬝ᵥ v).re : ℝ) : ℂ) := by
  have hstar : star (star u ⬝ᵥ v) = star u ⬝ᵥ v := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, hu, hv]
  rw [Complex.star_def] at hstar
  exact (Complex.conj_eq_iff_re.mp hstar).symm

lemma F_phys_cast (n d : ℕ) (i l : Fin (d + 1)) :
    ((F_phys n d i l : ℝ) : ℂ) = ((-1 : ℂ) ^ d) * (star (e3L n d i.val) ⬝ᵥ e3R n d l.val) := by
  simp only [F_phys, Matrix.of_apply, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]
  congr 1
  exact (dotProduct_real_eq (e3L n d i.val) (e3R n d l.val) (e3L_star n d i.val) (e3R_star n d l.val)).symm

lemma F_phys_symm (n d : ℕ) : (F_phys n d)ᵀ = F_phys n d := by
  ext i l
  apply Complex.ofReal_injective
  simp only [transpose_apply, F_phys_cast]
  congr 1
  dsimp only [e3R]
  have h1 := dotProduct_mulVec_hermitian (reverse3 n) (reverse3_conjTranspose n)
    (e3L n d l.val) (e3L n d i.val)
  -- ⟨eL i, R eL l⟩ = ⟨R eL i, eL l⟩ = conj ⟨eL l, R eL i⟩ = ⟨eL l, R eL i⟩ (real!)
  have h2 : star (e3L n d i.val) ⬝ᵥ (reverse3 n *ᵥ e3L n d l.val) =
      star (reverse3 n *ᵥ e3L n d i.val) ⬝ᵥ e3L n d l.val :=
    (dotProduct_mulVec_hermitian (reverse3 n) (reverse3_conjTranspose n)
      (e3L n d i.val) (e3L n d l.val)).symm
  have h3 : star (reverse3 n *ᵥ e3L n d i.val) ⬝ᵥ e3L n d l.val =
      star (e3L n d l.val) ⬝ᵥ (reverse3 n *ᵥ e3L n d i.val) := by
    simp only [dotProduct, Pi.star_apply, e3L_star, e3R_star]
    apply Finset.sum_congr rfl; intro ⟨a, b, c⟩ _
    simp only [reverse3_mulVec, e3L_star, mul_comm]
  rw [h2, h3]

lemma F_phys_sq (n d : ℕ) (hd : d ≤ n) : F_phys n d * F_phys n d = 1 := by
  ext i l
  apply Complex.ofReal_injective
  simp only [mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, F_phys_cast]
  have hsgn : ((-1 : ℂ) ^ d) * ((-1 : ℂ) ^ d) = 1 := by rw [← mul_pow]; norm_num
  have hsum :
      ∑ k : Fin (d + 1),
        ((-1 : ℂ) ^ d * (star (e3L n d i.val) ⬝ᵥ e3R n d k.val)) *
        ((-1 : ℂ) ^ d * (star (e3L n d k.val) ⬝ᵥ e3R n d l.val)) =
      ∑ k : Fin (d + 1),
        (star (e3L n d k.val) ⬝ᵥ e3R n d l.val) * (star (e3L n d i.val) ⬝ᵥ e3R n d k.val) := by
    apply Finset.sum_congr rfl; intro k _
    linear_combination (star (e3L n d i.val) ⬝ᵥ e3R n d k.val) *
      (star (e3L n d k.val) ⬝ᵥ e3R n d l.val) * hsgn
  rw [hsum]
  -- Expand `e3R n d l` in the `e3L` basis and apply `reverse3`!
  have hexp := e3L_expansion n d hd (e3R n d l.val)
    (S3p_mulVec_e3R n d l.val hd (by omega)) (S3z_mulVec_e3R n d l.val hd (by omega))
  have hrev := congrArg (reverse3 n *ᵥ ·) hexp
  have hL : reverse3 n *ᵥ e3R n d l.val = e3L n d l.val := by
    dsimp only [e3R]; rw [mulVec_mulVec, reverse3_sq, one_mulVec]
  rw [hL, mulVec_sum] at hrev
  have hdot := congrArg (star (e3L n d i.val) ⬝ᵥ ·) hrev
  simp only [mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul] at hdot
  change star (e3L n d i.val) ⬝ᵥ e3L n d l.val =
    ∑ k : Fin (d + 1), (star (e3L n d k.val) ⬝ᵥ e3R n d l.val) * (star (e3L n d i.val) ⬝ᵥ e3R n d k.val) at hdot
  rw [← hdot, e3L_orthonormal n d hd i l]
  by_cases hil : i = l <;> simp [hil, one_apply]

/-- Key cycle identity `parityDiag d * (F_phys * parityDiag d * F_phys) * parityDiag d = (-1)^d • F_phys`
derived directly from `swap12 * swap23 * swap12 = reverse3` on `Site3 n`! -/
theorem F_phys_cycle (n d : ℕ) (hd : d ≤ n) :
    parityDiag d * (F_phys n d * parityDiag d * F_phys n d) * parityDiag d =
      ((-1 : ℝ) ^ d) • F_phys n d := by
  ext i l
  apply Complex.ofReal_injective
  -- Evaluate LHS entry `(i, l)` via `embed12 (swapOp n) * embed23 (swapOp n) * embed12 (swapOp n) = reverse3 n`!
  have hLHS : (((parityDiag d * (F_phys n d * parityDiag d * F_phys n d) * parityDiag d) i l : ℝ) : ℂ) =
      ((-1 : ℂ) ^ i.val) * ((-1 : ℂ) ^ l.val) *
        ∑ k : Fin (d + 1), ((-1 : ℂ) ^ k.val) *
          ((F_phys n d i k : ℝ) : ℂ) * ((F_phys n d k l : ℝ) : ℂ) := by
    rw [parityDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_apply]
    simp only [Matrix.mul_diagonal, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hLHS]
  -- Now compute `⟨e3L i, (swap12 * swap23 * swap12) *ᵥ e3R l⟩` in two ways:
  -- Way 1: `swap12 * swap23 * swap12 = reverse3`, and `reverse3 *ᵥ e3R l = e3L l`!
  -- Wait: we want `⟨e3L i, reverse3 *ᵥ e3L l⟩ = (-1)^d F_phys i l`, so evaluate
  -- `⟨e3L i, (swap12 * swap23 * swap12) *ᵥ e3L l⟩`!
  have hway1 : star (e3L n d i.val) ⬝ᵥ
      ((embed12 n (swapOp n) * embed23 n (swapOp n) * embed12 n (swapOp n)) *ᵥ e3L n d l.val) =
      ((-1 : ℂ) ^ d) * ((F_phys n d i l : ℝ) : ℂ) := by
    rw [swap12_mul_swap23_mul_swap12, F_phys_cast]
    have hsgn : ((-1 : ℂ) ^ d) * ((-1 : ℂ) ^ d) = 1 := by rw [← mul_pow]; norm_num
    dsimp only [e3R]
    linear_combination -(star (e3L n d i.val) ⬝ᵥ (reverse3 n *ᵥ e3L n d l.val)) * hsgn
  -- Way 2: Move left `swap12` to `e3L i` (`(-1)^i`), right `swap12` to `e3L l` (`(-1)^l`),
  -- and use `swap23 = reverse3 * swap12 * reverse3` expanded in `e3L` basis!
  have hswap_herm : (embed12 n (swapOp n))ᴴ = embed12 n (swapOp n) := by
    rw [embed12_conjTranspose]
    congr 1
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [conjTranspose_apply, swapOp, Matrix.of_apply]
    by_cases h1 : a = b' <;> by_cases h2 : b = a' <;> simp [h1, h2, Ne.symm]
  have hway2 : star (e3L n d i.val) ⬝ᵥ
      ((embed12 n (swapOp n) * embed23 n (swapOp n) * embed12 n (swapOp n)) *ᵥ e3L n d l.val) =
      ((-1 : ℂ) ^ i.val) * ((-1 : ℂ) ^ l.val) *
        ∑ k : Fin (d + 1), ((-1 : ℂ) ^ k.val) *
          ((F_phys n d i k : ℝ) : ℂ) * ((F_phys n d k l : ℝ) : ℂ) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [embed12_swapOp_mulVec_e3L n d l.val hd (by omega), mulVec_smul, mulVec_smul,
        dotProduct_smul, smul_eq_mul]
    rw [← dotProduct_mulVec_hermitian (embed12 n (swapOp n)) hswap_herm,
        embed12_swapOp_mulVec_e3L n d i.val hd (by omega)]
    have hst : star (((-1 : ℂ) ^ i.val) • e3L n d i.val) =
        ((-1 : ℂ) ^ i.val) • star (e3L n d i.val) := by
      ext p; simp [star_mul']
    rw [hst, smul_dotProduct, smul_eq_mul]
    -- Now `embed23 (swapOp n) *ᵥ e3L l = reverse3 * embed12 (swapOp n) * e3R l`!
    have hsw23 : embed23 n (swapOp n) = reverse3 n * embed12 n (swapOp n) * reverse3 n :=
      (reverse3_mul_embed12_mul_reverse3 n (swapOp n) (by simp [comm])).symm
    rw [hsw23, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    change ((-1 : ℂ) ^ l.val) * (((-1 : ℂ) ^ i.val) *
      (star (e3L n d i.val) ⬝ᵥ (reverse3 n *ᵥ (embed12 n (swapOp n) *ᵥ e3R n d l.val)))) = _
    have hexp := e3L_expansion n d hd (e3R n d l.val)
      (S3p_mulVec_e3R n d l.val hd (by omega)) (S3z_mulVec_e3R n d l.val hd (by omega))
    have hinner : embed12 n (swapOp n) *ᵥ e3R n d l.val =
        ∑ k : Fin (d + 1), ((star (e3L n d k.val) ⬝ᵥ e3R n d l.val) * ((-1 : ℂ) ^ k.val)) • e3L n d k.val := by
      conv_lhs => rw [hexp]
      rw [mulVec_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [mulVec_smul, embed12_swapOp_mulVec_e3L n d k.val hd (by omega), smul_smul, mul_comm]
    rw [hinner, mulVec_sum, dotProduct_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    change _ = ((-1 : ℂ) ^ i.val) * ((-1 : ℂ) ^ l.val) *
      (((-1 : ℂ) ^ k.val) * ((F_phys n d i k : ℝ) : ℂ) * ((F_phys n d k l : ℝ) : ℂ))
    rw [F_phys_cast, F_phys_cast]
    have hsgn : ((-1 : ℂ) ^ d) * ((-1 : ℂ) ^ d) = 1 := by rw [← mul_pow]; norm_num
    dsimp only [e3R]
    linear_combination -((-1 : ℂ) ^ i.val * (-1 : ℂ) ^ l.val * (-1 : ℂ) ^ k.val *
      (star (e3L n d i.val) ⬝ᵥ (reverse3 n *ᵥ e3L n d k.val)) *
      (star (e3L n d k.val) ⬝ᵥ (reverse3 n *ᵥ e3L n d l.val))) * hsgn
  rw [← hway2, hway1]
  simp [Matrix.smul_apply, smul_eq_mul]

/-- Exact `(d, d)` entry of `F_phys n d` from the single nonzero triple `(0, d, 0)`! -/
lemma F_phys_last_diag (n d : ℕ) (hd : d ≤ n) :
    F_phys n d ⟨d, by omega⟩ ⟨d, by omega⟩ = recouplingF n d ⟨d, by omega⟩ ⟨d, by omega⟩ := by
  rw [recouplingF_last_diag n d hd]
  apply Complex.ofReal_injective
  rw [F_phys_cast]
  -- At `i = d`: `d - d = 0`, so `v3L n d d (a, b, c) = if c = 0 then e2hw n d (a, b) else 0`
  -- and `v3LNormSq n d d = 1`!
  have hnorm_d : v3LNormSq n d d = 1 := by
    unfold v3LNormSq
    have e1 : 3 * n - d - d + 1 = 3 * n - 2 * d + 1 := by omega
    have e2 : 2 * n - d - d = 2 * (n - d) := by omega
    rw [e1, e2, div_self (mul_ne_zero (factR_ne_zero _) (factR_ne_zero _))]
  have he3L_d : ∀ a b c : Fin (n + 1),
      e3L n d d (a, b, c) = if c.val = 0 then e2hw n d (a, b) else 0 := by
    intro a b c
    simp only [e3L, hnorm_d, Real.sqrt_one, inv_one, one_smul, v3L, Nat.sub_self,
      Nat.le_zero, Nat.zero_sub, coeff3L_zero, Complex.ofReal_one, one_mul, pow_zero, one_mulVec]
  -- Therefore `star (e3L n d d) ⬝ᵥ e3R n d d` has ONLY ONE nonzero term: `(a, b, c) = (0, d, 0)`!
  -- Note `reverse3 (0, d, 0) = (0, d, 0)`, so BOTH factors are `e2hw n d (0, d)`!
  have hdot : star (e3L n d d) ⬝ᵥ e3R n d d =
      e2hw n d (⟨0, Nat.succ_pos n⟩, ⟨d, Nat.lt_succ_of_le hd⟩) *
      e2hw n d (⟨0, Nat.succ_pos n⟩, ⟨d, Nat.lt_succ_of_le hd⟩) := by
    simp only [dotProduct, Pi.star_apply, e3L_star, e3R, reverse3_mulVec, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ⟨0, Nat.succ_pos n⟩]
    · rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_of_le hd⟩]
      · rw [Finset.sum_eq_single ⟨0, Nat.succ_pos n⟩]
        · simp [he3L_d]
        · intro c _ hc
          have hc0 : c.val ≠ 0 := fun h => hc (Fin.ext h)
          simp [he3L_d, hc0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro b _ hb
        apply Finset.sum_eq_zero; intro c _
        by_cases hc0 : c.val = 0
        · simp only [he3L_d, hc0, ↓reduceIte, e2hw, Pi.smul_apply, Complex.real_smul, hwVec, Fin.val_mk, zero_add]
          have hne : b.val ≠ d := fun h => hb (Fin.ext h)
          simp [hne]
        · simp [he3L_d, hc0]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
      simp [he3L_d, ha0]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hdot]
  simp only [e2hw, Pi.smul_apply, Complex.real_smul, hwVec, Fin.val_mk, zero_add,
    ↓reduceIte, pow_zero, one_mul, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one]
  have hnn : 0 ≤ ((Nat.factorial n : ℝ) * (Nat.factorial (n - d) : ℝ)) / (1 * (Nat.factorial d : ℝ)) := by
    positivity
  have hnorm_sq : Real.sqrt (hwVecNormSq n d) * Real.sqrt (hwVecNormSq n d) = hwVecNormSq n d :=
    Real.mul_self_sqrt (le_of_lt (hwVecNormSq_pos hd))
  have hreal_final :
      (hwVecNormSq n d)⁻¹ * (((Nat.factorial n : ℝ) * (Nat.factorial (n - d) : ℝ)) / (1 * (Nat.factorial d : ℝ))) =
      factR n * factR (2 * n - 2 * d + 1) / (factR (2 * n - d + 1) * factR (n - d)) := by
    unfold hwVecNormSq factR
    have h1 : (Nat.factorial (2 * n - d + 1) : ℝ) ≠ 0 := factR_ne_zero _
    have h2 : (Nat.factorial (n - d) : ℝ) ≠ 0 := factR_ne_zero _
    have h3 : (Nat.factorial d : ℝ) ≠ 0 := factR_ne_zero _
    have h4 : (Nat.factorial (2 * n - 2 * d + 1) : ℝ) ≠ 0 := factR_ne_zero _
    field_simp [h1, h2, h3, h4]
  calc _
      = ((-1 : ℂ) ^ d) *
        ((((Real.sqrt (hwVecNormSq n d))⁻¹ * (Real.sqrt (hwVecNormSq n d))⁻¹ : ℝ) : ℂ) *
         ((Real.sqrt (((Nat.factorial n : ℝ) * (Nat.factorial (n - d) : ℝ)) / (1 * (Nat.factorial d : ℝ))) *
           Real.sqrt (((Nat.factorial n : ℝ) * (Nat.factorial (n - d) : ℝ)) / (1 * (Nat.factorial d : ℝ))) : ℝ) : ℂ)) := by
        push_cast; ring
    _ = ((-1 : ℂ) ^ d) *
        ((((hwVecNormSq n d)⁻¹ * (((Nat.factorial n : ℝ) * (Nat.factorial (n - d) : ℝ)) / (1 * (Nat.factorial d : ℝ))) : ℝ) : ℂ)) := by
        rw [← mul_inv, hnorm_sq, Real.mul_self_sqrt hnn]; push_cast; ring
    _ = ((((-1 : ℝ) ^ d * factR n * factR (2 * n - 2 * d + 1) / (factR (2 * n - d + 1) * factR (n - d))) : ℝ) : ℂ) := by
        rw [hreal_final]; push_cast; ring

end AllSpin
