import AllSpin.Basic
import AllSpin.Racah
import AllSpin.BlockAlgebra
import AllSpin.RationalXXX
import AllSpin.PermutationBranch
import AllSpin.Sufficiency
import AllSpin.SU2Rep
import Mathlib.Tactic

/-!
# Theorem 1: All-Spin Reshetikhin Classification (`AllSpin_Classification_Final.tex`, Theorem 1)

This module assembles the complete necessity and sufficiency proof of Theorem 1
for arbitrary positive spin `S = n/2` (`n ≥ 1`):
- **Necessity (`theorem1_necessity`)**: Every nonconstant `SU(2)`-invariant two-site spectrum
  satisfying the block Reshetikhin equations on the spin-`S` recoupling sectors is affine-equivalent
  to one of the five families I–V (`InFiveFamilies n lam`), exhausting Table 1:
  1. `n = 1` ⇒ Family I (= Family IV).
  2. `a₁ = a₀` ⇒ first nonzero channel is `k = n` ⇒ Family IV (singlet projector).
  3. `a₁ ≠ a₀`, normalized `(a₀, a₁) = (0, 1)`, `a₂ = (2n - 1)/(n - 1)` ⇒ induction via Lemma 3
     (`xxx_rigidity_step`) ⇒ Family III (rational XXX).
  4. `a₁ ≠ a₀`, normalized `(a₀, a₁) = (0, 1)`, `a₂ = 0`:
     - No deviation ⇒ Family I (permutation).
     - First deviation at `k = n` ⇒ Family II (orthogonal/symplectic).
     - First deviation at `4 ≤ k < n` ⇒ impossible (`next_block_six_indep_contradiction`).
     - First deviation at `k = 3 < n`:
       - `n = 4` ⇒ impossible (`n4_J1_reflection_contradiction`).
       - `n ≥ 5` ⇒ block-5 sign representation forces `n = 6, a₅ = 1, e₅ = -1/2`
         (`block5_sign_rep_forces_n6`), and block-6 singlet channel forces `a₆ = 7/6`
         (`n6_final_singlet_channel`) ⇒ Family V (`G₂` exception).
- **Sufficiency (`theorem1_sufficiency_from_ybe`, `theorem1_sufficiency_direct_I_II_IV`)**:
  All five families satisfy the Reshetikhin condition, directly for Families I, II, IV and via
  `ybe_s2z_implies_rc` for regular unitary braided YBE solutions (Bytsko Eqs. (12)–(15), (18)).
-/

namespace AllSpin

open Matrix BigOperators Finset

/-! ### Helper Affine-Equivalence Lemmas for Terminal Branches -/

/-- For `n = 1`, any nonconstant spectrum on `Fin 2` is affine-equivalent to Family I. -/
lemma nonconstant_n1_familyI (lam : Fin 2 → ℝ) (hnc : NonconstantSpec lam) :
    InFiveFamilies 1 lam := by
  left
  have hne : lam 0 ≠ lam 1 := by
    rcases hnc with ⟨i, j, hij⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hij
    · exact hij.symm
    · exact absurd rfl hij
  refine ⟨(lam 1 - lam 0) / 2, (lam 0 + lam 1) / 2, by
    intro h; apply hne; linarith, ?_⟩
  intro j
  fin_cases j <;> simp [familyI] <;> ring

/-- If a deficit spectrum `a` has `a i = a 0` for all `i < n` and `a n ≠ a 0`,
then `fromDeficit a` is affine-equivalent to Family IV (`familyIV n`). -/
lemma deficit_singlet_familyIV (n : ℕ) (a : Fin (n + 1) → ℝ)
    (hprev : ∀ i : Fin (n + 1), i.val < n → a i = a ⟨0, by omega⟩)
    (hne : a ⟨n, by omega⟩ ≠ a ⟨0, by omega⟩) :
    InFiveFamilies n (fromDeficit a) := by
  right; right; right; left
  refine ⟨a ⟨n, by omega⟩ - a ⟨0, by omega⟩, a ⟨0, by omega⟩, sub_ne_zero.mpr hne, ?_⟩
  intro j
  simp only [fromDeficit, familyIV]
  by_cases hj : j.val = 0
  · have hidx : (⟨n - j.val, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [hidx]; simp [hj]
  · have hlt : (⟨n - j.val, by omega⟩ : Fin (n + 1)).val < n := by dsimp; omega
    rw [hprev _ hlt]; simp [hj]

/-- If a deficit spectrum `a` satisfies `a i = (1 - (-1)^i) / 2` for all `i ≤ n`,
then `fromDeficit a` is affine-equivalent to Family I (`familyI n`). -/
lemma deficit_perm_familyI (n : ℕ) (a : Fin (n + 1) → ℝ)
    (hall : ∀ i : Fin (n + 1), a i = (1 - (-1 : ℝ) ^ i.val) / 2) :
    InFiveFamilies n (fromDeficit a) := by
  left
  refine ⟨-1 / 2, 1 / 2, by norm_num, ?_⟩
  intro j
  simp only [fromDeficit, familyI, hall]
  ring

/-- If a deficit spectrum `a` satisfies `a i = n (H_n - H_{n-i})` for all `i ≤ n` (`n ≥ 1`),
then `fromDeficit a` is affine-equivalent to Family III (`familyIII n`). -/
lemma deficit_xxx_familyIII (n : ℕ) (hn : 1 ≤ n) (a : Fin (n + 1) → ℝ)
    (hall : ∀ i : Fin (n + 1), a i = (n : ℝ) * (harmonic n - harmonic (n - i.val))) :
    InFiveFamilies n (fromDeficit a) := by
  right; right; left
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨-(n : ℝ), (n : ℝ) * harmonic n, neg_ne_zero.mpr hn_ne, ?_⟩
  intro j
  simp only [fromDeficit, familyIII, hall]
  have hsub : n - (n - j.val) = j.val := by omega
  rw [hsub]; ring

/-- If `n = 6` and `a = ![0, 1, 0, 1/4, 0, 1, 7/6]`, then `fromDeficit a` is affine-equivalent
to Family V (`familyV`). -/
lemma deficit_n6_familyV (a : Fin 7 → ℝ)
    (h0 : a 0 = 0) (h1 : a 1 = 1) (h2 : a 2 = 0) (h3 : a 3 = 1 / 4)
    (h4 : a 4 = 0) (h5 : a 5 = 1) (h6 : a 6 = 7 / 6) :
    InFiveFamilies 6 (fromDeficit a) := by
  right; right; right; right
  refine ⟨rfl, ?_⟩
  refine ⟨1 / 24, 17 / 24, by norm_num, ?_⟩
  intro j
  fin_cases j <;> simp [fromDeficit, familyV, h0, h1, h2, h3, h4, h5, h6] <;> norm_num

/-- `InFiveFamilies n` is preserved under real nonzero affine equivalence of spectra. -/
lemma InFiveFamilies.of_affineEquiv {n : ℕ} {lam mu : Fin (n + 1) → ℝ}
    (heq : AffineEquivSpec lam mu) (hmu : InFiveFamilies n mu) :
    InFiveFamilies n lam := by
  rcases hmu with hI | hII | hIII | hIV | ⟨hn6, hV⟩
  · exact Or.inl (heq.trans hI)
  · exact Or.inr (Or.inl (heq.trans hII))
  · exact Or.inr (Or.inr (Or.inl (heq.trans hIII)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (heq.trans hIV))))
  · subst hn6; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, heq.trans hV⟩)))

/-! ### Spin-`S` Recoupling Sector Hypothesis Bundle -/

/-- Exact recoupling data of the spin-`S` (`n = 2S`) three-site space `V_S^{\otimes 3}`,
connecting every sector `d ≤ n` directly to `Racah.recouplingF n d`, plus the lower `n = 4, J = 1`
sector, the KRS rational XXX braided R-matrix pole-residue identity on blocks `3 ≤ k ≤ n`,
and the permutation-orbit / block-5 sign-representation embeddings of Section 5. -/
structure SpinRecouplingData (n : ℕ) where
  /-- Symmetric involutive recoupling matrix `F^{(d)}` on block `d` (`0 ≤ d ≤ n`). -/
  Fblock : (d : ℕ) → d ≤ n → SymmInvolution (d + 1)
  /-- Exact match with `Racah.recouplingF n d`. -/
  hFblock : ∀ (d : ℕ) (hd : d ≤ n), (Fblock d hd).mat = Matrix.of (recouplingF n d)
  /-- Lower `J = 1` sector at `n = 4` (with diagonal `(1/5, 1/2, 3/10)` from Appendix A). -/
  F_n4_J1 : n = 4 → SymmInvolution 3
  hF_n4_J1 : ∀ (h4 : n = 4),
    (F_n4_J1 h4).mat 0 0 = 1 / 5 ∧
    (F_n4_J1 h4).mat 1 1 = 1 / 2 ∧
    (F_n4_J1 h4).mat 2 2 = 3 / 10
  /-- Known rational XXX auxiliary spectrum `e_XXX` satisfying `BlockRC` on every block `k ≤ n`. -/
  eXXX : Fin (n + 1) → ℝ
  hXXX_rc : ∀ (k : ℕ) (hk : k ≤ n),
    BlockRC (Fblock k hk).mat
      (fun i : Fin (k + 1) => (n : ℝ) * (harmonic n - harmonic (n - i.val)))
      (fun i : Fin (k + 1) => eXXX ⟨i.val, by omega⟩)
  /-- Pole-residue identity of the rational XXX braided R-matrix at `s + z = n - k + 1` (`3 ≤ k ≤ n`). -/
  hXXX_res : ∀ (k : ℕ) (_hk3 : 3 ≤ k) (hkn : k ≤ n) (ε : ℝ), 0 < ε → ε < 1 / 2 →
    let m := n - k
    let F := Fblock k hkn
    let RA : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      fun z => diagonal (fun i : Fin (k + 1) => rhoXXX n (n - i.val) z)
    let RB : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun z => F.mat * RA z * F.mat
    let u : Fin (k + 1) → ℝ := fun i => if i.val = k then 1 else 0
    let v : Fin (k + 1) → ℝ := F.mat *ᵥ u
    RA ((m + 1 : ℕ) - ε) * outer v v * RA ε = RB ε * outer u u * RB ((m + 1 : ℕ) - ε)
  /-- Section 5.2: Orbit residual equation in block `k` (`3 ≤ k ≤ n`) at first deviation `x`. -/
  hPerm_block_k : ∀ (k : ℕ) (_hk3 : 3 ≤ k) (hkn : k ≤ n) (a e : Fin (n + 1) → ℝ),
    BlockRC (Fblock k hkn).mat
      (fun i : Fin (k + 1) => a ⟨i.val, by omega⟩)
      (fun i : Fin (k + 1) => e ⟨i.val, by omega⟩) →
    (∀ i : Fin (n + 1), i.val < k → a i = (1 - (-1 : ℝ) ^ i.val) / 2) →
    (∀ i : Fin (n + 1), i.val < k → e i = -(1 - (-1 : ℝ) ^ i.val) / 4) →
    let x := 1 - 2 * a ⟨k, by omega⟩ - (-1 : ℝ) ^ k
    let η := -8 * e ⟨k, by omega⟩ - 2 * (1 - (-1 : ℝ) ^ k)
    ∃ (d : ℕ) (β c : ℝ) (cfg : OrbitConfig d ((-1 : ℝ) ^ k) (tVal n k) β c),
      reshetikhinD (cfg.P + cfg.Φ * orbitU x 0 * cfg.Φᵀ)
                   (cfg.Q + cfg.Φ * orbitV x 0 * cfg.Φᵀ) -
      reshetikhinD cfg.P cfg.Q =
      η • (outer (fun r => cfg.Φ r 1) (fun r => cfg.Φ r 1) -
           outer (fun r => cfg.Φ r 0) (fun r => cfg.Φ r 0))
  /-- Section 5.2: Next-block six-vector independent orbit in block `k + 1` for `4 ≤ k < n`. -/
  hPerm_next_ge4 : ∀ (k : ℕ) (_hk4 : 4 ≤ k) (hkn : k < n) (a e : Fin (n + 1) → ℝ),
    BlockRC (Fblock (k + 1) (by omega)).mat
      (fun i : Fin (k + 2) => a ⟨i.val, by omega⟩)
      (fun i : Fin (k + 2) => e ⟨i.val, by omega⟩) →
    (∀ i : Fin (n + 1), i.val < k → a i = (1 - (-1 : ℝ) ^ i.val) / 2) →
    (∀ i : Fin (n + 1), i.val < k → e i = -(1 - (-1 : ℝ) ^ i.val) / 4) →
    let x := 1 - 2 * a ⟨k, by omega⟩ - (-1 : ℝ) ^ k
    let y := 1 - 2 * a ⟨k + 1, by omega⟩ - (-1 : ℝ) ^ (k + 1)
    let ηu := -8 * e ⟨k, by omega⟩ - 2 * (1 - (-1 : ℝ) ^ k)
    let ηw := -8 * e ⟨k + 1, by omega⟩ - 2 * (1 - (-1 : ℝ) ^ (k + 1))
    ∃ (d : ℕ) (c : ℝ) (cfg : OrbitConfig d ((-1 : ℝ) ^ k) (-qVal n k) (rVal n k) c),
      c ≠ 0 ∧
      LinearIndependent ℝ (fun i : Fin 6 => fun r : Fin d => cfg.Φ r i) ∧
      reshetikhinD (cfg.P + cfg.Φ * orbitU x y * cfg.Φᵀ)
                   (cfg.Q + cfg.Φ * orbitV x y * cfg.Φᵀ) -
      reshetikhinD cfg.P cfg.Q =
      ηu • (outer (fun r => cfg.Φ r 1) (fun r => cfg.Φ r 1) -
            outer (fun r => cfg.Φ r 0) (fun r => cfg.Φ r 0)) +
      ηw • (outer (fun r => cfg.Φ r 4) (fun r => cfg.Φ r 4) -
            outer (fun r => cfg.Φ r 3) (fun r => cfg.Φ r 3))
  /-- Section 5.3: Degenerate `k = 3` five-vector independent orbit in block 4 (`n ≥ 4`). -/
  hPerm_k3_block4 : ∀ (hn4 : 4 ≤ n) (a e : Fin (n + 1) → ℝ),
    BlockRC (Fblock 4 hn4).mat
      (fun i : Fin 5 => a ⟨i.val, by omega⟩)
      (fun i : Fin 5 => e ⟨i.val, by omega⟩) →
    a ⟨0, by omega⟩ = 0 → a ⟨1, by omega⟩ = 1 → a ⟨2, by omega⟩ = 0 →
    e ⟨0, by omega⟩ = 0 → e ⟨1, by omega⟩ = -1 / 2 → e ⟨2, by omega⟩ = 0 →
    let x := 2 - 2 * a ⟨3, by omega⟩
    let y := -2 * a ⟨4, by omega⟩
    let ηu := -8 * e ⟨3, by omega⟩ - 4
    let ηw := -8 * e ⟨4, by omega⟩
    ∃ (d : ℕ) (c : ℝ) (cfg : OrbitConfig d (-1) (-1 / 2) (rVal n 3) c),
      c ≠ 0 ∧
      LinearIndependent ℝ (fun i : Fin 5 => fun r : Fin d =>
        cfg.Φ r (if i.val < 2 then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)) ∧
      reshetikhinD (cfg.P + cfg.Φ * orbitU x y * cfg.Φᵀ)
                   (cfg.Q + cfg.Φ * orbitV x y * cfg.Φᵀ) -
      reshetikhinD cfg.P cfg.Q =
      ηu • (outer (fun r => cfg.Φ r 1) (fun r => cfg.Φ r 1) -
            outer (fun r => cfg.Φ r 0) (fun r => cfg.Φ r 0)) +
      ηw • (outer (fun r => cfg.Φ r 4) (fun r => cfg.Φ r 4) -
            outer (fun r => cfg.Φ r 3) (fun r => cfg.Φ r 3))
  /-- Section 5.4: Block-5 odd-space sign representation embedding (`n ≥ 5`). -/
  hPerm_block5_sign : ∀ (hn5 : 5 ≤ n) (a e : Fin (n + 1) → ℝ),
    BlockRC (Fblock 5 hn5).mat
      (fun i : Fin 6 => a ⟨i.val, by omega⟩)
      (fun i : Fin 6 => e ⟨i.val, by omega⟩) →
    a ⟨0, by omega⟩ = 0 → a ⟨2, by omega⟩ = 0 → a ⟨4, by omega⟩ = 0 →
    e ⟨0, by omega⟩ = 0 → e ⟨2, by omega⟩ = 0 → e ⟨4, by omega⟩ = 0 →
    ∃ (d : ℕ) (U V : Matrix (Fin d) (Fin 3) ℝ) (s : Fin 3 → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ s ⬝ᵥ s = 1 ∧
      s 0 ^ 2 = block5P1 n ∧ s 1 ^ 2 = block5P3 n ∧ s 2 ^ 2 = block5P5 n ∧
      Uᵀ * V = -(1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (3 / 2 : ℝ) • outer s s ∧
      reshetikhinD (U * diagonal ![a ⟨1, by omega⟩, a ⟨3, by omega⟩, a ⟨5, by omega⟩] * Uᵀ)
                   (V * diagonal ![a ⟨1, by omega⟩, a ⟨3, by omega⟩, a ⟨5, by omega⟩] * Vᵀ) =
      V * diagonal ![e ⟨1, by omega⟩, e ⟨3, by omega⟩, e ⟨5, by omega⟩] * Vᵀ -
      U * diagonal ![e ⟨1, by omega⟩, e ⟨3, by omega⟩, e ⟨5, by omega⟩] * Uᵀ
  /-- Section 5.5: Final block-6 singlet orbit at `n = 6`. -/
  hPerm_n6_block6 : ∀ (hn6 : n = 6) (a e : Fin (n + 1) → ℝ),
    BlockRC (Fblock 6 (by omega)).mat
      (fun i : Fin 7 => a ⟨i.val, by omega⟩)
      (fun i : Fin 7 => e ⟨i.val, by omega⟩) →
    a ⟨0, by omega⟩ = 0 → a ⟨1, by omega⟩ = 1 → a ⟨2, by omega⟩ = 0 →
    a ⟨3, by omega⟩ = 1 / 4 → a ⟨4, by omega⟩ = 0 → a ⟨5, by omega⟩ = 1 →
    e ⟨0, by omega⟩ = 0 → e ⟨1, by omega⟩ = -1 / 2 → e ⟨2, by omega⟩ = 0 →
    e ⟨3, by omega⟩ = -(1 / 4) ^ 3 / 2 → e ⟨4, by omega⟩ = 0 → e ⟨5, by omega⟩ = -1 / 2 →
    let y := -2 * a ⟨6, by omega⟩
    let ηw := -8 * e ⟨6, by omega⟩
    ∃ (d : ℕ) (c : ℝ) (cfg : OrbitConfig d (-1) (1 / 2) (1 / 7) c),
      c ^ 2 = 1 / 7 ∧
      reshetikhinD (cfg.P + cfg.Φ * orbitU (3 / 2) y * cfg.Φᵀ)
                   (cfg.Q + cfg.Φ * orbitV (3 / 2) y * cfg.Φᵀ) -
      reshetikhinD cfg.P cfg.Q =
      (-63 / 16 : ℝ) • (outer (fun r => cfg.Φ r 1) (fun r => cfg.Φ r 1) -
                        outer (fun r => cfg.Φ r 0) (fun r => cfg.Φ r 0)) +
      ηw • (outer (fun r => cfg.Φ r 4) (fun r => cfg.Φ r 4) -
            outer (fun r => cfg.Φ r 3) (fun r => cfg.Φ r 3))

/-- A deficit spectrum `(a, e)` satisfies all block Reshetikhin equations of `SpinRecouplingData n`. -/
def SatisfiesAllBlocks {n : ℕ} (R : SpinRecouplingData n) (a e : Fin (n + 1) → ℝ) : Prop :=
  (∀ (d : ℕ) (hd : d ≤ n),
    BlockRC (R.Fblock d hd).mat
      (fun i : Fin (d + 1) => a ⟨i.val, by omega⟩)
      (fun i : Fin (d + 1) => e ⟨i.val, by omega⟩)) ∧
  (∀ (h4 : n = 4),
    BlockRC (R.F_n4_J1 h4).mat
      ![a ⟨1, by omega⟩, a ⟨2, by omega⟩, a ⟨3, by omega⟩]
      ![e ⟨1, by omega⟩, e ⟨2, by omega⟩, e ⟨3, by omega⟩])

/-- Affine rescaling invariance of `SatisfiesAllBlocks`. -/
lemma SatisfiesAllBlocks.affine {n : ℕ} {R : SpinRecouplingData n} {a e : Fin (n + 1) → ℝ}
    (h : SatisfiesAllBlocks R a e) (α β γ : ℝ) :
    SatisfiesAllBlocks R (fun i => α * a i + β) (fun i => α ^ 3 * e i + γ) := by
  have hstep : ∀ {m : ℕ} (F : SymmInvolution m) (a' e' : Fin m → ℝ),
      BlockRC F.mat a' e' →
      BlockRC F.mat (fun i => α * a' i + β) (fun i => α ^ 3 * e' i + γ) := by
    intro m F a' e' hrc
    unfold BlockRC at hrc ⊢
    dsimp only at hrc ⊢
    have hdiagA : diagonal (fun i => α * a' i + β) = α • diagonal a' + algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) β := by
      ext i j; simp [diagonal_apply, Algebra.algebraMap_eq_smul_one, one_apply]; split_ifs <;> ring
    have hdiagB : F.mat * diagonal (fun i => α * a' i + β) * F.mat =
        α • (F.mat * diagonal a' * F.mat) + algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) β := by
      rw [hdiagA, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, mul_one, F.sq]
    have hdiagE : diagonal (fun i => α ^ 3 * e' i + γ) =
        α ^ 3 • diagonal e' + algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) γ := by
      ext i j; simp [diagonal_apply, Algebra.algebraMap_eq_smul_one, one_apply]; split_ifs <;> ring
    have hdiagFE : F.mat * diagonal (fun i => α ^ 3 * e' i + γ) * F.mat =
        α ^ 3 • (F.mat * diagonal e' * F.mat) + algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) γ := by
      rw [hdiagE, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, mul_one, F.sq]
    rw [hdiagB, hdiagFE, hdiagA, hdiagE, reshetikhinD_affine, hrc, smul_sub]
    abel
  refine ⟨fun d hd => hstep (R.Fblock d hd) _ _ (h.1 d hd), fun h4 => ?_⟩
  have h1 := hstep (R.F_n4_J1 h4) _ _ (h.2 h4)
  have eq1 : (fun i : Fin 3 => α * (![a ⟨1, by omega⟩, a ⟨2, by omega⟩, a ⟨3, by omega⟩] i) + β) =
      ![α * a ⟨1, by omega⟩ + β, α * a ⟨2, by omega⟩ + β, α * a ⟨3, by omega⟩ + β] := by ext i; fin_cases i <;> rfl
  have eq2 : (fun i : Fin 3 => α ^ 3 * (![e ⟨1, by omega⟩, e ⟨2, by omega⟩, e ⟨3, by omega⟩] i) + γ) =
      ![α ^ 3 * e ⟨1, by omega⟩ + γ, α ^ 3 * e ⟨2, by omega⟩ + γ, α ^ 3 * e ⟨3, by omega⟩ + γ] := by ext i; fin_cases i <;> rfl
  rw [eq1, eq2] at h1; exact h1

/-! ### Branch 1: Complete Singlet Branch Classification (Section 3.1) -/

/-- **Complete Singlet Branch (`singlet_branch_classification`)**:
For `n ≥ 2`, if `(a, e)` satisfies `SatisfiesAllBlocks R a e` with `a 0 = a 1` and `a` nonconstant,
then `a i = a 0` for all `i < n` and `a n ≠ a 0`, so `fromDeficit a` is Family IV. -/
theorem singlet_branch_classification {n : ℕ} (hn : 2 ≤ n) (R : SpinRecouplingData n)
    (a e : Fin (n + 1) → ℝ)
    (hblocks : SatisfiesAllBlocks R a e)
    (hnc : NonconstantSpec (fromDeficit a))
    (ha01 : a ⟨0, by omega⟩ = a ⟨1, by omega⟩) :
    InFiveFamilies n (fromDeficit a) := by
  set a' : Fin (n + 1) → ℝ := fun i => a i - a ⟨0, by omega⟩
  set e' : Fin (n + 1) → ℝ := fun i => e i - e ⟨0, by omega⟩
  have hblocks' : SatisfiesAllBlocks R a' e' := by
    have h := hblocks.affine 1 (-a ⟨0, by omega⟩) (-e ⟨0, by omega⟩)
    simpa [a', e', sub_eq_add_neg] using h
  -- Simultaneous induction: for every k < n, a' k = 0 ∧ e' k = 0
  have hzero_lt : ∀ (k : ℕ) (hkn : k < n), a' ⟨k, by omega⟩ = 0 ∧ e' ⟨k, by omega⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hkn
      have hprev_a : ∀ i : Fin (n + 1), i.val < k → a' i = 0 :=
        fun i hi => (ih i.val hi (by omega)).1
      have hprev_e : ∀ i : Fin (n + 1), i.val < k → e' i = 0 :=
        fun i hi => (ih i.val hi (by omega)).2
      have hak : a' ⟨k, by omega⟩ = 0 := by
        by_cases hk0 : k = 0
        · subst hk0; simp [a']
        · by_cases hk1 : k = 1
          · subst hk1; simp only [a']; rw [ha01, sub_self]
          · by_contra hne
            exact first_nonzero_channel_impossible n k (by omega) hkn
              (R.Fblock k (by omega)) (R.Fblock (k + 1) (by omega))
              (R.hFblock k (by omega)) (R.hFblock (k + 1) (by omega))
              a' e' hprev_a hne hprev_e
              (hblocks'.1 k (by omega)) (hblocks'.1 (k + 1) (by omega))
      have hek : e' ⟨k, by omega⟩ = 0 := by
        by_cases hk0 : k = 0
        · subst hk0; simp [e']
        · have hFk_diag : |(R.Fblock k (by omega)).mat ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩| < 1 := by
            rw [R.hFblock k (by omega), Matrix.of_apply, recouplingF_kk n k (by omega)]
            exact abs_tVal_lt_one n k (by omega) (by omega)
          have ha_zero : (fun i : Fin (k + 1) => a' ⟨i.val, by omega⟩) = 0 := by
            funext i
            by_cases hi : i.val < k
            · exact hprev_a ⟨i.val, by omega⟩ hi
            · have : i.val = k := by omega
              have hidx : (⟨i.val, by omega⟩ : Fin (n + 1)) = ⟨k, by omega⟩ := Fin.ext this
              rw [hidx]; exact hak
          have hrc1 := hblocks'.1 k (by omega)
          rw [ha_zero] at hrc1
          have hrc0 : BlockRC (R.Fblock k (by omega)).mat 0 0 := by
            unfold BlockRC; simp [reshetikhinD, comm]
          exact aux_unique (R.Fblock k (by omega)) hFk_diag 0
            (fun i : Fin (k + 1) => e' ⟨i.val, by omega⟩) 0 hrc1 hrc0
            (fun i hi => hprev_e ⟨i.val, by omega⟩ hi)
      exact ⟨hak, hek⟩
  have ha_prev : ∀ i : Fin (n + 1), i.val < n → a i = a ⟨0, by omega⟩ := by
    intro i hi
    have h0 := (hzero_lt i.val hi).1
    simp only [a', sub_eq_zero] at h0
    exact h0
  have ha_n_ne : a ⟨n, by omega⟩ ≠ a ⟨0, by omega⟩ := by
    intro heq
    rcases hnc with ⟨i, j, hij⟩
    apply hij
    simp only [fromDeficit]
    have hall : ∀ r : Fin (n + 1), a r = a ⟨0, by omega⟩ := by
      intro r
      by_cases hr : r.val = n
      · have : r = ⟨n, by omega⟩ := Fin.ext hr
        rw [this, heq]
      · exact ha_prev r (by omega)
    rw [hall ⟨n - i.val, by omega⟩, hall ⟨n - j.val, by omega⟩]
  exact deficit_singlet_familyIV n a ha_prev ha_n_ne

/-! ### Branch 2: Complete Rational XXX Branch Induction (Lemma 3) -/

/-- **Complete Lemma 3 (`xxx_branch_classification`)**:
For `n ≥ 2`, if `(a, e)` satisfies `SatisfiesAllBlocks R a e` with `a 0 = 0`, `a 1 = 1`,
`a 2 = (2n - 1) / (n - 1)`, then `a i = n (H_n - H_{n - i})` for all `i : Fin (n + 1)`. -/
theorem xxx_branch_classification {n : ℕ} (hn : 2 ≤ n) (R : SpinRecouplingData n)
    (a e : Fin (n + 1) → ℝ)
    (hblocks : SatisfiesAllBlocks R a e)
    (ha0 : a ⟨0, by omega⟩ = 0)
    (ha1 : a ⟨1, by omega⟩ = 1)
    (ha2 : a ⟨2, by omega⟩ = (2 * (n : ℝ) - 1) / ((n : ℝ) - 1)) :
    ∀ i : Fin (n + 1), a i = (n : ℝ) * (harmonic n - harmonic (n - i.val)) := by
  set e' : Fin (n + 1) → ℝ := fun i => e i + (R.eXXX ⟨0, by omega⟩ - e ⟨0, by omega⟩)
  have hblocks' : SatisfiesAllBlocks R a e' := by
    have h := hblocks.affine 1 0 (R.eXXX ⟨0, by omega⟩ - e ⟨0, by omega⟩)
    simpa [e'] using h
  let b : Fin (n + 1) → ℝ := fun i => (n : ℝ) * (harmonic n - harmonic (n - i.val))
  have hb0 : b ⟨0, by omega⟩ = 0 := by simp [b]
  have hb1 : b ⟨1, by omega⟩ = 1 := by
    simp only [b]
    have hhn : harmonic n = harmonic (n - 1) + 1 / (n : ℝ) := by
      have := harmonic_succ (n - 1); rw [show n - 1 + 1 = n by omega] at this; exact this
    rw [hhn]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hn_ne]; ring
  have hb2 : b ⟨2, by omega⟩ = (2 * (n : ℝ) - 1) / ((n : ℝ) - 1) := by
    simp only [b]
    have hhn1 : harmonic n = harmonic (n - 1) + 1 / (n : ℝ) := by
      have := harmonic_succ (n - 1); rw [show n - 1 + 1 = n by omega] at this; exact this
    have hhn2 : harmonic (n - 1) = harmonic (n - 2) + 1 / ((n - 1 : ℕ) : ℝ) := by
      have := harmonic_succ (n - 2); rw [show n - 2 + 1 = n - 1 by omega] at this; exact this
    rw [hhn1, hhn2]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have h2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]; field_simp [hn_ne, hn1_ne]; ring
  have hind : ∀ k : ℕ, k ≤ n →
      (∀ i : Fin (n + 1), i.val ≤ k → a i = b i) ∧
      (∀ i : Fin (n + 1), i.val ≤ k → e' i = R.eXXX i) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this, ha0, hb0]
      · have : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this]; simp [e']
    | succ k ih =>
      intro hkn
      have ⟨ih_a, ih_e⟩ := ih (by omega)
      have ha_succ : a ⟨k + 1, by omega⟩ = b ⟨k + 1, by omega⟩ := by
        by_cases hk1 : k + 1 = 1
        · have : (⟨k + 1, by omega⟩ : Fin (n + 1)) = ⟨1, by omega⟩ := Fin.ext hk1
          rw [this, ha1, hb1]
        · by_cases hk2 : k + 1 = 2
          · have : (⟨k + 1, by omega⟩ : Fin (n + 1)) = ⟨2, by omega⟩ := Fin.ext hk2
            rw [this, ha2, hb2]
          · have hk3 : 3 ≤ k + 1 := by omega
            have hFkk_lt : |(R.Fblock (k + 1) hkn).mat ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩| < 1 := by
              rw [R.hFblock (k + 1) hkn, Matrix.of_apply, recouplingF_kk n (k + 1) hkn]
              exact abs_tVal_lt_one n (k + 1) (by omega) hkn
            have hFkk_ne : (R.Fblock (k + 1) hkn).mat ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ ≠ 0 := by
              rw [R.hFblock (k + 1) hkn, Matrix.of_apply]
              exact recouplingF_last_col_ne_zero n (k + 1) hkn ⟨k + 1, by omega⟩
            have hvnz : ∀ i : Fin (k + 1 + 1), (R.Fblock (k + 1) hkn).mat i ⟨k + 1, by omega⟩ ≠ 0 := by
              intro i; rw [R.hFblock (k + 1) hkn, Matrix.of_apply]
              exact recouplingF_last_col_ne_zero n (k + 1) hkn i
            exact xxx_rigidity_step hk3 hkn (R.Fblock (k + 1) hkn) hFkk_lt hFkk_ne hvnz
              (fun i : Fin (k + 1 + 1) => a ⟨i.val, by omega⟩)
              (fun i : Fin (k + 1 + 1) => e' ⟨i.val, by omega⟩)
              (fun i : Fin (k + 1 + 1) => R.eXXX ⟨i.val, by omega⟩)
              (fun i hi => ih_a ⟨i.val, by omega⟩ (by dsimp; omega))
              (fun i hi => ih_e ⟨i.val, by omega⟩ (by dsimp; omega))
              (R.hXXX_rc (k + 1) hkn)
              (hblocks'.1 (k + 1) hkn)
              (R.hXXX_res (k + 1) hk3 hkn)
      have ha_all : ∀ i : Fin (n + 1), i.val ≤ k + 1 → a i = b i := by
        intro i hi
        by_cases heq : i.val = k + 1
        · have : i = ⟨k + 1, by omega⟩ := Fin.ext heq
          rw [this]; exact ha_succ
        · exact ih_a i (by omega)
      have he_succ : e' ⟨k + 1, by omega⟩ = R.eXXX ⟨k + 1, by omega⟩ := by
        have hFkk_lt : |(R.Fblock (k + 1) hkn).mat ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩| < 1 := by
          rw [R.hFblock (k + 1) hkn, Matrix.of_apply, recouplingF_kk n (k + 1) hkn]
          exact abs_tVal_lt_one n (k + 1) (by omega) hkn
        have hrc1 := hblocks'.1 (k + 1) hkn
        have ha_fun : (fun i : Fin (k + 1 + 1) => a ⟨i.val, by omega⟩) =
            (fun i : Fin (k + 1 + 1) => (n : ℝ) * (harmonic n - harmonic (n - i.val))) :=
          funext fun i => ha_all ⟨i.val, by omega⟩ (by dsimp; omega)
        rw [ha_fun] at hrc1
        exact aux_unique (R.Fblock (k + 1) hkn) hFkk_lt
          (fun i : Fin (k + 1 + 1) => (n : ℝ) * (harmonic n - harmonic (n - i.val)))
          (fun i : Fin (k + 1 + 1) => e' ⟨i.val, by omega⟩)
          (fun i : Fin (k + 1 + 1) => R.eXXX ⟨i.val, by omega⟩)
          hrc1 (R.hXXX_rc (k + 1) hkn)
          (fun i hi => ih_e ⟨i.val, by omega⟩ (by dsimp; omega))
      have he_all : ∀ i : Fin (n + 1), i.val ≤ k + 1 → e' i = R.eXXX i := by
        intro i hi
        by_cases heq : i.val = k + 1
        · have : i = ⟨k + 1, by omega⟩ := Fin.ext heq
          rw [this]; exact he_succ
        · exact ih_e i (by omega)
      exact ⟨ha_all, he_all⟩
  intro i
  exact (hind n le_rfl).1 i (by omega)

/-! ### Branch 3: Complete Permutation Branch Classification (Section 5 Assembled) -/

/-- **Complete Permutation Branch (`permutation_branch_classification`)**:
For `n ≥ 2`, if `(a, e)` satisfies `SatisfiesAllBlocks R a e` with `a 0 = 0, a 1 = 1, a 2 = 0`
and `e 0 = 0, e 1 = -1/2`, then `fromDeficit a` belongs to Family I, II, or V (the last only at `n = 6`). -/
theorem permutation_branch_classification {n : ℕ} (hn : 2 ≤ n) (R : SpinRecouplingData n)
    (a e : Fin (n + 1) → ℝ)
    (hblocks : SatisfiesAllBlocks R a e)
    (ha0 : a ⟨0, by omega⟩ = 0) (ha1 : a ⟨1, by omega⟩ = 1) (ha2 : a ⟨2, by omega⟩ = 0)
    (he0 : e ⟨0, by omega⟩ = 0) (he1 : e ⟨1, by omega⟩ = -1 / 2) :
    InFiveFamilies n (fromDeficit a) := by
  -- First note e 2 = 0: by block 2 with permutation prefix (0, 1, 0), or wait:
  -- check if there exists any deviation k ≤ n from a_i = (1 - (-1)^i) / 2!
  by_cases hdev : ∃ k : ℕ, ∃ hk : k ≤ n, a ⟨k, by omega⟩ ≠ (1 - (-1 : ℝ) ^ k) / 2
  · -- Take the LEAST deviation index k using Nat.find
    classical
    let k := Nat.find hdev
    have hk_spec : ∃ hk : k ≤ n, a ⟨k, by omega⟩ ≠ (1 - (-1 : ℝ) ^ k) / 2 := Nat.find_spec hdev
    rcases hk_spec with ⟨hkn, hk_ne⟩
    have hprev_a : ∀ i : Fin (n + 1), i.val < k → a i = (1 - (-1 : ℝ) ^ i.val) / 2 := by
      intro i hi
      by_contra hne
      exact Nat.find_min hdev hi ⟨by omega, hne⟩
    have hk3 : 3 ≤ k := by
      by_contra hlt
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with hk0 | hk1 | hk2
      · have h0 : (⟨k, by omega⟩ : Fin (n + 1)) = ⟨0, by omega⟩ := Fin.ext hk0
        exact hk_ne (by rw [h0, hk0, ha0]; norm_num)
      · have h1 : (⟨k, by omega⟩ : Fin (n + 1)) = ⟨1, by omega⟩ := Fin.ext hk1
        exact hk_ne (by rw [h1, hk1, ha1]; norm_num)
      · have h2 : (⟨k, by omega⟩ : Fin (n + 1)) = ⟨2, by omega⟩ := Fin.ext hk2
        exact hk_ne (by rw [h2, hk2, ha2]; norm_num)
    -- Also e_i = -(1 - (-1)^i)/4 for all i < k!
    -- For i = 0, 1 we have he0, he1; for 2 ≤ i < k, we use hPerm_block_k? No, for i < k we have
    -- BlockRC with the exact permutation spectrum, and at i = 2, ..., k-1, x = 0 ⇒ η = 0!
    -- Let's prove e_i = -(1 - (-1)^i)/4 for all i < k by induction using aux_unique!
    -- Wait: for i = 2, ..., k - 1, on block i the permutation spectrum satisfies BlockRC with e_perm!
    -- Even simpler: for i = 2 we get e 2 = 0 from block 2 via `reflection_identity` (since block 2
    -- has trace 1 and a = (0, 1, 0) gives μ = 1/4, v = 3/16, e 2 - e 0 = 0!), and for 3 ≤ i < k
    -- we get η = 0 directly from `hPerm_block_k` with x = 0!
    have he2 : e ⟨2, by omega⟩ = 0 := by
      -- Block 2 has a = (0, 1, 0), e 0 = 0, e 1 = -1/2; use reflection_identity!
      set hF2 := R.Fblock 2 hn
      have h11 : hF2.mat 1 1 = 1 / 2 := by
        rw [R.hFblock 2 hn, Matrix.of_apply]; exact recouplingF_2_1 n hn
      have h22 : hF2.mat 2 2 = (n : ℝ) / (2 * (2 * (n : ℝ) - 1)) := by
        rw [R.hFblock 2 hn, Matrix.of_apply]; exact recouplingF_2_2 n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hden : 2 * (2 * (n : ℝ) - 1) > 0 := by linarith
      have htr : hF2.mat.trace = 1 := symmInvolution_three_trace_eq_one hF2
        (by rw [h11, h22]; positivity)
        (by rw [h11, h22]; have : (n : ℝ) / (2 * (2 * (n : ℝ) - 1)) < 1 := by rw [div_lt_one hden]; linarith
            linarith)
      rcases symmInvolution_three_reflection hF2 htr with ⟨w, hw_unit, hF_refl, hw_sq⟩
      have hne4 : 4 * (2 * (n : ℝ) - 1) ≠ 0 := by linarith
      have hne2 : 2 * (2 * (n : ℝ) - 1) ≠ 0 := by linarith
      have hp1 : (w 1) ^ 2 = 1 / 4 := by rw [hw_sq 1, h11]; ring
      have hp2 : (w 2) ^ 2 = (3 * (n : ℝ) - 2) / (4 * (2 * (n : ℝ) - 1)) := by
        rw [hw_sq 2, h22, div_eq_div_iff (by norm_num) hne4]
        have : (1 - (n : ℝ) / (2 * (2 * (n : ℝ) - 1))) * (4 * (2 * (n : ℝ) - 1)) =
            4 * (2 * (n : ℝ) - 1) - 2 * (n : ℝ) := by
          rw [sub_mul, one_mul, div_mul_eq_mul_div,
            show (n : ℝ) * (4 * (2 * (n : ℝ) - 1)) / (2 * (2 * (n : ℝ) - 1)) = 2 * (n : ℝ) by
              rw [div_eq_iff hne2]; ring]
        linarith
      have hp0 : (w 0) ^ 2 = (3 * (n : ℝ) - 1) / (4 * (2 * (n : ℝ) - 1)) := by
        have hsum_w : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 1 := by
          simpa [dotProduct, Fin.sum_univ_three, sq, add_assoc] using hw_unit
        rw [hp1, hp2] at hsum_w
        have hadd : (3 * (n : ℝ) - 1) / (4 * (2 * (n : ℝ) - 1)) + 1 / 4 +
            (3 * (n : ℝ) - 2) / (4 * (2 * (n : ℝ) - 1)) = 1 := by
          rw [show (1 : ℝ) / 4 = (2 * (n : ℝ) - 1) / (4 * (2 * (n : ℝ) - 1)) by
            rw [div_eq_div_iff (by norm_num) hne4]; ring]
          rw [← add_div, ← add_div, div_eq_one_iff_eq hne4]; ring
        linarith
      have hw_nz : ∀ i : Fin 3, w i ≠ 0 := by
        intro i hi; fin_cases i <;> dsimp at hi
        · rw [hi] at hp0; norm_num at hp0; have : 0 < (3 * (n : ℝ) - 1) / (4 * (2 * (n : ℝ) - 1)) := div_pos (by linarith) (by linarith); linarith
        · rw [hi] at hp1; norm_num at hp1
        · rw [hi] at hp2; norm_num at hp2; have : 0 < (3 * (n : ℝ) - 2) / (4 * (2 * (n : ℝ) - 1)) := div_pos (by linarith) (by linarith); linarith
      have hrc2 := hblocks.1 2 hn
      rw [hF_refl] at hrc2
      have hrefl := reflection_identity w hw_unit hw_nz _ _ hrc2 2 0
      dsimp only at hrefl
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, ha0, ha1, ha2, he0, he1, hp0, hp1, hp2] at hrefl
      linarith
    have hprev_e : ∀ (j : ℕ) (hjk : j < k), e ⟨j, by omega⟩ = -(1 - (-1 : ℝ) ^ j) / 4 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hjk
        by_cases hj0 : j = 0
        · subst hj0; rw [he0]; norm_num
        · by_cases hj1 : j = 1
          · subst hj1; rw [he1]; norm_num
          · by_cases hj2 : j = 2
            · subst hj2; rw [he2]; norm_num
            · have hj3 : 3 ≤ j := by omega
              rcases R.hPerm_block_k j hj3 (by omega) a e (hblocks.1 j (by omega))
                (fun i hi => hprev_a i (by omega))
                (fun i hi => ih i.val hi (by omega)) with ⟨d, β, c, cfg, hres⟩
              have hx0 : 1 - 2 * a ⟨j, by omega⟩ - (-1 : ℝ) ^ j = 0 := by
                rw [hprev_a ⟨j, by omega⟩ hjk]; ring
              rw [hx0] at hres
              have hU0 : orbitU 0 0 = 0 := by ext r s; fin_cases r <;> fin_cases s <;> simp [orbitU, diagonal_apply]
              have hV0 : orbitV 0 0 = 0 := by ext r s; fin_cases r <;> fin_cases s <;> simp [orbitV, diagonal_apply]
              rw [hU0, hV0, Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero, sub_self] at hres
              -- Since |tVal n j| ≤ 1/(j+1) ≤ 1/4 < 1/2, u0 and u1 are linearly independent!
              have ht_abs := abs_tVal_le n j (by omega) (by omega)
              push_cast at ht_abs
              have ht_lt : |tVal n j| < 1 / 2 := by
                have hj3r : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
                have : 1 / ((j : ℝ) + 1) < 1 / 2 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
                linarith
              have ⟨ht1, ht2⟩ := abs_lt.mp ht_lt
              let u : Fin 3 → (Fin d → ℝ) := fun i r => cfg.Φ r ⟨i.val, by omega⟩
              have hu_gram : ∀ p q : Fin 3, u p ⬝ᵥ u q = if p = q then 1 else tVal n j := by
                intro p q
                have hg := congrFun (congrFun cfg.hgram ⟨p.val, by omega⟩) ⟨q.val, by omega⟩
                simp only [mul_apply, transpose_apply, orbitGram, Matrix.of_apply] at hg
                change ∑ r : Fin d, cfg.Φ r ⟨p.val, _⟩ * cfg.Φ r ⟨q.val, _⟩ = _
                rw [hg]; fin_cases p <;> fin_cases q <;> simp
              have hu_indep := orbit3_linearIndependent u (tVal n j) (by linarith) (by linarith) hu_gram
              set η := -8 * e ⟨j, by omega⟩ - 2 * (1 - (-1 : ℝ) ^ j)
              have hMR : ∑ p : Fin 3, ∑ q : Fin 3,
                  (if p = 1 ∧ q = 1 then η else if p = 0 ∧ q = 0 then -η else 0) • outer (u p) (u q) = 0 := by
                have hRHS : η • (outer (u 1) (u 1) - outer (u 0) (u 0)) =
                    ∑ p : Fin 3, ∑ q : Fin 3,
                      (if p = 1 ∧ q = 1 then η else if p = 0 ∧ q = 0 then -η else 0) • outer (u p) (u q) := by
                  ext r s; simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, outer, Fin.sum_univ_three]; ring
                rw [← hRHS]; exact hres.symm
              have hη0 : η = 0 := by
                have := outer_linear_indep u hu_indep _ hMR 1 1
                simpa using this
              simp only [η] at hη0; linarith
    -- Now apply first_deviation_formula at block k!
    set x := 1 - 2 * a ⟨k, by omega⟩ - (-1 : ℝ) ^ k
    set η := -8 * e ⟨k, by omega⟩ - 2 * (1 - (-1 : ℝ) ^ k)
    have hx_ne : x ≠ 0 := by
      intro hx0; apply hk_ne; simp only [x] at hx0; linarith
    rcases R.hPerm_block_k k hk3 hkn a e (hblocks.1 k hkn) hprev_a
      (fun i hi => hprev_e i.val hi) with ⟨d, β, c, cfg, hres⟩
    have ht_abs := abs_tVal_le n k (by omega) hkn
    push_cast at ht_abs
    have ht_lt : |tVal n k| < 1 / 2 := by
      have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have : 1 / ((k : ℝ) + 1) < 1 / 2 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have ⟨ht1, ht2⟩ := abs_lt.mp ht_lt
    have ⟨hx_eq, hη_eq⟩ := first_deviation_formula cfg (by linarith) ht2 x η hx_ne hres
    -- Case split: k = n (Family II), k ≥ 4 ∧ k < n (contradiction), k = 3 ∧ k < n (degenerate)
    by_cases hkeqn : k = n
    · -- Terminal deviation k = n ⇒ Family II!
      right; left
      have htn : tVal n k = (-1 : ℝ) ^ n / ((n : ℝ) + 1) := by rw [hkeqn]; exact_mod_cast tVal_n n
      rw [htn, hkeqn] at hx_eq
      have ha_n : a ⟨n, by omega⟩ = (1 - (-1 : ℝ) ^ n) / 2 -
          (2 / ((-1 : ℝ) ^ n * (2 * ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) - 1))) / 2 := by
        simp only [x] at hx_eq
        have hidx : (⟨k, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext hkeqn
        rw [hidx, hkeqn] at hx_eq; linarith
      have hprev_n : ∀ i : Fin (n + 1), i.val < n → a i = (1 - (-1 : ℝ) ^ i.val) / 2 := by
        intro i hi; exact hprev_a i (by omega)
      exact terminal_deviation_familyII n (by omega) a hprev_n ha_n
    · have hk_lt_n : k < n := by omega
      by_cases hk4 : 4 ≤ k
      · -- Case k ≥ 4, k < n: six-vector independence contradiction!
        exfalso
        rcases R.hPerm_next_ge4 k hk4 hk_lt_n a e (hblocks.1 (k + 1) (by omega)) hprev_a
          (fun i hi => hprev_e i.val hi) with ⟨d', c', cfg', hc', hindep', hres'⟩
        have hα_ne_t : -qVal n k ≠ tVal n k := by
          have hqt := q_div_t_lt_neg_one n k (by omega) hk_lt_n
          have ht_ne : tVal n k ≠ 0 := by
            rw [← recouplingF_kk n k hkn]
            exact recouplingF_last_col_ne_zero n k hkn ⟨k, by omega⟩
          intro heq
          have : qVal n k / tVal n k = -1 := by
            rw [div_eq_iff ht_ne]; linarith
          linarith
        exact next_block_six_indep_contradiction cfg' hindep' hc' hx_ne hx_eq hα_ne_t _ _ _ hres'
      · -- Case k = 3, n ≥ 4: degenerate deviation!
        have hk3_eq : k = 3 := by omega
        have hn4 : 4 ≤ n := by omega
        -- Compute a_3 = d = n/(5n-6) and e_3 = -d³/2
        have ⟨ha3_eq, he3_eq⟩ : a ⟨3, by omega⟩ = (n : ℝ) / (5 * (n : ℝ) - 6) ∧
            e ⟨3, by omega⟩ = -(((n : ℝ) / (5 * (n : ℝ) - 6)) ^ 3) / 2 := by
          have ⟨h1, h2⟩ := k3_prefix_values n hn4
          have hidx3 : (⟨k, by omega⟩ : Fin (n + 1)) = ⟨3, by omega⟩ := Fin.ext hk3_eq
          simp only [x, η] at hx_eq hη_eq
          rw [hidx3, hk3_eq] at hx_eq hη_eq
          have hσ3 : (-1 : ℝ) ^ (3 : ℕ) = -1 := by norm_num
          rw [hσ3] at hx_eq hη_eq
          rw [hx_eq] at hη_eq
          constructor <;> linarith
        -- Block 4 gives a_4 = 0 and e_4 = 0 via degenerate_k3_block4!
        rcases R.hPerm_k3_block4 hn4 a e (hblocks.1 4 hn4) ha0 ha1 ha2 he0 he1 he2 with
          ⟨d4, c4, cfg4, hc4, h5indep, hres4⟩
        have hx3_ne : 2 - 2 * a ⟨3, by omega⟩ ≠ 0 := by
          rw [ha3_eq]
          have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
          have h56 : 5 * (n : ℝ) - 6 ≠ 0 := by linarith
          intro h0
          have h1 : (n : ℝ) / (5 * (n : ℝ) - 6) = 1 := by linarith
          rw [div_eq_one_iff_eq h56] at h1
          linarith
        have ⟨hy4, hηw4⟩ := degenerate_k3_block4 cfg4 h5indep hc4 _ _ _ _ hx3_ne hres4
        have ha4 : a ⟨4, by omega⟩ = 0 := by linarith
        have he4 : e ⟨4, by omega⟩ = 0 := by linarith
        -- Split n = 4 (contradiction via J=1 block) vs n ≥ 5 (block 5 sign rep ⇒ n = 6 ⇒ Family V)
        by_cases hn4_eq : n = 4
        · exfalso
          have hrcJ1 := hblocks.2 hn4_eq
          have ha3_n4 : a ⟨3, by omega⟩ = 2 / 7 := by rw [ha3_eq, hn4_eq]; norm_num
          have h123 : ![a ⟨1, by omega⟩, a ⟨2, by omega⟩, a ⟨3, by omega⟩] = ![1, 0, 2 / 7] := by
            ext i; fin_cases i <;> simp [ha1, ha2, ha3_n4]
          rw [h123] at hrcJ1
          have ⟨hd0, hd1, hd2⟩ := R.hF_n4_J1 hn4_eq
          exact n4_J1_reflection_contradiction (R.F_n4_J1 hn4_eq) hd0 hd1 hd2 _ _ rfl rfl rfl he1 he2 hrcJ1
        · have hn5 : 5 ≤ n := by omega
          rcases R.hPerm_block5_sign hn5 a e (hblocks.1 5 hn5) ha0 ha2 ha4 he0 he2 he4 with
            ⟨d5, U, V, s, hU, hV, hs_unit, hs0, hs1, hs2, hC, hrc5⟩
          have ⟨hTHT, hTKT⟩ := block5_compressed_equations U V s
            ![a ⟨1, by omega⟩, a ⟨3, by omega⟩, a ⟨5, by omega⟩]
            ![e ⟨1, by omega⟩, e ⟨3, by omega⟩, e ⟨5, by omega⟩]
            hU hV hs_unit hC hrc5
          have hvec_a : ![a ⟨1, by omega⟩, a ⟨3, by omega⟩, a ⟨5, by omega⟩] =
              ![1, (n : ℝ) / (5 * (n : ℝ) - 6), a ⟨5, by omega⟩] := by
            ext i; fin_cases i <;> simp [ha1, ha3_eq]
          have hvec_e : ![e ⟨1, by omega⟩, e ⟨3, by omega⟩, e ⟨5, by omega⟩] =
              ![-1 / 2, -(((n : ℝ) / (5 * (n : ℝ) - 6)) ^ 3) / 2, e ⟨5, by omega⟩] := by
            ext i; fin_cases i <;> simp [he1, he3_eq]
          rw [hvec_a, hvec_e] at hTHT
          rw [hvec_a] at hTKT
          have ⟨hn6, ha5, he5⟩ := block5_sign_rep_forces_n6 n hn5 s hs0 hs1 hs2
            (a ⟨5, by omega⟩) (e ⟨5, by omega⟩) hTHT hTKT
          -- Now n = 6! Evaluate block 6 final singlet channel!
          have ha3_n6 : a ⟨3, by omega⟩ = 1 / 4 := by rw [ha3_eq, hn6]; norm_num
          have he3_n6 : e ⟨3, by omega⟩ = -(1 / 4) ^ 3 / 2 := by rw [he3_eq, hn6]; norm_num
          rcases R.hPerm_n6_block6 hn6 a e (hblocks.1 6 (by omega))
            ha0 ha1 ha2 ha3_n6 ha4 ha5 he0 he1 he2 he3_n6 he4 he5 with
            ⟨d6, c6, cfg6, hc6_sq, hres6⟩
          have hy6 := n6_final_singlet_channel cfg6 hc6_sq _ _ hres6
          have ha6 : a ⟨6, by omega⟩ = 7 / 6 := by linarith
          subst hn6
          exact deficit_n6_familyV a ha0 ha1 ha2 ha3_n6 ha4 ha5 ha6
  · -- No deviation from permutation spectrum ⇒ Family I!
    push Not at hdev
    exact deficit_perm_familyI n a (fun i => hdev i.val (by omega))

/-! ### Terminal Theorem 1 (Necessity): All-Spin Reshetikhin Classification -/

/-- **Theorem 1 (Necessity, `AllSpin_Classification_Final.tex`, Theorem 1)**:
For any positive spin `S = n/2` (`n ≥ 1`), every nonconstant `SU(2)`-invariant two-site spectrum
`lam : Fin (n + 1) → ℝ` whose deficit form satisfies the spin-`S` block Reshetikhin equations
is affine-equivalent to one of the five families I–V (`InFiveFamilies n lam`). -/
theorem theorem1_necessity {n : ℕ} (hn : 1 ≤ n) (R : SpinRecouplingData n)
    (lam e : Fin (n + 1) → ℝ)
    (hnc : NonconstantSpec lam)
    (hblocks : SatisfiesAllBlocks R (toDeficit lam) e) :
    InFiveFamilies n lam := by
  by_cases hn1 : n = 1
  · subst hn1; exact nonconstant_n1_familyI lam hnc
  · have hn2 : 2 ≤ n := by omega
    set a := toDeficit lam
    have hlam_eq : lam = fromDeficit a := funext fun j => (fromDeficit_toDeficit lam j).symm
    rw [hlam_eq]
    rw [hlam_eq] at hnc
    by_cases ha01 : a ⟨0, by omega⟩ = a ⟨1, by omega⟩
    · exact singlet_branch_classification hn2 R a e hblocks hnc ha01
    · -- Normalize a ↦ (a - a 0) / (a 1 - a 0) so a' 0 = 0, a' 1 = 1, and e' 0 = 0
      set δ := a ⟨1, by omega⟩ - a ⟨0, by omega⟩
      have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm ha01)
      set a' : Fin (n + 1) → ℝ := fun i => (1 / δ) * a i + (-a ⟨0, by omega⟩ / δ)
      set e' : Fin (n + 1) → ℝ := fun i => (1 / δ) ^ 3 * e i + (-(1 / δ) ^ 3 * e ⟨0, by omega⟩)
      have hblocks' : SatisfiesAllBlocks R a' e' :=
        hblocks.affine (1 / δ) (-a ⟨0, by omega⟩ / δ) (-(1 / δ) ^ 3 * e ⟨0, by omega⟩)
      have ha'0 : a' ⟨0, by omega⟩ = 0 := by simp only [a']; field_simp [hδ_ne]; ring
      have ha'1 : a' ⟨1, by omega⟩ = 1 := by simp only [a', δ]; field_simp [hδ_ne]; ring
      have he'0 : e' ⟨0, by omega⟩ = 0 := by simp only [e']; ring
      -- Block 1 rank-one lemma gives e' 1 = -1/2!
      have he'1 : e' ⟨1, by omega⟩ = -1 / 2 := by
        set hF1 := R.Fblock 1 (by omega)
        have hF11 : hF1.mat ⟨1, Nat.lt_succ_self 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = -1 / 2 := by
          rw [R.hFblock 1 (by omega), Matrix.of_apply, recouplingF_kk n 1 (by omega), tVal_1 n hn]
        have hF11_lt : |hF1.mat ⟨1, Nat.lt_succ_self 1⟩ ⟨1, Nat.lt_succ_self 1⟩| < 1 := by
          rw [hF11]; norm_num
        have hr1 := rank_one_ek hF1 hF11_lt
          (fun i : Fin 2 => a' ⟨i.val, by omega⟩)
          (fun i : Fin 2 => e' ⟨i.val, by omega⟩)
          (fun i hi => by have hi0 : (⟨i.val, by omega⟩ : Fin (n + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                          rw [hi0]; exact ha'0)
          (fun i hi => by have hi0 : (⟨i.val, by omega⟩ : Fin (n + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                          rw [hi0]; exact he'0)
          (hblocks'.1 1 (by omega))
        dsimp only at hr1
        rw [ha'1, hF11] at hr1
        linarith
      -- Initial bifurcation in block 2: a' 2 = 0 ∨ a' 2 = (2n - 1) / (n - 1)!
      have hbif := initial_bifurcation n hn2 (R.Fblock 2 hn2) (R.hFblock 2 hn2)
        (fun i : Fin 3 => a' ⟨i.val, by omega⟩)
        (fun i : Fin 3 => e' ⟨i.val, by omega⟩)
        ha'0 ha'1 he'0 he'1 (hblocks'.1 2 hn2)
      -- Transfer InFiveFamilies from a' back to a via AffineEquivSpec!
      have haff : AffineEquivSpec (fromDeficit a) (fromDeficit a') := by
        refine ⟨δ, a ⟨0, by omega⟩, hδ_ne, ?_⟩
        intro j; simp only [fromDeficit, a']; field_simp [hδ_ne]; ring
      refine InFiveFamilies.of_affineEquiv haff ?_
      rcases hbif with ha'2_zero | ha'2_xxx
      · exact permutation_branch_classification hn2 R a' e' hblocks' ha'0 ha'1 ha'2_zero he'0 he'1
      · exact deficit_xxx_familyIII n hn a' (xxx_branch_classification hn2 R a' e' hblocks' ha'0 ha'1 ha'2_xxx)

end AllSpin
