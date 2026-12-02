import AllSpin.PhysicalTheorem1
import AllSpin.FamilyVSufficiency
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# AllSpin.FamilyVPhysical

Unconditional physical lift of **Family V** (`n = 6`, spin-3 `G₂` model) from the 10 sector-level
`BlockRC` proofs (`FamilyVSufficiency.familyV_all_sectors_blockRC`) to the full 343-dimensional
three-site Hilbert space `V_3^{\otimes 3}` (`PhysicalRC 6`), completing the **unconditional
physical Theorem 1** (necessity AND sufficiency for ALL FIVE families I–V and ALL `n = 2S ≥ 1`).
-/

open Matrix BigOperators Finset

namespace AllSpin

/-! ### 1. General 3-Site `SU(2)` Highest-Weight Completeness -/

lemma S3p_conjTranspose (n : ℕ) : (S3p n)ᴴ = S3m n := by
  unfold S3p S3m
  rw [conjTranspose_add, embed12_conjTranspose, S2p_conjTranspose]
  congr 1
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [conjTranspose_apply, op3, Matrix.of_apply]
  by_cases h1 : a = a' <;> by_cases h2 : b = b'
  · subst h1; subst h2
    have hSp := congrFun (congrFun (SpMat_conjTranspose n) c) c'
    simp only [conjTranspose_apply] at hSp
    simp [hSp]
  · simp [h1, h2, Ne.symm]
  · simp [h1, h2, Ne.symm]
  · simp [h1, h2, Ne.symm]

lemma S3p_S3m_comm (n : ℕ) : S3p n * S3m n - S3m n * S3p n = (2 : ℂ) • S3z n := by
  have h2 : S2p n * S2m n - S2m n * S2p n = (2 : ℂ) • S2z n := by
    unfold S2p S2m S2z
    simp only [Matrix.add_mul, Matrix.mul_add, kron_mul, Matrix.mul_one, Matrix.one_mul, smul_add]
    have hpm : SpMat n * SmMat n - SmMat n * SpMat n = (2 : ℂ) • SzMat n := comm_Sp_Sm n
    have hL : kron (SpMat n * SmMat n) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) -
        kron (SmMat n * SpMat n) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
        (2 : ℂ) • kron (SzMat n) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      have h := congrFun (congrFun hpm a) a'
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kron, Matrix.of_apply] at h ⊢
      linear_combination h * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) b b'
    have hR : kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (SpMat n * SmMat n) -
        kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (SmMat n * SpMat n) =
        (2 : ℂ) • kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (SzMat n) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      have h := congrFun (congrFun hpm b) b'
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kron, Matrix.of_apply] at h ⊢
      linear_combination (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) a a' * h
    rw [← hL, ← hR]; abel
  have hpm : SpMat n * SmMat n - SmMat n * SpMat n = (2 : ℂ) • SzMat n := comm_Sp_Sm n
  unfold S3p S3m S3z
  simp only [Matrix.add_mul, Matrix.mul_add, ← embed12_mul, op3_mul, smul_add]
  rw [embed12_comm_op3 n (S2p n) (SmMat n), ← embed12_comm_op3 n (S2m n) (SpMat n)]
  have h12 : embed12 n (S2p n * S2m n) - embed12 n (S2m n * S2p n) = (2 : ℂ) • embed12 n (S2z n) := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, embed12, Matrix.of_apply]
    by_cases hc : c = c'
    · subst hc; have := congrFun (congrFun h2 (a, b)) (a', b')
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
      simp [this]
    · simp [hc]
  have h3 : op3 n (SpMat n * SmMat n) - op3 n (SmMat n * SpMat n) = (2 : ℂ) • op3 n (SzMat n) := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, op3, Matrix.of_apply]
    by_cases ha : a = a' <;> by_cases hb : b = b'
    · subst ha; subst hb; have := congrFun (congrFun hpm c) c'
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
      simp [this]
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  rw [← h12, ← h3]; abel

lemma S3z_mulVec_apply (n : ℕ) (v : Site3 n → ℂ) (p : Site3 n) :
    (S3z n *ᵥ v) p = (((3 * (n : ℝ) / 2 - ((p.1.val + p.2.1.val + p.2.2.val : ℕ) : ℝ) : ℝ) : ℂ)) * v p := by
  rcases p with ⟨a, b, c⟩
  rw [S3z, add_mulVec, Pi.add_apply, embed12_mulVec_apply, op3_mulVec_apply]
  have h12 : (S2z n *ᵥ (fun q : Site2 n => v (q.1, q.2, c))) (a, b) =
      (((n : ℝ) - ((a.val + b.val : ℕ) : ℝ) : ℝ) : ℂ) * v (a, b, c) := by
    rw [S2z, add_mulVec, Pi.add_apply]
    simp only [mulVec, dotProduct, kron, Matrix.of_apply, SzMat, spinWeight, diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (a, b), Finset.sum_eq_single (a, b)]
    · simp only [↓reduceIte, mul_one, one_mul]; push_cast; ring
    · intro ⟨x1, x2⟩ _ hne; by_cases h1 : a = x1 <;> by_cases h2 : b = x2
      · exact absurd (Prod.ext h1.symm h2.symm) hne
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro ⟨x1, x2⟩ _ hne; by_cases h1 : a = x1 <;> by_cases h2 : b = x2
      · exact absurd (Prod.ext h1.symm h2.symm) hne
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h3 : ∑ c' : Fin (n + 1), SzMat n c c' * v (a, b, c') =
      (((n : ℝ) / 2 - (c.val : ℝ) : ℝ) : ℂ) * v (a, b, c) := by
    rw [Finset.sum_eq_single c]
    · simp [SzMat, spinWeight]
    · intro c' _ hne; simp [SzMat, Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h12, h3]; push_cast; ring

lemma S3z_mulVec_eq_iff (n d : ℕ) (v : Site3 n → ℂ) :
    S3z n *ᵥ v = (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) • v ↔
      ∀ p : Site3 n, p.1.val + p.2.1.val + p.2.2.val ≠ d → v p = 0 := by
  constructor
  · intro h p hp
    have h1 := congrFun h p
    rw [S3z_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h1
    have hne : (((3 * (n : ℝ) / 2 - ((p.1.val + p.2.1.val + p.2.2.val : ℕ) : ℝ) : ℝ) : ℂ)) -
        (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) ≠ 0 := by
      intro hz
      have hre := congrArg Complex.re hz
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
      have heq : ((p.1.val + p.2.1.val + p.2.2.val : ℕ) : ℝ) = (d : ℝ) := by linarith
      exact hp (by exact_mod_cast heq)
    have hmul : ((((3 * (n : ℝ) / 2 - ((p.1.val + p.2.1.val + p.2.2.val : ℕ) : ℝ) : ℝ) : ℂ)) -
        (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ))) * v p = 0 := by linear_combination h1
    exact (mul_eq_zero.mp hmul).resolve_left hne
  · intro h; ext p
    rw [S3z_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hp : p.1.val + p.2.1.val + p.2.2.val = d
    · rw [hp]
    · rw [h p hp, mul_zero, mul_zero]

lemma S3m_weight_shift (n d : ℕ) (w : Site3 n → ℂ)
    (hw : S3z n *ᵥ w = (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) • w) :
    S3z n *ᵥ (S3m n *ᵥ w) = (((3 * (n : ℝ) / 2 - ((d + 1 : ℕ) : ℝ) : ℝ) : ℂ)) • (S3m n *ᵥ w) := by
  rw [S3z_mulVec_eq_iff] at hw ⊢
  intro ⟨a, b, c⟩ hne
  rw [S3m, add_mulVec, Pi.add_apply, embed12_mulVec_apply, op3_mulVec_apply, S2m, add_mulVec, Pi.add_apply]
  have h1 : (kron (SmMat n) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ fun q : Site2 n => w (q.1, q.2, c)) (a, b) = 0 := by
    simp only [mulVec, dotProduct, kron, Matrix.of_apply, SmMat, transpose_apply, SpMat, Matrix.one_apply]
    apply Finset.sum_eq_zero; intro ⟨x1, x2⟩ _
    by_cases hA : x1.val + 1 = a.val <;> by_cases hB : b = x2
    · subst hB; rw [hw (x1, b, c) (by dsimp at hne ⊢; omega), mul_zero]
    · simp [hA, hB]
    · simp [hA, hB]
    · simp [hA, hB]
  have h2 : (kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (SmMat n) *ᵥ fun q : Site2 n => w (q.1, q.2, c)) (a, b) = 0 := by
    simp only [mulVec, dotProduct, kron, Matrix.of_apply, SmMat, transpose_apply, SpMat, Matrix.one_apply]
    apply Finset.sum_eq_zero; intro ⟨x1, x2⟩ _
    by_cases hA : a = x1 <;> by_cases hB : x2.val + 1 = b.val
    · subst hA; rw [hw (a, x2, c) (by dsimp at hne ⊢; omega), mul_zero]
    · simp [hA, hB]
    · simp [hA, hB]
    · simp [hA, hB]
  have h3 : ∑ c' : Fin (n + 1), SmMat n c c' * w (a, b, c') = 0 := by
    apply Finset.sum_eq_zero; intro c' _
    simp only [SmMat, transpose_apply, SpMat, Matrix.of_apply]
    by_cases hC : c'.val + 1 = c.val
    · rw [hw (a, b, c') (by dsimp at hne ⊢; omega), mul_zero]
    · simp [hC]
  rw [h1, h2, h3, add_zero, add_zero]

private lemma star_dot_self_re_nonneg {α : Type*} [Fintype α] (v : α → ℂ) :
    0 ≤ (star v ⬝ᵥ v).re := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  exact Finset.sum_nonneg (fun p _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

private lemma eq_zero_of_star_dot_self_re_eq_zero {α : Type*} [Fintype α] (v : α → ℂ)
    (h : (star v ⬝ᵥ v).re = 0) : v = 0 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add] at h
  ext p
  have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).mp h p (Finset.mem_univ p)
  have hre0 : (v p).re * (v p).re = 0 := by linarith [mul_self_nonneg (v p).re, mul_self_nonneg (v p).im]
  have him0 : (v p).im * (v p).im = 0 := by linarith [mul_self_nonneg (v p).re, mul_self_nonneg (v p).im]
  exact Complex.ext (mul_self_eq_zero.mp hre0) (mul_self_eq_zero.mp him0)


private lemma dotProduct_mulVec_conjTranspose {α : Type*} [Fintype α]
    (A : Matrix α α ℂ) (v w : α → ℂ) :
    star v ⬝ᵥ (A *ᵥ w) = star (Aᴴ *ᵥ v) ⬝ᵥ w := by
  simp only [dotProduct, mulVec, Pi.star_apply, conjTranspose_apply, star_sum, star_mul',
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

/-- **General 3-site `SU(2)` highest-weight completeness**:
Any matrix `M` on `V_S^{\otimes 3}` commuting with `S3p n`, `S3m n`, `S3z n` and annihilating
every highest-weight vector (`S3p *ᵥ v = 0`, `S3z *ᵥ v = (3n/2 - d) • v`, `2d ≤ 3n`) is `0`. -/
theorem su2_invariant3_eq_zero_of_hw (n : ℕ) (M : Matrix (Site3 n) (Site3 n) ℂ)
    (hMm : M * S3m n = S3m n * M)
    (hhw : ∀ (d : ℕ) (v : Site3 n → ℂ), 2 * d ≤ 3 * n →
      S3p n *ᵥ v = 0 →
      S3z n *ᵥ v = (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) • v →
      M *ᵥ v = 0) :
    M = 0 := by
  have hneg_hw : ∀ (d : ℕ) (v : Site3 n → ℂ), 3 * n < 2 * d →
      S3p n *ᵥ v = 0 →
      S3z n *ᵥ v = (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) • v →
      v = 0 := by
    intro d v hgt hSp hSz
    have hcomm := congrArg (fun A => star v ⬝ᵥ (A *ᵥ v)) (S3p_S3m_comm n)
    simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, hSz] at hcomm
    have hterm2 : star v ⬝ᵥ ((S3m n * S3p n) *ᵥ v) = 0 := by
      rw [← mulVec_mulVec, hSp, mulVec_zero, dotProduct_zero]
    have hterm1 : star v ⬝ᵥ ((S3p n * S3m n) *ᵥ v) = star (S3m n *ᵥ v) ⬝ᵥ (S3m n *ᵥ v) := by
      rw [← mulVec_mulVec, dotProduct_mulVec_conjTranspose, S3p_conjTranspose]
    rw [hterm1, hterm2, sub_zero] at hcomm
    have hre := congrArg Complex.re hcomm
    have hnonneg := star_dot_self_re_nonneg (S3m n *ᵥ v)
    have hvn := star_dot_self_re_nonneg v
    have hm_neg : 3 * (n : ℝ) / 2 - (d : ℝ) < 0 := by
      have : (3 * n : ℝ) < (2 * d : ℝ) := by exact_mod_cast hgt
      push_cast at this; linarith
    have hrhs_re : ((2 : ℂ) * ((((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) * (star v ⬝ᵥ v))).re =
        2 * (3 * (n : ℝ) / 2 - (d : ℝ)) * (star v ⬝ᵥ v).re := by
      have h1 : (2 : ℂ) * ((((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) * (star v ⬝ᵥ v)) =
          (((2 * (3 * (n : ℝ) / 2 - (d : ℝ)) : ℝ) : ℂ)) * (star v ⬝ᵥ v) := by push_cast; ring
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hrhs_re] at hre
    exact eq_zero_of_star_dot_self_re_eq_zero v (by nlinarith)
  have hW : ∀ (d : ℕ) (v : Site3 n → ℂ),
      S3z n *ᵥ v = (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) • v → M *ᵥ v = 0 := by
    intro d
    induction d with
    | zero =>
      intro v hv
      have hSp : S3p n *ᵥ v = 0 := by
        ext ⟨a, b, c⟩
        rw [S3p, add_mulVec, Pi.add_apply, Pi.zero_apply, embed12_mulVec_apply, op3_mulVec_apply,
            S2p, add_mulVec, Pi.add_apply]
        have hv0 := (S3z_mulVec_eq_iff n 0 v).mp hv
        have h1 : (kron (SpMat n) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ fun q : Site2 n => v (q.1, q.2, c)) (a, b) = 0 := by
          simp only [mulVec, dotProduct, kron, Matrix.of_apply, SpMat, Matrix.one_apply]
          apply Finset.sum_eq_zero; intro ⟨x1, x2⟩ _
          by_cases hA : a.val + 1 = x1.val
          · rw [hv0 (x1, x2, c) (by dsimp; omega), mul_zero]
          · simp [hA]
        have h2 : (kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (SpMat n) *ᵥ fun q : Site2 n => v (q.1, q.2, c)) (a, b) = 0 := by
          simp only [mulVec, dotProduct, kron, Matrix.of_apply, SpMat, Matrix.one_apply]
          apply Finset.sum_eq_zero; intro ⟨x1, x2⟩ _
          by_cases hB : b.val + 1 = x2.val
          · rw [hv0 (x1, x2, c) (by dsimp; omega), mul_zero]
          · simp [hB]
        have h3 : ∑ c' : Fin (n + 1), SpMat n c c' * v (a, b, c') = 0 := by
          apply Finset.sum_eq_zero; intro c' _
          simp only [SpMat, Matrix.of_apply]
          by_cases hC : c.val + 1 = c'.val
          · rw [hv0 (a, b, c') (by dsimp; omega), mul_zero]
          · simp [hC]
        rw [h1, h2, h3, add_zero, add_zero]
      exact hhw 0 v (by omega) hSp hv
    | succ d ih =>
      intro v hv
      let Wd : Submodule ℂ (EuclideanSpace ℂ (Site3 n)) :=
        { carrier := {x | S3z n *ᵥ x.ofLp = (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) • x.ofLp}
          add_mem' := fun {x y} hx hy => by
            change S3z n *ᵥ (x.ofLp + y.ofLp) = _
            rw [mulVec_add, hx, hy, ← smul_add]; rfl
          zero_mem' := by change S3z n *ᵥ 0 = _; simp
          smul_mem' := fun c {x} hx => by
            change S3z n *ᵥ (c • x.ofLp) = _
            rw [mulVec_smul, hx, smul_comm]; rfl }
      let LSm : EuclideanSpace ℂ (Site3 n) →ₗ[ℂ] EuclideanSpace ℂ (Site3 n) :=
        { toFun := fun x => WithLp.toLp 2 (S3m n *ᵥ x.ofLp)
          map_add' := fun x y => by ext p; simp [mulVec_add]
          map_smul' := fun c x => by ext p; simp [mulVec_smul] }
      let K : Submodule ℂ (EuclideanSpace ℂ (Site3 n)) := Wd.map LSm
      haveI : CompleteSpace K := FiniteDimensional.complete ℂ K
      let xim : EuclideanSpace ℂ (Site3 n) := K.starProjection (WithLp.toLp 2 v)
      let xorth : EuclideanSpace ℂ (Site3 n) := WithLp.toLp 2 v - xim
      have hxim_mem : xim ∈ K := Submodule.starProjection_apply_mem K (WithLp.toLp 2 v)
      have hxorth_mem : xorth ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (WithLp.toLp 2 v)
      rcases Submodule.mem_map.mp hxim_mem with ⟨wE, hwE, hLSm⟩
      let w : Site3 n → ℂ := wE.ofLp
      let vim : Site3 n → ℂ := xim.ofLp
      let vorth : Site3 n → ℂ := xorth.ofLp
      have hvim_eq : vim = S3m n *ᵥ w := by
        have := congrArg WithLp.ofLp hLSm.symm
        simpa [vim, w, LSm] using this
      have hv_split : v = vim + vorth := by
        ext p; change v p = xim.ofLp p + (WithLp.toLp 2 v - xim).ofLp p; simp
      have hvorth_W : S3z n *ᵥ vorth = (((3 * (n : ℝ) / 2 - ((d + 1 : ℕ) : ℝ) : ℝ) : ℂ)) • vorth := by
        have hvim_W : S3z n *ᵥ vim = (((3 * (n : ℝ) / 2 - ((d + 1 : ℕ) : ℝ) : ℝ) : ℂ)) • vim := by
          rw [hvim_eq]; exact S3m_weight_shift n d w hwE
        have hsub : vorth = v - vim := by rw [hv_split, add_sub_cancel_left]
        rw [hsub, mulVec_sub, hv, hvim_W, smul_sub]
      have hvorth_Sp : S3p n *ᵥ vorth = 0 := by
        have hSp_W : S3z n *ᵥ (S3p n *ᵥ vorth) = (((3 * (n : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) • (S3p n *ᵥ vorth) := by
          rw [S3z_mulVec_eq_iff] at hvorth_W ⊢
          intro ⟨a, b, c⟩ hne
          rw [S3p, add_mulVec, Pi.add_apply, embed12_mulVec_apply, op3_mulVec_apply, S2p, add_mulVec, Pi.add_apply]
          have h1 : (kron (SpMat n) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ fun q : Site2 n => vorth (q.1, q.2, c)) (a, b) = 0 := by
            simp only [mulVec, dotProduct, kron, Matrix.of_apply, SpMat, Matrix.one_apply]
            apply Finset.sum_eq_zero; intro ⟨x1, x2⟩ _
            by_cases hA : a.val + 1 = x1.val <;> by_cases hB : b = x2
            · subst hB; rw [hvorth_W (x1, b, c) (by dsimp at hne ⊢; omega), mul_zero]
            · simp [hA, hB]
            · simp [hA, hB]
            · simp [hA, hB]
          have h2 : (kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (SpMat n) *ᵥ fun q : Site2 n => vorth (q.1, q.2, c)) (a, b) = 0 := by
            simp only [mulVec, dotProduct, kron, Matrix.of_apply, SpMat, Matrix.one_apply]
            apply Finset.sum_eq_zero; intro ⟨x1, x2⟩ _
            by_cases hA : a = x1 <;> by_cases hB : b.val + 1 = x2.val
            · subst hA; rw [hvorth_W (a, x2, c) (by dsimp at hne ⊢; omega), mul_zero]
            · simp [hA, hB]
            · simp [hA, hB]
            · simp [hA, hB]
          have h3 : ∑ c' : Fin (n + 1), SpMat n c c' * vorth (a, b, c') = 0 := by
            apply Finset.sum_eq_zero; intro c' _
            simp only [SpMat, Matrix.of_apply]
            by_cases hC : c.val + 1 = c'.val
            · rw [hvorth_W (a, b, c') (by dsimp at hne ⊢; omega), mul_zero]
            · simp [hC]
          rw [h1, h2, h3, add_zero, add_zero]
        have hmem_K : LSm (WithLp.toLp 2 (S3p n *ᵥ vorth)) ∈ K :=
          Submodule.mem_map_of_mem (by change S3z n *ᵥ (S3p n *ᵥ vorth) = _; exact hSp_W)
        have hinner0 : @inner ℂ (EuclideanSpace ℂ (Site3 n)) _ (LSm (WithLp.toLp 2 (S3p n *ᵥ vorth))) xorth = 0 :=
          hxorth_mem _ hmem_K
        have hdot0 : star (S3m n *ᵥ (S3p n *ᵥ vorth)) ⬝ᵥ vorth = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner0
          simpa [LSm, vorth, dotProduct, mul_comm, mulVec_mulVec] using hinner0
        have hnorm0 : star (S3p n *ᵥ vorth) ⬝ᵥ (S3p n *ᵥ vorth) = 0 := by
          have hSmH : (S3m n)ᴴ = S3p n := by rw [← S3p_conjTranspose, conjTranspose_conjTranspose]
          have h1 : star (S3p n *ᵥ vorth) ⬝ᵥ (S3p n *ᵥ vorth) =
              star (S3m n *ᵥ (S3p n *ᵥ vorth)) ⬝ᵥ vorth := by
            have := dotProduct_mulVec_conjTranspose (S3p n) (S3p n *ᵥ vorth) vorth
            rw [S3p_conjTranspose] at this; exact this
          rw [h1, hdot0]
        exact eq_zero_of_star_dot_self_re_eq_zero _ (by rw [hnorm0]; simp)
      have hM_im : M *ᵥ vim = 0 := by
        rw [hvim_eq, mulVec_mulVec, hMm, ← mulVec_mulVec, ih w hwE, mulVec_zero]
      have hM_orth : M *ᵥ vorth = 0 := by
        by_cases hle : 2 * (d + 1) ≤ 3 * n
        · exact hhw (d + 1) vorth hle hvorth_Sp hvorth_W
        · rw [hneg_hw (d + 1) vorth (by omega) hvorth_Sp hvorth_W, mulVec_zero]
      rw [hv_split, mulVec_add, hM_im, hM_orth, add_zero]
  ext p q
  have hbasis : M *ᵥ Pi.single q (1 : ℂ) = 0 := by
    apply hW (q.1.val + q.2.1.val + q.2.2.val) (Pi.single q 1)
    rw [S3z_mulVec_eq_iff]
    intro r hr
    have hrq : r ≠ q := fun h => hr (by rw [h])
    simp [Pi.single_apply, hrq]
  have hp := congrFun hbasis p
  simpa [mulVec_single] using hp

/-! ### 2. Abstract Tridiagonal Double-Commutator `BlockRC` Equivalence -/

lemma blockRC_diag_sign_conj {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) (hs : ∀ i, s i * s i = 1) (a e : Fin m → ℝ)
    (hrc : BlockRC F a e) :
    BlockRC (diagonal s * F * diagonal s) a e := by
  let W := diagonal s
  have hW2 : W * W = 1 := by
    ext i j; simp only [W, diagonal_mul_diagonal, one_apply, diagonal_apply]
    by_cases hij : i = j <;> simp [hij, hs]
  have hWcomm : ∀ f : Fin m → ℝ, W * diagonal f = diagonal f * W := by
    intro f; ext i j; simp only [W, diagonal_mul_diagonal, diagonal_apply, mul_comm]
  have hWcomm_conj : ∀ f : Fin m → ℝ, (W * F * W) * diagonal f * (W * F * W) = W * (F * diagonal f * F) * W := by
    intro f
    calc (W * F * W) * diagonal f * (W * F * W)
        = W * F * (W * diagonal f * W) * F * W := by simp only [Matrix.mul_assoc]
      _ = W * F * (diagonal f * (W * W)) * F * W := by rw [hWcomm f]; simp only [Matrix.mul_assoc]
      _ = W * (F * diagonal f * F) * W := by rw [hW2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  unfold BlockRC reshetikhinD comm at hrc ⊢; dsimp only at hrc ⊢
  change (diagonal a * (W * F * W * diagonal a * (W * F * W)) - W * F * W * diagonal a * (W * F * W) * diagonal a) * (diagonal a + W * F * W * diagonal a * (W * F * W)) - (diagonal a + W * F * W * diagonal a * (W * F * W)) * (diagonal a * (W * F * W * diagonal a * (W * F * W)) - W * F * W * diagonal a * (W * F * W) * diagonal a) = W * F * W * diagonal e * (W * F * W) - diagonal e
  rw [hWcomm_conj a, hWcomm_conj e]
  set A := diagonal a
  set B := F * A * F
  set E := diagonal e
  have hWA : W * A * W = A := by rw [hWcomm a, Matrix.mul_assoc, hW2, Matrix.mul_one]
  have hWE : W * E * W = E := by rw [hWcomm e, Matrix.mul_assoc, hW2, Matrix.mul_one]
  have hconj : ∀ X Y : Matrix (Fin m) (Fin m) ℝ, (W * X * W) * (W * Y * W) = W * (X * Y) * W := by
    intro X Y
    calc (W * X * W) * (W * Y * W) = W * X * (W * W) * Y * W := by simp only [Matrix.mul_assoc]
      _ = W * (X * Y) * W := by rw [hW2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hsub : ∀ X Y : Matrix (Fin m) (Fin m) ℝ, W * X * W - W * Y * W = W * (X - Y) * W := by
    intro X Y; rw [Matrix.mul_sub, Matrix.sub_mul]
  have hadd : ∀ X Y : Matrix (Fin m) (Fin m) ℝ, W * X * W + W * Y * W = W * (X + Y) * W := by
    intro X Y; rw [Matrix.mul_add, Matrix.add_mul]
  conv_lhs =>
    rw [show A = W * A * W from hWA.symm]
  simp only [hconj, hadd, hsub]
  rw [hrc, Matrix.mul_sub, Matrix.sub_mul, hWE]

theorem blockRC_of_tridiag_double_comm {m : ℕ} (jmin : ℕ) (K : ℝ)
    (F₁ F₂ : SymmInvolution m)
    (hdiag : ∀ r : Fin m,
      (F₁.mat * diagonal (fun i : Fin m => (((jmin + i.val) * (jmin + i.val + 1) : ℕ) : ℝ)) * F₁.mat) r r =
      (F₂.mat * diagonal (fun i : Fin m => (((jmin + i.val) * (jmin + i.val + 1) : ℕ) : ℝ)) * F₂.mat) r r)
    (htri1 : ∀ r s : Fin m, r.val + 1 < s.val ∨ s.val + 1 < r.val →
      (F₁.mat * diagonal (fun i : Fin m => (((jmin + i.val) * (jmin + i.val + 1) : ℕ) : ℝ)) * F₁.mat) r s = 0)
    (htri2 : ∀ r s : Fin m, r.val + 1 < s.val ∨ s.val + 1 < r.val →
      (F₂.mat * diagonal (fun i : Fin m => (((jmin + i.val) * (jmin + i.val + 1) : ℕ) : ℝ)) * F₂.mat) r s = 0)
    (hdc1 : ∀ r : Fin m,
      let D := diagonal (fun i : Fin m => (((jmin + i.val) * (jmin + i.val + 1) : ℕ) : ℝ))
      let T := F₁.mat * D * F₁.mat
      (T * T * D - (2 : ℝ) • (T * D * T) + D * T * T) r r =
        4 * T r r * D r r + 2 * (T * T) r r - 2 * K * T r r)
    (hdc2 : ∀ r : Fin m,
      let D := diagonal (fun i : Fin m => (((jmin + i.val) * (jmin + i.val + 1) : ℕ) : ℝ))
      let T := F₂.mat * D * F₂.mat
      (T * T * D - (2 : ℝ) • (T * D * T) + D * T * T) r r =
        4 * T r r * D r r + 2 * (T * T) r r - 2 * K * T r r)
    (a e : Fin m → ℝ) :
    BlockRC F₁.mat a e → BlockRC F₂.mat a e := by
  intro hrc1
  let d : Fin m → ℝ := fun i => (((jmin + i.val) * (jmin + i.val + 1) : ℕ) : ℝ)
  let D : Matrix (Fin m) (Fin m) ℝ := diagonal d
  let T₁ : Matrix (Fin m) (Fin m) ℝ := F₁.mat * D * F₁.mat
  let T₂ : Matrix (Fin m) (Fin m) ℝ := F₂.mat * D * F₂.mat
  have hT1_symm : T₁ᵀ = T₁ := by
    dsimp only [T₁]; rw [transpose_mul, transpose_mul, F₁.symm, diagonal_transpose, Matrix.mul_assoc]
  have hT2_symm : T₂ᵀ = T₂ := by
    dsimp only [T₂]; rw [transpose_mul, transpose_mul, F₂.symm, diagonal_transpose, Matrix.mul_assoc]
  have hexp : ∀ (T : Matrix (Fin m) (Fin m) ℝ), Tᵀ = T →
      ∀ r : Fin m,
        (T * T * D - (2 : ℝ) • (T * D * T) + D * T * T) r r - 2 * (T * T) r r =
        2 * ∑ s : Fin m, (T r s) ^ 2 * (d r - d s - 1) := by
    intro T hTs r
    have hTij : ∀ i j, T j i = T i j := fun i j => by
      have := congrFun (congrFun hTs i) j; simpa [transpose_apply] using this
    have hDTT : (D * T * T) r r = d r * (T * T) r r := by
      rw [Matrix.mul_assoc, Matrix.diagonal_mul]
    have hTTD : (T * T * D) r r = (T * T) r r * d r := by
      rw [Matrix.mul_diagonal]
    have hTDT : (T * D * T) r r = ∑ s : Fin m, T r s * d s * T s r := by
      rw [Matrix.mul_apply]; apply Finset.sum_congr rfl; intro s _; rw [Matrix.mul_diagonal]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hTTD, hDTT, hTDT]
    rw [Matrix.mul_apply]
    simp only [hTij _ r, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro s _; ring
  have hoff_sq : ∀ (k : ℕ) (hk : k + 1 < m),
      (T₁ ⟨k, by omega⟩ ⟨k + 1, hk⟩) ^ 2 = (T₂ ⟨k, by omega⟩ ⟨k + 1, hk⟩) ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      let r0 : Fin m := ⟨0, by omega⟩
      let r1 : Fin m := ⟨1, hk⟩
      have h1 : (T₁ * T₁ * D - (2 : ℝ) • (T₁ * D * T₁) + D * T₁ * T₁) r0 r0 - 2 * (T₁ * T₁) r0 r0 =
          4 * T₁ r0 r0 * d r0 - 2 * K * T₁ r0 r0 := by
        have h := hdc1 r0
        have hDr : D r0 r0 = d r0 := by simp [D]
        change (T₁ * T₁ * D - (2 : ℝ) • (T₁ * D * T₁) + D * T₁ * T₁) r0 r0 =
          4 * T₁ r0 r0 * D r0 r0 + 2 * (T₁ * T₁) r0 r0 - 2 * K * T₁ r0 r0 at h
        rw [hDr] at h; linarith
      have h2 : (T₂ * T₂ * D - (2 : ℝ) • (T₂ * D * T₂) + D * T₂ * T₂) r0 r0 - 2 * (T₂ * T₂) r0 r0 =
          4 * T₂ r0 r0 * d r0 - 2 * K * T₂ r0 r0 := by
        have h := hdc2 r0
        have hDr : D r0 r0 = d r0 := by simp [D]
        change (T₂ * T₂ * D - (2 : ℝ) • (T₂ * D * T₂) + D * T₂ * T₂) r0 r0 =
          4 * T₂ r0 r0 * D r0 r0 + 2 * (T₂ * T₂) r0 r0 - 2 * K * T₂ r0 r0 at h
        rw [hDr] at h; linarith
      rw [hexp T₁ hT1_symm r0] at h1
      rw [hexp T₂ hT2_symm r0] at h2
      have hsum_eq : ∀ (T : Matrix (Fin m) (Fin m) ℝ),
          (∀ r s : Fin m, r.val + 1 < s.val ∨ s.val + 1 < r.val → T r s = 0) →
          ∑ s : Fin m, (T r0 s) ^ 2 * (d r0 - d s - 1) =
            -(T r0 r0) ^ 2 + (T r0 r1) ^ 2 * (d r0 - d r1 - 1) := by
        intro T htri
        have hpair : ∑ s : Fin m, (T r0 s) ^ 2 * (d r0 - d s - 1) =
            ∑ s ∈ ({r0, r1} : Finset (Fin m)), (T r0 s) ^ 2 * (d r0 - d s - 1) := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro s _ hs
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
          have hgt : r0.val + 1 < s.val := by
            have h0 : s.val ≠ 0 := fun h => hs.1 (Fin.ext h)
            have h1 : s.val ≠ 1 := fun h => hs.2 (Fin.ext h)
            dsimp [r0]; omega
          rw [htri r0 s (Or.inl hgt)]; ring
        rw [hpair, Finset.sum_pair (show r0 ≠ r1 by intro h; have := congrArg Fin.val h; dsimp [r0, r1] at this; omega)]
        ring
      rw [hsum_eq T₁ htri1] at h1
      rw [hsum_eq T₂ htri2] at h2
      have hd_eq : T₁ r0 r0 = T₂ r0 r0 := hdiag r0
      have hcoeff_ne : d r0 - d r1 - 1 ≠ 0 := by
        dsimp only [d, r0, r1]; push_cast; linarith
      have hmul : ((T₁ r0 r1) ^ 2 - (T₂ r0 r1) ^ 2) * (d r0 - d r1 - 1) = 0 := by
        rw [hd_eq] at h1; linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hcoeff_ne)
    | succ k ih =>
      intro hk
      let rm : Fin m := ⟨k, by omega⟩
      let r0 : Fin m := ⟨k + 1, by omega⟩
      let r1 : Fin m := ⟨k + 2, hk⟩
      have hprev := ih (by omega)
      have h1 : (T₁ * T₁ * D - (2 : ℝ) • (T₁ * D * T₁) + D * T₁ * T₁) r0 r0 - 2 * (T₁ * T₁) r0 r0 =
          4 * T₁ r0 r0 * d r0 - 2 * K * T₁ r0 r0 := by
        have h := hdc1 r0
        have hDr : D r0 r0 = d r0 := by simp [D]
        change (T₁ * T₁ * D - (2 : ℝ) • (T₁ * D * T₁) + D * T₁ * T₁) r0 r0 =
          4 * T₁ r0 r0 * D r0 r0 + 2 * (T₁ * T₁) r0 r0 - 2 * K * T₁ r0 r0 at h
        rw [hDr] at h; linarith
      have h2 : (T₂ * T₂ * D - (2 : ℝ) • (T₂ * D * T₂) + D * T₂ * T₂) r0 r0 - 2 * (T₂ * T₂) r0 r0 =
          4 * T₂ r0 r0 * d r0 - 2 * K * T₂ r0 r0 := by
        have h := hdc2 r0
        have hDr : D r0 r0 = d r0 := by simp [D]
        change (T₂ * T₂ * D - (2 : ℝ) • (T₂ * D * T₂) + D * T₂ * T₂) r0 r0 =
          4 * T₂ r0 r0 * D r0 r0 + 2 * (T₂ * T₂) r0 r0 - 2 * K * T₂ r0 r0 at h
        rw [hDr] at h; linarith
      rw [hexp T₁ hT1_symm r0] at h1
      rw [hexp T₂ hT2_symm r0] at h2
      have hsum_eq : ∀ (T : Matrix (Fin m) (Fin m) ℝ),
          (∀ r s : Fin m, r.val + 1 < s.val ∨ s.val + 1 < r.val → T r s = 0) →
          ∑ s : Fin m, (T r0 s) ^ 2 * (d r0 - d s - 1) =
            (T r0 rm) ^ 2 * (d r0 - d rm - 1) - (T r0 r0) ^ 2 + (T r0 r1) ^ 2 * (d r0 - d r1 - 1) := by
        intro T htri
        have htri3 : ∑ s : Fin m, (T r0 s) ^ 2 * (d r0 - d s - 1) =
            ∑ s ∈ ({rm, r0, r1} : Finset (Fin m)), (T r0 s) ^ 2 * (d r0 - d s - 1) := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro s _ hs
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
          have hfar : r0.val + 1 < s.val ∨ s.val + 1 < r0.val := by
            have hm' : s.val ≠ k := fun h => hs.1 (Fin.ext h)
            have h0' : s.val ≠ k + 1 := fun h => hs.2.1 (Fin.ext h)
            have h1' : s.val ≠ k + 2 := fun h => hs.2.2 (Fin.ext h)
            dsimp [r0]; omega
          rw [htri r0 s hfar]; ring
        rw [htri3, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; constructor <;> (intro h; have := congrArg Fin.val h; dsimp [rm, r0, r1] at this; omega)),
            Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp [r0, r1] at this; omega)]
        ring
      rw [hsum_eq T₁ htri1] at h1
      rw [hsum_eq T₂ htri2] at h2
      have hsym1 : T₁ r0 rm = T₁ rm r0 := by have := congrFun (congrFun hT1_symm rm) r0; simpa [transpose_apply] using this
      have hsym2 : T₂ r0 rm = T₂ rm r0 := by have := congrFun (congrFun hT2_symm rm) r0; simpa [transpose_apply] using this
      rw [hsym1] at h1; rw [hsym2] at h2
      have hd_eq : T₁ r0 r0 = T₂ r0 r0 := hdiag r0
      have hcoeff_ne : d r0 - d r1 - 1 ≠ 0 := by
        dsimp only [d, r0, r1]; push_cast; linarith
      have hmul : ((T₁ r0 r1) ^ 2 - (T₂ r0 r1) ^ 2) * (d r0 - d r1 - 1) = 0 := by
        rw [hd_eq, hprev] at h1; linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hcoeff_ne)
  let u_nat : ℕ → ℝ := Nat.rec 1 (fun k prev =>
    if hk : k + 1 < m then
      if T₁ ⟨k, by omega⟩ ⟨k + 1, hk⟩ = T₂ ⟨k, by omega⟩ ⟨k + 1, hk⟩ then prev else -prev
    else prev)
  have hu_sq : ∀ k, u_nat k * u_nat k = 1 := by
    intro k; induction k with
    | zero => simp [u_nat]
    | succ k ih =>
      dsimp only [u_nat]; split_ifs <;> linarith
  let u : Fin m → ℝ := fun i => u_nat i.val
  have hu_T : diagonal u * T₁ * diagonal u = T₂ := by
    ext r s
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hrs : r = s
    · subst hrs; rw [show u r * T₁ r r * u r = (u r * u r) * T₁ r r by ring, hu_sq r.val, one_mul]; exact hdiag r
    · by_cases h1 : r.val + 1 = s.val
      · have hs_eq : s = ⟨r.val + 1, by omega⟩ := Fin.ext h1.symm
        have hu_step : u r * u s = if T₁ r s = T₂ r s then 1 else -1 := by
          dsimp only [u]
          rw [show s.val = r.val + 1 from h1.symm]
          change u_nat r.val * (if hk : r.val + 1 < m then
            if T₁ ⟨r.val, by omega⟩ ⟨r.val + 1, hk⟩ = T₂ ⟨r.val, by omega⟩ ⟨r.val + 1, hk⟩ then u_nat r.val else -u_nat r.val
            else u_nat r.val) = _
          rw [dif_pos (by omega)]
          have heq_idx : (T₁ ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ = T₂ ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩) ↔ (T₁ r s = T₂ r s) := by
            rw [← hs_eq]
          by_cases hsign : T₁ r s = T₂ r s
          · rw [if_pos (heq_idx.mpr hsign), if_pos hsign, hu_sq r.val]
          · rw [if_neg (mt heq_idx.mp hsign), if_neg hsign]; linarith [hu_sq r.val]
        have hsq : T₁ r s ^ 2 = T₂ r s ^ 2 := by
          have := hoff_sq r.val (by omega); rwa [← hs_eq] at this
        have hpm : T₁ r s = T₂ r s ∨ T₁ r s = -T₂ r s := by
          have : (T₁ r s - T₂ r s) * (T₁ r s + T₂ r s) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
        calc u r * T₁ r s * u s = (u r * u s) * T₁ r s := by ring
          _ = T₂ r s := by
            rw [hu_step]
            rcases hpm with h | h
            · rw [if_pos h, one_mul, h]
            · by_cases h0 : T₁ r s = T₂ r s
              · rw [if_pos h0, one_mul, h0]
              · rw [if_neg h0]; linarith
      · by_cases h2 : s.val + 1 = r.val
        · have hr_eq : r = ⟨s.val + 1, by omega⟩ := Fin.ext h2.symm
          have hsym1 : T₁ r s = T₁ s r := by have := congrFun (congrFun hT1_symm s) r; simpa [transpose_apply] using this
          have hsym2 : T₂ r s = T₂ s r := by have := congrFun (congrFun hT2_symm s) r; simpa [transpose_apply] using this
          have hu_step : u s * u r = if T₁ s r = T₂ s r then 1 else -1 := by
            dsimp only [u]
            rw [show r.val = s.val + 1 from h2.symm]
            change u_nat s.val * (if hk : s.val + 1 < m then
              if T₁ ⟨s.val, by omega⟩ ⟨s.val + 1, hk⟩ = T₂ ⟨s.val, by omega⟩ ⟨s.val + 1, hk⟩ then u_nat s.val else -u_nat s.val
              else u_nat s.val) = _
            rw [dif_pos (by omega)]
            have heq_idx : (T₁ ⟨s.val, by omega⟩ ⟨s.val + 1, by omega⟩ = T₂ ⟨s.val, by omega⟩ ⟨s.val + 1, by omega⟩) ↔ (T₁ s r = T₂ s r) := by
              rw [← hr_eq]
            by_cases hsign : T₁ s r = T₂ s r
            · rw [if_pos (heq_idx.mpr hsign), if_pos hsign, hu_sq s.val]
            · rw [if_neg (mt heq_idx.mp hsign), if_neg hsign]; linarith [hu_sq s.val]
          have hsq : T₁ s r ^ 2 = T₂ s r ^ 2 := by
            have := hoff_sq s.val (by omega); rwa [← hr_eq] at this
          have hpm : T₁ s r = T₂ s r ∨ T₁ s r = -T₂ s r := by
            have : (T₁ s r - T₂ s r) * (T₁ s r + T₂ s r) = 0 := by linarith
            rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
          calc u r * T₁ r s * u s = (u s * u r) * T₁ s r := by rw [hsym1]; ring
            _ = T₂ r s := by
              rw [hu_step, hsym2]
              rcases hpm with h | h
              · rw [if_pos h, one_mul, h]
              · by_cases h0 : T₁ s r = T₂ s r
                · rw [if_pos h0, one_mul, h0]
                · rw [if_neg h0]; linarith
        · have hfar : r.val + 1 < s.val ∨ s.val + 1 < r.val := by
            have : r.val ≠ s.val := fun h => hrs (Fin.ext h); omega
          have h1 : T₁ r s = 0 := htri1 r s hfar; have h2 : T₂ r s = 0 := htri2 r s hfar; rw [h1, h2]; ring
  let U := diagonal u
  have hU2 : U * U = 1 := by
    ext i j; simp only [U, diagonal_mul_diagonal, one_apply, diagonal_apply]
    by_cases hij : i = j <;> simp [hij, u, hu_sq]
  have hUcommD : U * D = D * U := by
    ext i j; simp only [U, D, diagonal_mul_diagonal, diagonal_apply, mul_comm]
  let F₁' := U * F₁.mat * U
  have hF1'_sq : F₁' * F₁' = 1 := by
    calc (U * F₁.mat * U) * (U * F₁.mat * U)
        = U * F₁.mat * (U * U) * F₁.mat * U := by simp only [Matrix.mul_assoc]
      _ = U * (F₁.mat * F₁.mat) * U := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [F₁.sq, Matrix.mul_one, hU2]
  have hF1'_symm : F₁'ᵀ = F₁' := by
    dsimp only [F₁']; rw [transpose_mul, transpose_mul, diagonal_transpose, F₁.symm, Matrix.mul_assoc]
  have hF1'_D : F₁' * D * F₁' = F₂.mat * D * F₂.mat := by
    calc F₁' * D * F₁' = U * F₁.mat * (U * D * U) * F₁.mat * U := by simp only [F₁', Matrix.mul_assoc]
      _ = U * F₁.mat * (D * (U * U)) * F₁.mat * U := by rw [hUcommD]; simp only [Matrix.mul_assoc]
      _ = U * T₁ * U := by rw [hU2, Matrix.mul_one]; simp only [T₁, Matrix.mul_assoc]
      _ = T₂ := hu_T
  let S := F₂.mat * F₁'
  have hSD : S * D = D * S := by
    calc (F₂.mat * F₁') * D = F₂.mat * (F₁' * D * F₁') * F₁' := by
            simp only [Matrix.mul_assoc]; rw [hF1'_sq, Matrix.mul_one]
      _ = F₂.mat * (F₂.mat * D * F₂.mat) * F₁' := by rw [hF1'_D]
      _ = (F₂.mat * F₂.mat) * D * (F₂.mat * F₁') := by simp only [Matrix.mul_assoc]
      _ = D * S := by rw [F₂.sq, Matrix.one_mul]
  have hS_diag : ∀ i j : Fin m, i ≠ j → S i j = 0 := by
    intro i j hij
    have h1 := congrFun (congrFun hSD i) j
    dsimp only [D] at h1
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    have hd_ne : d i ≠ d j := by
      dsimp only [d]; intro h
      have hN : (jmin + i.val) * (jmin + i.val + 1) = (jmin + j.val) * (jmin + j.val + 1) := by exact_mod_cast h
      have hij_v : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
      rcases lt_or_gt_of_ne hij_v with hlt | hgt <;> nlinarith
    have hmul : S i j * (d j - d i) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (Ne.symm hd_ne))
  have hS_eq : S = diagonal (fun i => S i i) := by
    ext i j; simp only [diagonal_apply]; by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hS_diag i j hij]
  have hS_sq : ∀ i : Fin m, S i i * S i i = 1 := by
    have hSTS : Sᵀ * S = 1 := by
      calc (F₂.mat * F₁')ᵀ * (F₂.mat * F₁') = F₁'ᵀ * F₂.matᵀ * (F₂.mat * F₁') := by rw [transpose_mul]
        _ = F₁' * (F₂.mat * F₂.mat) * F₁' := by rw [hF1'_symm, F₂.symm]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [F₂.sq, Matrix.mul_one, hF1'_sq]
    intro i
    have h1 := congrFun (congrFun hSTS i) i
    rw [hS_eq, diagonal_transpose, diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq] at h1
    exact h1
  have hF2_eq : F₂.mat = S * F₁' := by
    dsimp only [S]; rw [Matrix.mul_assoc, hF1'_sq, Matrix.mul_one]
  have hF2_eq' : F₂.mat = F₁' * S := by
    have h := congrArg Matrix.transpose hF2_eq
    rw [F₂.symm, transpose_mul, hF1'_symm, hS_eq, diagonal_transpose, ← hS_eq] at h
    exact h
  have hrc1' : BlockRC F₁' a e := blockRC_diag_sign_conj F₁.mat u (fun i => hu_sq i.val) a e hrc1
  have hF2_conj : ∀ f : Fin m → ℝ, F₂.mat * diagonal f * F₂.mat =
      diagonal (fun i => S i i) * (F₁' * diagonal f * F₁') * diagonal (fun i => S i i) := by
    intro f
    calc F₂.mat * diagonal f * F₂.mat = (S * F₁') * diagonal f * (F₁' * S) := by
            congr 1; congr 1
      _ = S * (F₁' * diagonal f * F₁') * S := by simp only [Matrix.mul_assoc]
      _ = diagonal (fun i => S i i) * (F₁' * diagonal f * F₁') * diagonal (fun i => S i i) := by rw [← hS_eq]
  let W := diagonal (fun i => S i i)
  have hW2 : W * W = 1 := by
    ext i j; simp only [W, diagonal_mul_diagonal, one_apply, diagonal_apply]
    by_cases hij : i = j <;> simp [hij, hS_sq]
  have hWcomm : ∀ f : Fin m → ℝ, W * diagonal f = diagonal f * W := by
    intro f; ext i j; simp only [W, diagonal_mul_diagonal, diagonal_apply, mul_comm]
  have hWA : W * diagonal a * W = diagonal a := by rw [hWcomm a, Matrix.mul_assoc, hW2, Matrix.mul_one]
  have hWE : W * diagonal e * W = diagonal e := by rw [hWcomm e, Matrix.mul_assoc, hW2, Matrix.mul_one]
  have hconj : ∀ X Y : Matrix (Fin m) (Fin m) ℝ, (W * X * W) * (W * Y * W) = W * (X * Y) * W := by
    intro X Y
    calc (W * X * W) * (W * Y * W) = W * X * (W * W) * Y * W := by simp only [Matrix.mul_assoc]
      _ = W * (X * Y) * W := by rw [hW2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hsub : ∀ X Y : Matrix (Fin m) (Fin m) ℝ, W * X * W - W * Y * W = W * (X - Y) * W := by
    intro X Y; rw [Matrix.mul_sub, Matrix.sub_mul]
  have hadd : ∀ X Y : Matrix (Fin m) (Fin m) ℝ, W * X * W + W * Y * W = W * (X + Y) * W := by
    intro X Y; rw [Matrix.mul_add, Matrix.add_mul]
  unfold BlockRC reshetikhinD comm at hrc1' ⊢; dsimp only at hrc1' ⊢
  rw [hF2_conj a, hF2_conj e]
  set A := diagonal a
  set B₁ := F₁' * A * F₁'
  change ((A * (W * B₁ * W) - (W * B₁ * W) * A) * (A + W * B₁ * W) -
      (A + W * B₁ * W) * (A * (W * B₁ * W) - (W * B₁ * W) * A)) =
      W * (F₁' * diagonal e * F₁') * W - diagonal e
  conv_lhs => rw [show A = W * A * W from hWA.symm]
  simp only [hconj, hadd, hsub]
  rw [hrc1', Matrix.mul_sub, Matrix.sub_mul, hWE]

lemma intFactor_tridiag_double_comm {m : ℕ} (jmin : ℕ) (K : ℕ) (Dw : ℤ)
    (wZ : Fin m → ℤ) (MZ : Matrix (Fin m) (Fin m) ℤ)
    (hDw : 0 < Dw) (hw : ∀ i, 0 < wZ i)
    (hTZ : ∀ r s : Fin m,
      let dZ : Fin m → ℤ := fun i => ((jmin : ℤ) + i.val) * ((jmin : ℤ) + i.val + 1)
      let TZ : Fin m → Fin m → ℤ := fun r s =>
        sumZ (fun k => if hk : k < m then MZ r ⟨k, hk⟩ * wZ ⟨k, hk⟩ * dZ ⟨k, hk⟩ * MZ ⟨k, hk⟩ s else 0) m
      (r = s → 2 * wZ r * TZ r r = Dw ^ 2 * ((K : ℤ) - dZ r)) ∧
      (r.val + 1 < s.val ∨ s.val + 1 < r.val → TZ r s = 0))
    (hdcZ : ∀ r : Fin m,
      let dZ : Fin m → ℤ := fun i => ((jmin : ℤ) + i.val) * ((jmin : ℤ) + i.val + 1)
      let TZ : Fin m → Fin m → ℤ := fun r s =>
        sumZ (fun k => if hk : k < m then MZ r ⟨k, hk⟩ * wZ ⟨k, hk⟩ * dZ ⟨k, hk⟩ * MZ ⟨k, hk⟩ s else 0) m
      let T2Z : Fin m → ℤ := fun r =>
        sumZ (fun s => if hs : s < m then TZ r ⟨s, hs⟩ * wZ ⟨s, hs⟩ * TZ ⟨s, hs⟩ r else 0) m
      let TDTZ : Fin m → ℤ := fun r =>
        sumZ (fun s => if hs : s < m then TZ r ⟨s, hs⟩ * wZ ⟨s, hs⟩ * dZ ⟨s, hs⟩ * TZ ⟨s, hs⟩ r else 0) m
      2 * wZ r * (dZ r * T2Z r - TDTZ r) =
        Dw ^ 2 * (4 * wZ r * TZ r r * dZ r - 2 * (K : ℤ) * wZ r * TZ r r) + 2 * wZ r * T2Z r) :
    let F := intFactorMat Dw wZ MZ
    let D := diagonal (fun i : Fin m => (((jmin + i.val) * (jmin + i.val + 1) : ℕ) : ℝ))
    let T := F * D * F
    (∀ r : Fin m, T r r = ((K : ℝ) - (((jmin + r.val) * (jmin + r.val + 1) : ℕ) : ℝ)) / 2) ∧
    (∀ r s : Fin m, r.val + 1 < s.val ∨ s.val + 1 < r.val → T r s = 0) ∧
    (∀ r : Fin m, (T * T * D - (2 : ℝ) • (T * D * T) + D * T * T) r r =
      4 * T r r * D r r + 2 * (T * T) r r - 2 * (K : ℝ) * T r r) := by
  intro F D T
  have hDwR : (0 : ℝ) < (Dw : ℝ) := Int.cast_pos.mpr hDw
  have hwR : ∀ i, (0 : ℝ) < (wZ i : ℝ) := fun i => Int.cast_pos.mpr (hw i)
  have hDw_ne : (Dw : ℝ) ≠ 0 := ne_of_gt hDwR
  let dZ : Fin m → ℤ := fun i => ((jmin : ℤ) + i.val) * ((jmin : ℤ) + i.val + 1)
  let TZ : Fin m → Fin m → ℤ := fun r s =>
    sumZ (fun k => if hk : k < m then MZ r ⟨k, hk⟩ * wZ ⟨k, hk⟩ * dZ ⟨k, hk⟩ * MZ ⟨k, hk⟩ s else 0) m
  have hd_cast : ∀ i : Fin m, (((jmin + i.val) * (jmin + i.val + 1) : ℕ) : ℝ) = (dZ i : ℝ) := by
    intro i; dsimp only [dZ]; push_cast; ring
  have hT_entry : ∀ r s : Fin m,
      T r s = Real.sqrt ((wZ r : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ s : ℝ) / (Dw : ℝ)) *
        ((TZ r s : ℝ) / (Dw : ℝ)) := by
    intro r s
    dsimp only [T, F, D, intFactorMat]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
    have hsum : (∑ k : Fin m,
        Real.sqrt ((wZ r : ℝ) / (Dw : ℝ)) * (MZ r k : ℝ) * Real.sqrt ((wZ k : ℝ) / (Dw : ℝ)) *
          (((jmin + k.val) * (jmin + k.val + 1) : ℕ) : ℝ) *
          (Real.sqrt ((wZ k : ℝ) / (Dw : ℝ)) * (MZ k s : ℝ) * Real.sqrt ((wZ s : ℝ) / (Dw : ℝ)))) =
        Real.sqrt ((wZ r : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ s : ℝ) / (Dw : ℝ)) *
          ((∑ k : Fin m, (MZ r k : ℝ) * (wZ k : ℝ) * (dZ k : ℝ) * (MZ k s : ℝ)) / (Dw : ℝ)) := by
      rw [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [hd_cast k]
      have hsq : Real.sqrt ((wZ k : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ k : ℝ) / (Dw : ℝ)) =
          (wZ k : ℝ) / (Dw : ℝ) := Real.mul_self_sqrt (div_nonneg (le_of_lt (hwR k)) (le_of_lt hDwR))
      calc Real.sqrt ((wZ r : ℝ) / (Dw : ℝ)) * (MZ r k : ℝ) * Real.sqrt ((wZ k : ℝ) / (Dw : ℝ)) * (dZ k : ℝ) *
            (Real.sqrt ((wZ k : ℝ) / (Dw : ℝ)) * (MZ k s : ℝ) * Real.sqrt ((wZ s : ℝ) / (Dw : ℝ)))
          = Real.sqrt ((wZ r : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ s : ℝ) / (Dw : ℝ)) *
            (MZ r k : ℝ) * (Real.sqrt ((wZ k : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ k : ℝ) / (Dw : ℝ))) *
            (dZ k : ℝ) * (MZ k s : ℝ) := by ring
        _ = Real.sqrt ((wZ r : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ s : ℝ) / (Dw : ℝ)) *
            (MZ r k : ℝ) * ((wZ k : ℝ) / (Dw : ℝ)) * (dZ k : ℝ) * (MZ k s : ℝ) := by rw [hsq]
        _ = Real.sqrt ((wZ r : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ s : ℝ) / (Dw : ℝ)) *
            ((MZ r k : ℝ) * (wZ k : ℝ) * (dZ k : ℝ) * (MZ k s : ℝ) / (Dw : ℝ)) := by ring
    have hsumZ : (TZ r s : ℝ) = ∑ k : Fin m, (MZ r k : ℝ) * (wZ k : ℝ) * (dZ k : ℝ) * (MZ k s : ℝ) := by
      dsimp only [TZ]
      rw [sumZ_eq_finset (f := fun k : Fin m => MZ r k * wZ k * dZ k * MZ k s)]
      push_cast; rfl
    rw [← hsumZ] at hsum; exact hsum
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [hT_entry r r, hd_cast r]
    have hsq : Real.sqrt ((wZ r : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ r : ℝ) / (Dw : ℝ)) =
        (wZ r : ℝ) / (Dw : ℝ) := Real.mul_self_sqrt (div_nonneg (le_of_lt (hwR r)) (le_of_lt hDwR))
    rw [hsq]
    have h1 := congrArg (Int.cast : ℤ → ℝ) ((hTZ r r).1 rfl)
    dsimp only at h1; push_cast at h1
    change ((wZ r : ℝ) / (Dw : ℝ)) * ((TZ r r : ℝ) / (Dw : ℝ)) = ((K : ℝ) - (dZ r : ℝ)) / 2
    dsimp only [dZ, TZ]; push_cast; field_simp [hDw_ne]; linear_combination h1
  · intro r s hfar
    rw [hT_entry r s]
    have h0 : TZ r s = 0 := (hTZ r s).2 hfar
    rw [h0]; simp
  · intro r
    have h1 : (2 : ℝ) * (wZ r : ℝ) * ((dZ r : ℝ) * (∑ s : Fin m, (TZ r s : ℝ) * (wZ s : ℝ) * (TZ s r : ℝ)) -
        ∑ s : Fin m, (TZ r s : ℝ) * (wZ s : ℝ) * (dZ s : ℝ) * (TZ s r : ℝ)) =
        (Dw : ℝ) ^ 2 * (4 * (wZ r : ℝ) * (TZ r r : ℝ) * (dZ r : ℝ) - 2 * (K : ℝ) * (wZ r : ℝ) * (TZ r r : ℝ)) +
        2 * (wZ r : ℝ) * (∑ s : Fin m, (TZ r s : ℝ) * (wZ s : ℝ) * (TZ s r : ℝ)) := by
      have h0 := congrArg (Int.cast : ℤ → ℝ) (hdcZ r)
      dsimp only at h0
      rw [sumZ_eq_finset (f := fun s : Fin m => TZ r s * wZ s * TZ s r),
          sumZ_eq_finset (f := fun s : Fin m => TZ r s * wZ s * dZ s * TZ s r)] at h0
      push_cast at h0
      simpa only [dZ, TZ, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one] using h0
    have hT2 : (T * T) r r = ((wZ r : ℝ) / (Dw : ℝ) ^ 4) *
        ∑ s : Fin m, (TZ r s : ℝ) * (wZ s : ℝ) * (TZ s r : ℝ) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      rw [hT_entry r s, hT_entry s r]
      have hsr := Real.mul_self_sqrt (div_nonneg (le_of_lt (hwR r)) (le_of_lt hDwR))
      have hss := Real.mul_self_sqrt (div_nonneg (le_of_lt (hwR s)) (le_of_lt hDwR))
      calc Real.sqrt ((wZ r : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ s : ℝ) / (Dw : ℝ)) * ((TZ r s : ℝ) / (Dw : ℝ)) *
            (Real.sqrt ((wZ s : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ r : ℝ) / (Dw : ℝ)) * ((TZ s r : ℝ) / (Dw : ℝ)))
          = (Real.sqrt ((wZ r : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ r : ℝ) / (Dw : ℝ))) *
            (Real.sqrt ((wZ s : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ s : ℝ) / (Dw : ℝ))) *
            ((TZ r s : ℝ) * (TZ s r : ℝ) / (Dw : ℝ) ^ 2) := by ring
        _ = ((wZ r : ℝ) / (Dw : ℝ)) * ((wZ s : ℝ) / (Dw : ℝ)) * ((TZ r s : ℝ) * (TZ s r : ℝ) / (Dw : ℝ) ^ 2) := by rw [hsr, hss]
        _ = (wZ r : ℝ) / (Dw : ℝ) ^ 4 * ((TZ r s : ℝ) * (wZ s : ℝ) * (TZ s r : ℝ)) := by ring
    have hTDT : (T * D * T) r r = ((wZ r : ℝ) / (Dw : ℝ) ^ 4) *
        ∑ s : Fin m, (TZ r s : ℝ) * (wZ s : ℝ) * (dZ s : ℝ) * (TZ s r : ℝ) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      rw [Matrix.mul_diagonal, hT_entry r s, hT_entry s r, hd_cast s]
      have hsr := Real.mul_self_sqrt (div_nonneg (le_of_lt (hwR r)) (le_of_lt hDwR))
      have hss := Real.mul_self_sqrt (div_nonneg (le_of_lt (hwR s)) (le_of_lt hDwR))
      calc Real.sqrt ((wZ r : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ s : ℝ) / (Dw : ℝ)) * ((TZ r s : ℝ) / (Dw : ℝ)) *
            (dZ s : ℝ) *
            (Real.sqrt ((wZ s : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ r : ℝ) / (Dw : ℝ)) * ((TZ s r : ℝ) / (Dw : ℝ)))
          = (Real.sqrt ((wZ r : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ r : ℝ) / (Dw : ℝ))) *
            (Real.sqrt ((wZ s : ℝ) / (Dw : ℝ)) * Real.sqrt ((wZ s : ℝ) / (Dw : ℝ))) *
            ((TZ r s : ℝ) * (dZ s : ℝ) * (TZ s r : ℝ) / (Dw : ℝ) ^ 2) := by ring
        _ = ((wZ r : ℝ) / (Dw : ℝ)) * ((wZ s : ℝ) / (Dw : ℝ)) * ((TZ r s : ℝ) * (dZ s : ℝ) * (TZ s r : ℝ) / (Dw : ℝ) ^ 2) := by rw [hsr, hss]
        _ = (wZ r : ℝ) / (Dw : ℝ) ^ 4 * ((TZ r s : ℝ) * (wZ s : ℝ) * (dZ s : ℝ) * (TZ s r : ℝ)) := by ring
    have hTrr : T r r = ((wZ r : ℝ) / (Dw : ℝ) ^ 2) * (TZ r r : ℝ) := by
      rw [hT_entry r r, Real.mul_self_sqrt (div_nonneg (le_of_lt (hwR r)) (le_of_lt hDwR))]; ring
    have hDTT : (D * T * T) r r = (dZ r : ℝ) * (T * T) r r := by
      dsimp only [D]; rw [Matrix.mul_assoc, Matrix.diagonal_mul, hd_cast r]
    have hTTD : (T * T * D) r r = (T * T) r r * (dZ r : ℝ) := by
      dsimp only [D]; rw [Matrix.mul_diagonal, hd_cast r]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hTTD, hDTT,
      show D r r = (dZ r : ℝ) from by simp only [D, diagonal_apply_eq, hd_cast r]]
    rw [hT2, hTDT, hTrr]
    field_simp [hDw_ne]; linear_combination h1

/-! ### 3. Pure `ℤ` Tridiagonal Double-Commutator Verification for All 10 Sectors of `F_n6_sector` -/

lemma F_n6_sector_tridiag_double_comm (J : Fin 10) :
    let D := diagonal (fun i : Fin (n6_dim J) => (((n6_jmin J + i.val) * (n6_jmin J + i.val + 1) : ℕ) : ℝ))
    let T := (F_n6_sector J).mat * D * (F_n6_sector J).mat
    (∀ r : Fin (n6_dim J), T r r = (((J.val * (J.val + 1) + 36 : ℕ) : ℝ) - (((n6_jmin J + r.val) * (n6_jmin J + r.val + 1) : ℕ) : ℝ)) / 2) ∧
    (∀ r s : Fin (n6_dim J), r.val + 1 < s.val ∨ s.val + 1 < r.val → T r s = 0) ∧
    (∀ r : Fin (n6_dim J), (T * T * D - (2 : ℝ) • (T * D * T) + D * T * T) r r =
      4 * T r r * D r r + 2 * (T * T) r r - 2 * ((J.val * (J.val + 1) + 36 : ℕ) : ℝ) * T r r) := by
  fin_cases J
  · exact intFactor_tridiag_double_comm 3 36 n6_Dw_0 n6_wZ_0 n6_MZ_0 (by decide) (by decide) (by decide) (by decide)
  · exact intFactor_tridiag_double_comm 2 38 n6_Dw_1 n6_wZ_1 n6_MZ_1 (by decide) (by decide) (by decide) (by decide)
  · exact intFactor_tridiag_double_comm 1 42 n6_Dw_2 n6_wZ_2 n6_MZ_2 (by decide) (by decide) (by decide) (by decide)
  · exact intFactor_tridiag_double_comm 0 48 n6_Dw_3 n6_wZ_3 n6_MZ_3 (by decide) (by decide) (by decide) (by decide)
  · exact intFactor_tridiag_double_comm 1 56 n6_Dw_4 n6_wZ_4 n6_MZ_4 (by decide) (by decide) (by decide) (by decide)
  · exact intFactor_tridiag_double_comm 2 66 n6_Dw_5 n6_wZ_5 n6_MZ_5 (by decide) (by decide) (by decide) (by decide)
  · exact intFactor_tridiag_double_comm 3 78 n6_Dw_6 n6_wZ_6 n6_MZ_6 (by decide) (by decide) (by decide) (by decide)
  · exact intFactor_tridiag_double_comm 4 92 n6_Dw_7 n6_wZ_7 n6_MZ_7 (by decide) (by decide) (by decide) (by decide)
  · exact intFactor_tridiag_double_comm 5 108 n6_Dw_8 n6_wZ_8 n6_MZ_8 (by decide) (by decide) (by decide) (by decide)
  · exact intFactor_tridiag_double_comm 6 126 n6_Dw_9 n6_wZ_9 n6_MZ_9 (by decide) (by decide) (by decide) (by decide)


/-! ### 4. Operator Double-Commutator Identity & Full-Sector Physical Lift for `n = 6` (`Family V`) -/

/-- Exact operator double-commutator identity on `V_S^{\otimes 3}`:
`[C₁₂, [C₁₂, C₂₃]] = 2(C₁₂ C₂₃ + C₂₃ C₁₂) + 2 C₁₂² - 2 C₁₂ (C₃ + 3 c I)` where `c = S(S+1)`. -/
lemma C12_C23_double_comm (n : ℕ) :
    let c : ℂ := ((((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) : ℝ) : ℂ)
    let C12 := embed12 n (casimir2 n)
    let C23 := embed23 n (casimir2 n)
    let C3 := casimir3 n
    C12 * (C12 * C23 - C23 * C12) - (C12 * C23 - C23 * C12) * C12 =
      (2 : ℂ) • (C12 * C23 + C23 * C12) + (2 : ℂ) • (C12 * C12) -
      (2 : ℂ) • (C12 * (C3 + ((3 : ℂ) * c) • (1 : Matrix (Site3 n) (Site3 n) ℂ))) := by
  intro c C12 C23 C3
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
  have h3sq : op3 n (SxMat n) * op3 n (SxMat n) + op3 n (SyMat n) * op3 n (SyMat n) +
      op3 n (SzMat n) * op3 n (SzMat n) = c • 1 := op3_casimir n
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
  have hC12_x : (op1 n (SyMat n) + op2 n (SyMat n)) * (op1 n (SyMat n) + op2 n (SyMat n)) +
      (op1 n (SzMat n) + op2 n (SzMat n)) * (op1 n (SzMat n) + op2 n (SzMat n)) +
      (op1 n (SxMat n) + op2 n (SxMat n)) * (op1 n (SxMat n) + op2 n (SxMat n)) = C12 := by
    rw [hC12_def]; abel
  have hC12_y : (op1 n (SzMat n) + op2 n (SzMat n)) * (op1 n (SzMat n) + op2 n (SzMat n)) +
      (op1 n (SxMat n) + op2 n (SxMat n)) * (op1 n (SxMat n) + op2 n (SxMat n)) +
      (op1 n (SyMat n) + op2 n (SyMat n)) * (op1 n (SyMat n) + op2 n (SyMat n)) = C12 := by
    rw [hC12_def]; abel
  dsimp only at hdx hdy hdz
  rw [← hC12_def] at hdz; rw [hC12_x] at hdx; rw [hC12_y] at hdy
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
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub] at hsum ⊢
    rw [← sub_eq_zero] at hsum ⊢; abel_nf at hsum ⊢; exact hsum
  have hC23_eq : C23 = D23 + ((2 : ℂ) * c) • (1 : Matrix (Site3 n) (Site3 n) ℂ) := by
    have h23_def : C23 =
        (op2 n (SxMat n) + op3 n (SxMat n)) * (op2 n (SxMat n) + op3 n (SxMat n)) +
        (op2 n (SyMat n) + op3 n (SyMat n)) * (op2 n (SyMat n) + op3 n (SyMat n)) +
        (op2 n (SzMat n) + op3 n (SzMat n)) * (op2 n (SzMat n) + op3 n (SzMat n)) := by
      have hcomm23 : ∀ A B, embed23 n (A + B) = embed23 n A + embed23 n B := by
        intro A B; ext ⟨a, b, c'⟩ ⟨a', b', c''⟩; by_cases h : a = a' <;> simp [embed23, h]
      have hop23 : ∀ A, embed23 n (kron A 1 + kron 1 A) = op2 n A + op3 n A := by
        intro A; ext ⟨a, b, c'⟩ ⟨a', b', c''⟩
        simp only [embed23, op2, op3, embed12, kron, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
        by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : c' = c'' <;> simp [h1, h2, h3]
      dsimp only [C23, casimir2, S2x, S2y, S2z]
      rw [hcomm23, hcomm23, pow_two, pow_two, pow_two, embed23_mul, embed23_mul, embed23_mul,
          hop23, hop23, hop23]
    have hc23 : ∀ A, op3 n A * op2 n A = op2 n A * op3 n A := fun A => by
      have := (embed12_comm_op3 n (kron 1 A) A).symm
      simpa [op2] using this
    have hsq23 : ∀ A, (op2 n A + op3 n A) * (op2 n A + op3 n A) =
        op2 n A * op2 n A + (2 : ℂ) • (op2 n A * op3 n A) + op3 n A * op3 n A := by
      intro A; rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hc23, two_smul]; abel
    rw [h23_def, hsq23, hsq23, hsq23]
    have hsum23 : (op2 n (SxMat n) * op2 n (SxMat n) + op2 n (SyMat n) * op2 n (SyMat n) + op2 n (SzMat n) * op2 n (SzMat n)) +
        (op3 n (SxMat n) * op3 n (SxMat n) + op3 n (SyMat n) * op3 n (SyMat n) + op3 n (SzMat n) * op3 n (SzMat n)) =
        ((2 : ℂ) * c) • (1 : Matrix (Site3 n) (Site3 n) ℂ) := by
      rw [h2sq, h3sq, ← add_smul]; congr 1; ring
    rw [← hsum23]; simp only [D23, smul_add]; abel
  have hC3_eq : C3 = C12 + c • (1 : Matrix (Site3 n) (Site3 n) ℂ) + D123 := by
    have hc12_3 : ∀ A, op3 n A * (op1 n A + op2 n A) = (op1 n A + op2 n A) * op3 n A := fun A => by
      rw [op1_add_op2_eq_embed12]; exact (embed12_comm_op3 n _ A).symm
    have hsq3 : ∀ A, (op1 n A + op2 n A + op3 n A) ^ 2 =
        (op1 n A + op2 n A) * (op1 n A + op2 n A) +
        (2 : ℂ) • ((op1 n A + op2 n A) * op3 n A) + op3 n A * op3 n A := by
      intro A; rw [pow_two, Matrix.add_mul, Matrix.mul_add (op1 n A + op2 n A), Matrix.mul_add (op3 n A), hc12_3, two_smul]; abel
    dsimp only [C3, casimir3]
    rw [hsq3, hsq3, hsq3]
    simp only [hC12_def, D123, smul_add, ← h3sq]; abel
  have hD23_eq : D23 = C23 - ((2 : ℂ) * c) • (1 : Matrix (Site3 n) (Site3 n) ℂ) := by
    rw [hC23_eq]; abel
  have hD123_eq : D123 = C3 - C12 - c • (1 : Matrix (Site3 n) (Site3 n) ℂ) := by
    rw [hC3_eq]; abel
  rw [hD23_eq, hD123_eq] at hD23_id
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_add, smul_sub, smul_smul] at hD23_id ⊢
  have hring : (2 : ℂ) * ((2 : ℂ) * c) + (2 : ℂ) * ((2 : ℂ) * c) - (2 : ℂ) * c = (2 : ℂ) * ((3 : ℂ) * c) := by ring
  have hcancel : C12 * (C12 * C23) - C12 * (C23 * C12) - (C12 * C23 * C12 - C23 * C12 * C12) =
      (C12 * (C12 * C23) - C12 * (((2 : ℂ) * c) • C12) - (C12 * (C23 * C12) - C12 * (((2 : ℂ) * c) • C12))) -
      ((C12 * C23) * C12 - (((2 : ℂ) * c) • C12) * C12 - ((C23 * C12) * C12 - (((2 : ℂ) * c) • C12) * C12)) := by
    simp only [sub_sub_sub_cancel_right]
  have hD23_id' :
      (C12 * (C12 * C23) - C12 * (((2 : ℂ) * c) • C12) - (C12 * (C23 * C12) - C12 * (((2 : ℂ) * c) • C12))) -
      ((C12 * C23) * C12 - (((2 : ℂ) * c) • C12) * C12 - ((C23 * C12) * C12 - (((2 : ℂ) * c) • C12) * C12)) =
      (2 : ℂ) • (C12 * C23) - ((2 : ℂ) * ((2 : ℂ) * c)) • C12 + ((2 : ℂ) • (C23 * C12) - ((2 : ℂ) * ((2 : ℂ) * c)) • C12) -
      ((2 : ℂ) • (C12 * C3) - (2 : ℂ) • (C12 * C12) - ((2 : ℂ) * c) • C12) := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using hD23_id
  rw [hcancel, hD23_id']
  have hsmul : ((2 : ℂ) * ((3 : ℂ) * c)) • C12 =
      ((2 : ℂ) * ((2 : ℂ) * c)) • C12 + ((2 : ℂ) * ((2 : ℂ) * c)) • C12 - ((2 : ℂ) * c) • C12 := by
    rw [← add_smul, ← sub_smul, hring]
  rw [hsmul]; abel

/-- Symmetric conjugate `[C₂₃, [C₂₃, C₁₂]] = 2(C₂₃ C₁₂ + C₁₂ C₂₃) + 2 C₂₃² - 2 C₂₃ (C₃ + 3 c I)`
obtained immediately by conjugating `C12_C23_double_comm` by `reverse3 n`! -/
lemma C23_C12_double_comm (n : ℕ) :
    let c : ℂ := ((((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) : ℝ) : ℂ)
    let C12 := embed12 n (casimir2 n)
    let C23 := embed23 n (casimir2 n)
    let C3 := casimir3 n
    C23 * (C23 * C12 - C12 * C23) - (C23 * C12 - C12 * C23) * C23 =
      (2 : ℂ) • (C23 * C12 + C12 * C23) + (2 : ℂ) • (C23 * C23) -
      (2 : ℂ) • (C23 * (C3 + ((3 : ℂ) * c) • (1 : Matrix (Site3 n) (Site3 n) ℂ))) := by
  intro c C12 C23 C3
  let R := reverse3 n
  have hR2 : R * R = 1 := reverse3_sq n
  have hR_C12 : R * C12 * R = C23 := reverse3_mul_embed12_mul_reverse3 n (casimir2 n) (comm_swapOp_casimir2 n)
  have hR_C23 : R * C23 * R = C12 := by
    rw [← hR_C12]; calc R * (R * C12 * R) * R = (R * R) * C12 * (R * R) := by simp only [Matrix.mul_assoc]
      _ = C12 := by rw [hR2, Matrix.one_mul, Matrix.mul_one]
  have hR_C3 : R * C3 * R = C3 := by
    have hcomm : ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
        R * (op1 n A + op2 n A + op3 n A) * R = op1 n A + op2 n A + op3 n A := by
      intro A
      have hR_conj : ∀ M : Matrix (Site3 n) (Site3 n) ℂ, ∀ a b c' a' b' c'',
          (R * M * R) (a, b, c') (a', b', c'') = M (c', b, a) (c'', b', a') := by
        intro M a b c' a' b' c''
        simp only [R, reverse3, Matrix.mul_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single (c'', b', a')]
        · rw [Finset.sum_eq_single (c', b, a)]
          · simp
          · intro ⟨x, y, z⟩ _ hne; by_cases h : a = z ∧ b = y ∧ c' = x
            · exact absurd (Prod.ext h.2.2.symm (Prod.ext h.2.1.symm h.1.symm)) hne
            · simp [h]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro ⟨x, y, z⟩ _ hne; by_cases h : x = c'' ∧ y = b' ∧ z = a'
          · exact absurd (Prod.ext h.1 (Prod.ext h.2.1 h.2.2)) hne
          · by_cases h1 : x = c'' <;> by_cases h2 : y = b' <;> by_cases h3 : z = a' <;> simp_all
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have h1 : R * op1 n A * R = op3 n A := by
        ext ⟨a, b, c'⟩ ⟨a', b', c''⟩; rw [hR_conj]
        simp only [op1, op3, embed12, kron, Matrix.of_apply, Matrix.one_apply]
        by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]
      have h3 : R * op3 n A * R = op1 n A := by
        rw [← h1]; calc R * (R * op1 n A * R) * R = (R * R) * op1 n A * (R * R) := by simp only [Matrix.mul_assoc]
          _ = op1 n A := by rw [hR2, Matrix.one_mul, Matrix.mul_one]
      have h2 : R * op2 n A * R = op2 n A := by
        ext ⟨a, b, c'⟩ ⟨a', b', c''⟩; rw [hR_conj]
        simp only [op2, embed12, kron, Matrix.of_apply, Matrix.one_apply]
        by_cases h1 : a = a' <;> by_cases h2 : c' = c'' <;> simp [h1, h2]
      simp only [Matrix.mul_add, Matrix.add_mul, h1, h2, h3]; abel
    have hmulR : ∀ X Y : Matrix (Site3 n) (Site3 n) ℂ, (R * X * R) * (R * Y * R) = R * (X * Y) * R := by
      intro X Y; calc (R * X * R) * (R * Y * R) = R * X * (R * R) * Y * R := by simp only [Matrix.mul_assoc]
        _ = R * (X * Y) * R := by rw [hR2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    dsimp only [C3, casimir3]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, pow_two, pow_two, pow_two, ← hmulR, ← hmulR, ← hmulR, hcomm, hcomm, hcomm]
  have hmulR : ∀ X Y : Matrix (Site3 n) (Site3 n) ℂ, R * (X * Y) * R = (R * X * R) * (R * Y * R) := by
    intro X Y; calc R * (X * Y) * R = R * X * (R * R) * Y * R := by rw [hR2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (R * X * R) * (R * Y * R) := by simp only [Matrix.mul_assoc]
  have h := congrArg (fun X => R * X * R) (C12_C23_double_comm n)
  dsimp only [C12, C23, C3] at hR_C12 hR_C23 hR_C3 ⊢
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, hmulR, hR_C12, hR_C23, hR_C3, Matrix.mul_one, hR2] at h ⊢
  exact h


/-! ### 5. Orthonormal Basis `b6 J r` of `H_{6, J}` for All `J : Fin 10` -/

/-- Left-coupled orthonormal basis vector `b6 J r = e3L 6 (9 - J) (6 - n6_js J r)` for `n = 6`, `J ∈ {0..9}`. -/
noncomputable def b6 (J : Fin 10) (r : Fin (n6_dim J)) : Site3 6 → ℂ :=
  e3L 6 (9 - J.val) (6 - n6_js J r)

/-- Right-coupled basis vector `b6R J r = reverse3 6 *ᵥ b6 J r`. -/
noncomputable def b6R (J : Fin 10) (r : Fin (n6_dim J)) : Site3 6 → ℂ :=
  reverse3 6 *ᵥ b6 J r

lemma n6_js_bounds (J : Fin 10) (r : Fin (n6_dim J)) :
    n6_js J r ≤ 6 ∧ 6 - n6_js J r ≤ 9 - J.val ∧
    (9 - J.val) - (6 - n6_js J r) ≤ 6 ∧ (9 - J.val) + (6 - n6_js J r) ≤ 12 := by
  fin_cases J <;> (have := r.isLt; dsimp [n6_js, n6_jmin, n6_dim] at this ⊢; omega)

lemma S3z_mulVec_v3L_gen (d i : ℕ) (hi6 : i ≤ 6) (hid : i ≤ d) (hdi6 : d - i ≤ 6) (hsum12 : d + i ≤ 12) :
    S3z 6 *ᵥ v3L 6 d i = (((3 * (6 : ℝ) / 2 - (d : ℝ) : ℝ) : ℂ)) • v3L 6 d i := by
  ext ⟨a, b, c⟩
  rw [S3z, add_mulVec, Pi.add_apply, embed12_mulVec_apply, op3_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  have h3 : ∑ c' : Fin 7, SzMat 6 c c' * v3L 6 d i (a, b, c') =
      (((6 : ℝ) / 2 - (c.val : ℝ) : ℝ) : ℂ) * v3L 6 d i (a, b, c) := by
    rw [Finset.sum_eq_single c]
    · simp [SzMat, spinWeight]
    · intro c' _ hne; simp [SzMat, Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h3]
  by_cases hc : c.val ≤ d - i
  · have hslice : (fun q : Site2 6 => v3L 6 d i (q.1, q.2, c)) =
        (coeff3L 6 d i (d - i - c.val) : ℂ) • (S2m 6 ^ (d - i - c.val) *ᵥ e2hw 6 i) := by
      ext ⟨x, y⟩; simp [v3L, hc]
    have hSz12 : S2z 6 *ᵥ (S2m 6 ^ (d - i - c.val) *ᵥ e2hw 6 i) =
        ((((6 - i : ℕ) : ℂ) - ((d - i - c.val : ℕ) : ℂ))) • (S2m 6 ^ (d - i - c.val) *ᵥ e2hw 6 i) := by
      have hm : d - i - c.val < 2 * (6 - i) + 1 := by omega
      have h := S2z_mulVec_cgVec 6 ⟨⟨6 - i, by omega⟩, ⟨d - i - c.val, hm⟩⟩
      simp only [e2hw, mulVec_smul]
      rw [show (S2m 6 ^ (d - i - c.val) *ᵥ hwVec 6 i) =
          cgVec 6 ⟨⟨6 - i, by omega⟩, ⟨d - i - c.val, hm⟩⟩ from by simp [cgVec, show 6 - (6 - i) = i by omega],
          h, smul_comm]
    rw [hslice, mulVec_smul, hSz12, smul_smul, Pi.smul_apply, smul_eq_mul]
    simp only [v3L, hc, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    have h6i : ((6 - i : ℕ) : ℂ) = (6 : ℂ) - (i : ℂ) := by rw [Nat.cast_sub hi6]; norm_num
    have hdic : ((d - i - c.val : ℕ) : ℂ) = (d : ℂ) - (i : ℂ) - (c.val : ℂ) := by
      rw [Nat.cast_sub hc, Nat.cast_sub hid]
    rw [h6i, hdic]; push_cast; ring
  · have hslice : (fun q : Site2 6 => v3L 6 d i (q.1, q.2, c)) = 0 := by
      ext ⟨x, y⟩; simp [v3L, hc]
    rw [hslice, mulVec_zero, Pi.zero_apply]; simp [v3L, hc]

lemma S3p_mulVec_v3L_gen (d i : ℕ) (hi6 : i ≤ 6) (hid : i ≤ d) (hdi6 : d - i ≤ 6) (hsum12 : d + i ≤ 12) :
    S3p 6 *ᵥ v3L 6 d i = 0 := by
  ext ⟨a, b, c⟩
  rw [S3p, add_mulVec, Pi.add_apply, Pi.zero_apply, embed12_mulVec_apply, op3_mulVec_apply]
  have h3 : ∑ c' : Fin 7, SpMat 6 c c' * v3L 6 d i (a, b, c') =
      if h : c.val + 1 ≤ d - i then
        (Real.sqrt (((c.val : ℝ) + 1) * ((6 : ℝ) - (c.val : ℝ))) : ℂ) *
          ((coeff3L 6 d i (d - i - (c.val + 1)) : ℂ) *
            ((S2m 6 ^ (d - i - (c.val + 1)) *ᵥ e2hw 6 i) (a, b)))
      else 0 := by
    by_cases hc1 : c.val + 1 < 7
    · let c1 : Fin 7 := ⟨c.val + 1, hc1⟩
      rw [Finset.sum_eq_single c1]
      · simp only [SpMat, Matrix.of_apply, c1, ↓reduceIte]
        by_cases hle : c.val + 1 ≤ d - i
        · simp [hle, v3L, mul_assoc]
        · simp [hle, v3L]
      · intro c' _ hne
        have : ¬(c.val + 1 = c'.val) := fun h => hne (Fin.ext h.symm)
        simp [SpMat, Matrix.of_apply, this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hnot : ¬(c.val + 1 ≤ d - i) := by omega
      rw [dif_neg hnot]
      apply Finset.sum_eq_zero; intro c' _
      have : ¬(c.val + 1 = c'.val) := by omega
      simp [SpMat, Matrix.of_apply, this]
  rw [h3]
  by_cases hc : c.val ≤ d - i
  · have hslice : (fun q : Site2 6 => v3L 6 d i (q.1, q.2, c)) =
        (coeff3L 6 d i (d - i - c.val) : ℂ) • (S2m 6 ^ (d - i - c.val) *ᵥ e2hw 6 i) := by
      ext ⟨x, y⟩; simp [v3L, hc]
    rw [hslice, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hc1 : c.val + 1 ≤ d - i
    · rw [dif_pos hc1]
      set k := d - i - (c.val + 1)
      have hk1 : d - i - c.val = k + 1 := by omega
      rw [hk1]
      have hSp : S2p 6 *ᵥ (S2m 6 ^ (k + 1) *ᵥ e2hw 6 i) =
          ((((k + 1 : ℕ) : ℂ) * ((2 * (6 - i) - k : ℕ) : ℂ))) • (S2m 6 ^ k *ᵥ e2hw 6 i) := by
        simp only [e2hw, mulVec_smul]
        rw [S2p_mulVec_S2m_pow_hw 6 i k hi6, smul_comm]
        congr 1; congr 1
        have h1 : ((2 * (6 - i) - k : ℕ) : ℝ) = 2 * ((6 : ℝ) - (i : ℝ)) - (k : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub hi6]; push_cast; ring
        exact_mod_cast h1.symm
      rw [hSp, Pi.smul_apply, smul_eq_mul]
      have hcancel :
          coeff3L 6 d i (k + 1) * (((k + 1 : ℕ) : ℝ) * ((2 * (6 - i) - k : ℕ) : ℝ)) +
          Real.sqrt (((c.val : ℝ) + 1) * ((6 : ℝ) - (c.val : ℝ))) * coeff3L 6 d i k = 0 := by
        unfold coeff3L
        have he1 : d - i - k = c.val + 1 := by omega
        have he2 : d - i - (k + 1) = c.val := by omega
        have he3 : 6 - (d - i) + (k + 1) = 6 - c.val := by omega
        have he4 : 6 - (d - i) + k = 6 - c.val - 1 := by omega
        have he5 : 2 * (6 - i) - (k + 1) + 1 = 2 * (6 - i) - k := by omega
        have hs1 : factR (c.val + 1) = ((c.val : ℝ) + 1) * factR c.val := by rw [factR_succ]; push_cast; ring
        have hs2 : factR (6 - c.val) = ((6 : ℝ) - (c.val : ℝ)) * factR (6 - c.val - 1) := by
          have hsub : 6 - c.val - 1 + 1 = 6 - c.val := by omega
          conv_lhs => rw [← hsub]
          rw [factR_succ, hsub, Nat.cast_sub (by omega)]; norm_num
        have hs3 : factR (k + 1) = ((k + 1 : ℕ) : ℝ) * factR k := factR_succ k
        have hs4 : factR (2 * (6 - i) - k) =
            ((2 * (6 - i) - k : ℕ) : ℝ) * factR (2 * (6 - i) - (k + 1)) := by
          rw [← he5, factR_succ, he5]
        rw [he1, he2, he3, he4, pow_succ, hs1, hs2, hs3, hs4]
        have hpos_c1 : 0 < (c.val : ℝ) + 1 := by positivity
        have hpos_nc : 0 < (6 : ℝ) - (c.val : ℝ) := by
          have : (c.val : ℝ) < (6 : ℝ) := by exact_mod_cast (show c.val < 6 by omega)
          linarith
        have hsqrt_step :
            Real.sqrt ((factR (d - i) * (((6 : ℝ) - (c.val : ℝ)) * factR (6 - c.val - 1))) /
              (factR c.val * factR (6 - (d - i)))) =
            Real.sqrt (((c.val : ℝ) + 1) * ((6 : ℝ) - (c.val : ℝ))) *
            Real.sqrt ((factR (d - i) * factR (6 - c.val - 1)) /
              ((((c.val : ℝ) + 1) * factR c.val) * factR (6 - (d - i)))) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1
          have h1 : (c.val : ℝ) + 1 ≠ 0 := ne_of_gt hpos_c1
          have h2 := factR_ne_zero c.val; have h3 := factR_ne_zero (6 - (d - i))
          field_simp [h1, h2, h3]
        rw [hsqrt_step]
        have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((2 * (6 - i) - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 2 * (6 - i) - k ≠ 0 by omega)
        have h3 := factR_ne_zero k; have h4 := factR_ne_zero (2 * (6 - i))
        have h5 := factR_ne_zero (2 * (6 - i) - (k + 1))
        field_simp [h1, h2, h3, h4, h5]; ring
      have hcancelC :
          ((coeff3L 6 d i (k + 1) : ℂ) * (((k + 1 : ℕ) : ℂ) * ((2 * (6 - i) - k : ℕ) : ℂ)) +
          (Real.sqrt (((c.val : ℝ) + 1) * ((6 : ℝ) - (c.val : ℝ))) : ℂ) * (coeff3L 6 d i k : ℂ)) = 0 := by
        exact_mod_cast hcancel
      linear_combination ((S2m 6 ^ k *ᵥ e2hw 6 i) (a, b)) * hcancelC
    · have hce : d - i - c.val = 0 := by omega
      simp only [hc1, ↓reduceDIte, hce, pow_zero, one_mulVec, add_zero]
      have hSp0 : S2p 6 *ᵥ e2hw 6 i = 0 := by
        dsimp only [e2hw]; rw [mulVec_smul, S2p_mulVec_hwVec 6 i hi6, smul_zero]
      rw [hSp0]; simp
  · have hc1 : ¬(c.val + 1 ≤ d - i) := by omega
    have hslice : (fun q : Site2 6 => v3L 6 d i (q.1, q.2, c)) = 0 := by
      ext ⟨x, y⟩; exact if_neg hc
    simp [hc1, hslice]

lemma v3L_dot_self_gen (d i : ℕ) (hi6 : i ≤ 6) (hid : i ≤ d) (hdi6 : d - i ≤ 6) (hsum12 : d + i ≤ 12) (hd9 : d ≤ 9) :
    star (v3L 6 d i) ⬝ᵥ v3L 6 d i = (v3LNormSq 6 d i : ℂ) := by
  set m := d - i
  have hsum_c : star (v3L 6 d i) ⬝ᵥ v3L 6 d i =
      ∑ k ∈ Finset.range (m + 1),
        (((coeff3L 6 d i k) ^ 2 : ℝ) : ℂ) *
          (star (((S2m 6) ^ k) *ᵥ e2hw 6 i) ⬝ᵥ (((S2m 6) ^ k) *ᵥ e2hw 6 i)) := by
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hslice : ∀ c : Fin 7,
        (∑ a : Fin 7, ∑ b : Fin 7, star (v3L 6 d i (a, b, c)) * v3L 6 d i (a, b, c)) =
        if c.val ≤ m then
          (((coeff3L 6 d i (m - c.val)) ^ 2 : ℝ) : ℂ) *
            (∑ a : Fin 7, ∑ b : Fin 7,
              star (((S2m 6) ^ (m - c.val) *ᵥ e2hw 6 i) (a, b)) *
              ((S2m 6) ^ (m - c.val) *ᵥ e2hw 6 i) (a, b))
        else 0 := by
      intro c; by_cases hc : c.val ≤ m
      · simp only [hc, ↓reduceIte, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        dsimp only [v3L]
        rw [if_pos hc]
        simp only [Pi.smul_apply, smul_eq_mul, star_mul', RCLike.star_def, Complex.conj_ofReal,
          Complex.ofReal_pow]; ring
      · simp only [hc, ↓reduceIte]
        apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
        simp only [v3L, show ¬(c.val ≤ d - i) from hc, ↓reduceIte, mul_zero]
    simp_rw [hslice]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij'
      (fun k => if h : m - k ≤ 6 then ⟨m - k, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.succ_pos 6⟩)
      (fun c => m - c.val) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; have hmk : m - k ≤ 6 := by omega
      simp [hmk]
    · intro c hc; simp at hc; rw [Finset.mem_range]; omega
    · intro k hk; rw [Finset.mem_range] at hk; have hmk : m - k ≤ 6 := by omega
      simp [hmk]; omega
    · intro c hc; simp at hc; have hle : m - (m - c.val) ≤ 6 := by omega
      simp [hle]; exact Fin.ext (by dsimp; omega)
    · intro k hk; rw [Finset.mem_range] at hk; have hmk : m - k ≤ 6 := by omega
      have hmk' : m - (m - k) = k := by omega
      simp only [hmk, ↓reduceDIte, Fin.val_mk, hmk', dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  rw [hsum_c]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (((coeff3L 6 d i k) ^ 2 : ℝ) : ℂ) *
        (star (((S2m 6) ^ k) *ᵥ e2hw 6 i) ⬝ᵥ (((S2m 6) ^ k) *ᵥ e2hw 6 i)) =
      ((factR m * factR (2 * (6 - i) - m) / factR (2 * (6 - i)) *
        ((Nat.choose ((2 * (6 - i) - m) + m - k) (2 * (6 - i) - m) : ℝ) *
         (Nat.choose ((6 - m) + k) (6 - m) : ℝ)) : ℝ) : ℂ) := by
    intro k hk; rw [Finset.mem_range] at hk
    rw [S2m_pow_e2hw_dot_self 6 i k hi6 (by omega), ← Complex.ofReal_mul]
    congr 1; unfold coeff3L
    have hnn : 0 ≤ (factR (d - i) * factR (6 - (d - i) + k)) /
        (factR (d - i - k) * factR (6 - (d - i))) := by
      have := factR_pos (d - i); have := factR_pos (6 - (d - i) + k)
      have := factR_pos (d - i - k); have := factR_pos (6 - (d - i)); positivity
    have hsq1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_pow, mul_pow, hsq1, one_mul, Real.sq_sqrt hnn]
    have hch1 : (Nat.choose ((2 * (6 - i) - m) + m - k) (2 * (6 - i) - m) : ℝ) =
        factR (2 * (6 - i) - k) / (factR (2 * (6 - i) - m) * factR (m - k)) := by
      have e1 : (2 * (6 - i) - m) + m - k = 2 * (6 - i) - k := by omega
      have e2 : 2 * (6 - i) - k - (2 * (6 - i) - m) = m - k := by omega
      rw [e1, Nat.cast_choose ℝ (show 2 * (6 - i) - m ≤ 2 * (6 - i) - k by omega), e2]; rfl
    have hch2 : (Nat.choose ((6 - m) + k) (6 - m) : ℝ) =
        factR (6 - m + k) / (factR (6 - m) * factR k) := by
      have e2 : (6 - m) + k - (6 - m) = k := by omega
      rw [Nat.cast_choose ℝ (show 6 - m ≤ 6 - m + k by omega), e2]; rfl
    rw [hch1, hch2]
    have hf1 := factR_ne_zero (m - k); have hf2 := factR_ne_zero (6 - m)
    have hf3 := factR_ne_zero k; have hf4 := factR_ne_zero (2 * (6 - i))
    have hf5 := factR_ne_zero (2 * (6 - i) - k); have hf6 := factR_ne_zero (2 * (6 - i) - m)
    change _ = _
    generalize factR m = Fm, factR (6 - m + k) = Fnmr, factR (m - k) = Fmr,
      factR (6 - m) = Fnm, factR k = Fr, factR (2 * (6 - i)) = F2ni,
      factR (2 * (6 - i) - k) = F2nir, factR (2 * (6 - i) - m) = F2nim at hf1 hf2 hf3 hf4 hf5 hf6 ⊢
    field_simp [hf1, hf2, hf3, hf4, hf5, hf6]
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum]; congr 1
  rw [← Finset.mul_sum]
  have hchu := congrArg (fun k : ℕ => (k : ℝ)) (sum_choose_upper (2 * (6 - i) - m) (6 - m) m)
  push_cast at hchu; rw [hchu]
  have hrhs :
      (Nat.choose ((2 * (6 - i) - m) + (6 - m) + m + 1) ((2 * (6 - i) - m) + (6 - m) + 1) : ℝ) =
      factR (3 * 6 - d - i + 1) / (factR (3 * 6 - 2 * d + 1) * factR m) := by
    have e1 : (2 * (6 - i) - m) + (6 - m) + m + 1 = 3 * 6 - d - i + 1 := by omega
    have e2 : (2 * (6 - i) - m) + (6 - m) + 1 = 3 * 6 - 2 * d + 1 := by omega
    have e3 : (3 * 6 - d - i + 1) - (3 * 6 - 2 * d + 1) = m := by omega
    rw [e1, e2, Nat.cast_choose ℝ (show 3 * 6 - 2 * d + 1 ≤ 3 * 6 - d - i + 1 by omega), e3]; rfl
  rw [hrhs]; unfold v3LNormSq
  have e4 : 2 * (6 - i) - m = 2 * 6 - d - i := by omega
  rw [e4]
  have hf1 := factR_ne_zero m; have hf2 := factR_ne_zero (2 * (6 - i))
  have hf3 := factR_ne_zero (3 * 6 - 2 * d + 1)
  field_simp [hf1, hf2, hf3]

lemma S3z_mulVec_b6 (J : Fin 10) (r : Fin (n6_dim J)) :
    S3z 6 *ᵥ b6 J r = ((J.val : ℝ) : ℂ) • b6 J r := by
  rcases n6_js_bounds J r with ⟨h1, h2, h3, h4⟩
  unfold b6 e3L
  rw [mulVec_smul, S3z_mulVec_v3L_gen (9 - J.val) (6 - n6_js J r) (by omega) h2 h3 h4, smul_comm]
  congr 1
  congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring

lemma S3p_mulVec_b6 (J : Fin 10) (r : Fin (n6_dim J)) :
    S3p 6 *ᵥ b6 J r = 0 := by
  rcases n6_js_bounds J r with ⟨_, h2, h3, h4⟩
  unfold b6 e3L
  rw [mulVec_smul, S3p_mulVec_v3L_gen (9 - J.val) (6 - n6_js J r) (by omega) h2 h3 h4, smul_zero]

lemma b6_dot_self (J : Fin 10) (r : Fin (n6_dim J)) :
    star (b6 J r) ⬝ᵥ b6 J r = 1 := by
  rcases n6_js_bounds J r with ⟨_, h2, h3, h4⟩
  unfold b6 e3L
  have hst : star (((Real.sqrt (v3LNormSq 6 (9 - J.val) (6 - n6_js J r)))⁻¹ : ℝ) • v3L 6 (9 - J.val) (6 - n6_js J r)) =
      ((Real.sqrt (v3LNormSq 6 (9 - J.val) (6 - n6_js J r)))⁻¹ : ℝ) • star (v3L 6 (9 - J.val) (6 - n6_js J r)) := by
    ext p; simp [Complex.real_smul]
  rw [hst, smul_dotProduct, dotProduct_smul, v3L_dot_self_gen (9 - J.val) (6 - n6_js J r) (by omega) h2 h3 h4 (by omega)]
  simp only [Complex.real_smul, smul_eq_mul]
  have hpos : 0 < v3LNormSq 6 (9 - J.val) (6 - n6_js J r) := v3LNormSq_pos
  have hsq : (Real.sqrt (v3LNormSq 6 (9 - J.val) (6 - n6_js J r)) : ℂ) ^ 2 = (v3LNormSq 6 (9 - J.val) (6 - n6_js J r) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (le_of_lt hpos)
  have hne : (Real.sqrt (v3LNormSq 6 (9 - J.val) (6 - n6_js J r)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
  rw [← hsq]; push_cast; field_simp [hne]

lemma embed12_casimir2_b6 (J : Fin 10) (r : Fin (n6_dim J)) :
    embed12 6 (casimir2 6) *ᵥ b6 J r = (((n6_js J r * (n6_js J r + 1) : ℕ) : ℂ)) • b6 J r := by
  have hj6 := (n6_js_bounds J r).1
  unfold b6
  apply embed12_mulVec_e3L_of_eig 6 (9 - J.val) (6 - n6_js J r) (casimir2 6) _ (comm_casimir2_S2m 6)
  have h := casimir2_mulVec_hwVec 6 (6 - n6_js J r) (by omega)
  convert h using 2
  rw [show 6 - (6 - n6_js J r) = n6_js J r by omega]; push_cast; ring

lemma embed12_swapOp_b6 (J : Fin 10) (r : Fin (n6_dim J)) :
    embed12 6 (swapOp 6) *ᵥ b6 J r = ((-1 : ℂ) ^ (6 - n6_js J r)) • b6 J r :=
  embed12_mulVec_e3L_of_eig 6 (9 - J.val) (6 - n6_js J r) (swapOp 6) _ (swapOp_comm_S2m 6) (swapOp_mulVec_hwVec 6 _)

lemma embed12_pairProj_b6 (J : Fin 10) (r : Fin (n6_dim J)) (j : Fin 7) :
    embed12 6 (pairProj 6 j) *ᵥ b6 J r = (if j.val = n6_js J r then (1 : ℂ) else 0) • b6 J r := by
  have hj6 := (n6_js_bounds J r).1
  unfold b6
  apply embed12_mulVec_e3L_of_eig 6 (9 - J.val) (6 - n6_js J r) (pairProj 6 j) _ (comm_pairProj_S2m 6 j)
  have h := pairProj_mulVec_cgVec 6 j ⟨⟨n6_js J r, by omega⟩, ⟨0, by omega⟩⟩
  simp only [cgVec, pow_zero, one_mulVec] at h
  have hiff : (j = ⟨n6_js J r, by omega⟩) ↔ j.val = n6_js J r :=
    ⟨fun he => by rw [he], fun he => Fin.ext he⟩
  by_cases hj : j = ⟨n6_js J r, by omega⟩
  · subst hj; simp only [↓reduceIte] at h ⊢; rw [one_smul]; exact h
  · have hjv : j.val ≠ n6_js J r := fun hv => hj (Fin.ext hv)
    simp only [Ne.symm hj, hjv, ↓reduceIte] at h ⊢; rw [zero_smul]; exact h

lemma b6_orthonormal (J : Fin 10) (r s : Fin (n6_dim J)) :
    star (b6 J r) ⬝ᵥ b6 J s = if r = s then 1 else 0 := by
  by_cases hrs : r = s
  · subst hrs; rw [if_pos rfl, b6_dot_self]
  · rw [if_neg hrs]
    have hP_herm : (embed12 6 (pairProj 6 ⟨n6_js J r, by have := (n6_js_bounds J r).1; omega⟩))ᴴ =
        embed12 6 (pairProj 6 ⟨n6_js J r, by have := (n6_js_bounds J r).1; omega⟩) := by
      rw [embed12_conjTranspose, pairProj_conjTranspose]
    have h1 := dotProduct_mulVec_conjTranspose (embed12 6 (pairProj 6 ⟨n6_js J r, by have := (n6_js_bounds J r).1; omega⟩)) (b6 J r) (b6 J s)
    rw [hP_herm, embed12_pairProj_b6, embed12_pairProj_b6] at h1
    have hne : n6_js J r ≠ n6_js J s := by
      intro h; apply hrs; apply Fin.ext; dsimp [n6_js] at h; omega
    simp only [↓reduceIte, one_smul, hne, zero_smul, dotProduct_zero] at h1
    exact h1.symm

lemma b6_real (J : Fin 10) (r : Fin (n6_dim J)) (p : Site3 6) : (b6 J r p).im = 0 := by
  rcases p with ⟨a, b, c⟩
  dsimp only [b6, e3L, Pi.smul_apply, Complex.real_smul, v3L]
  split_ifs with hc
  · simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    have h2 : ((S2m 6 ^ ((9 - J.val) - (6 - n6_js J r) - c.val) *ᵥ e2hw 6 (6 - n6_js J r)) (a, b)).im = 0 := by
      have hreal_S2m : ∀ (k : ℕ) (v : Site2 6 → ℂ), (∀ x, (v x).im = 0) →
          ∀ x, ((S2m 6 ^ k *ᵥ v) x).im = 0 := by
        intro k; induction k with
        | zero => intro v hv x; simpa using hv x
        | succ k ih =>
          intro v hv x; rw [pow_succ', ← mulVec_mulVec]
          have him : ∀ y, ((S2m 6 ^ k *ᵥ v) y).im = 0 := ih v hv
          change (∑ y : Site2 6, S2m 6 x y * (S2m 6 ^ k *ᵥ v) y).im = 0
          rw [Complex.im_sum]
          apply Finset.sum_eq_zero; intro y _
          have hS2m_im : (S2m 6 x y).im = 0 := by
            rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
            simp only [S2m, Matrix.add_apply, kron, Matrix.of_apply, SmMat, transpose_apply, SpMat,
              Matrix.one_apply, Complex.add_im]
            have h1 : ((if y1.val + 1 = x1.val then (Real.sqrt (((y1.val : ℝ) + 1) * (((6 : ℕ) : ℝ) - (y1.val : ℝ))) : ℂ) else 0) *
                (if x2 = y2 then (1 : ℂ) else 0)).im = 0 := by split_ifs <;> simp
            have h2 : ((if x1 = y1 then (1 : ℂ) else 0) *
                (if y2.val + 1 = x2.val then (Real.sqrt (((y2.val : ℝ) + 1) * (((6 : ℕ) : ℝ) - (y2.val : ℝ))) : ℂ) else 0)).im = 0 := by split_ifs <;> simp
            rw [h1, h2, add_zero]
          rw [Complex.mul_im, hS2m_im, him y]; ring
      apply hreal_S2m
      intro x; simp only [e2hw, Pi.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_im,
        zero_mul, add_zero]
      have hhw_im : (hwVec 6 (6 - n6_js J r) x).im = 0 := by
        dsimp only [hwVec]; split_ifs
        · have hpow : ((-1 : ℂ) ^ x.1.val).im = 0 := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow, Complex.ofReal_im]
          simp [hpow]
        · simp
      rw [hhw_im, mul_zero]
    rw [h2, mul_zero, mul_zero]
  · simp

lemma S3p_mulVec_b6R (J : Fin 10) (r : Fin (n6_dim J)) : S3p 6 *ᵥ b6R J r = 0 := by
  unfold b6R; rw [mulVec_mulVec, ← reverse3_mul_S3p 6, ← mulVec_mulVec, S3p_mulVec_b6 J r, mulVec_zero]

lemma S3z_mulVec_b6R (J : Fin 10) (r : Fin (n6_dim J)) : S3z 6 *ᵥ b6R J r = ((J.val : ℝ) : ℂ) • b6R J r := by
  unfold b6R; rw [mulVec_mulVec, ← reverse3_mul_S3z 6, ← mulVec_mulVec, S3z_mulVec_b6 J r, mulVec_smul]

/-- Completeness of `{b6 J r}` in the highest-weight subspace `H_{6, J}` for EVERY `J : Fin 10`! -/
lemma b6_expansion (J : Fin 10) (v : Site3 6 → ℂ)
    (hSp : S3p 6 *ᵥ v = 0) (hSz : S3z 6 *ᵥ v = ((J.val : ℝ) : ℂ) • v) :
    v = ∑ r : Fin (n6_dim J), (star (b6 J r) ⬝ᵥ v) • b6 J r := by
  have hsum1 : embed12 6 (∑ j : Fin 7, pairProj 6 j) = 1 := by
    rw [pairProj_sum 6]; ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [embed12, Matrix.of_apply, Matrix.one_apply]
    by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : c = c' <;> simp [h1, h2, h3]
  have hv_decomp : v = ∑ j : Fin 7, embed12 6 (pairProj 6 j) *ᵥ v := by
    have h1 : v = (1 : Matrix (Site3 6) (Site3 6) ℂ) *ᵥ v := (one_mulVec v).symm
    have hsum : embed12 6 (∑ j : Fin 7, pairProj 6 j) = ∑ j : Fin 7, embed12 6 (pairProj 6 j) := by
      ext ⟨a, b, c⟩ ⟨a', b', c'⟩
      simp only [embed12, Matrix.of_apply, Matrix.sum_apply]
      by_cases hc : c = c' <;> simp [hc]
    conv_lhs => rw [h1, ← hsum1, hsum, Matrix.sum_mulVec]
  have hcomm_P : ∀ j : Fin 7,
      embed12 6 (pairProj 6 j) * S3p 6 = S3p 6 * embed12 6 (pairProj 6 j) ∧
      embed12 6 (pairProj 6 j) * S3z 6 = S3z 6 * embed12 6 (pairProj 6 j) := by
    intro j
    have hP_inv : IsSU2Invariant2 6 (pairProj 6 j) := by
      rw [IsSU2Invariant2_iff_pmz]
      refine ⟨?_, comm_pairProj_S2m 6 j, ?_⟩
      · have hC := sub_eq_zero.mp (comm_casimir2_S2p 6)
        have hlin : ∀ (a c : ℂ), (a • (casimir2 6 - c • (1 : Matrix (Site2 6) (Site2 6) ℂ))) * S2p 6 =
            S2p 6 * (a • (casimir2 6 - c • (1 : Matrix (Site2 6) (Site2 6) ℂ))) := by
          intro a c; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one, hC]
        have hprod : ∀ (L : List (Matrix (Site2 6) (Site2 6) ℂ)),
            (∀ M ∈ L, M * S2p 6 = S2p 6 * M) → L.prod * S2p 6 = S2p 6 * L.prod := by
          intro L hL; induction L with
          | nil => simp
          | cons A rest ih =>
            rw [List.prod_cons, Matrix.mul_assoc, ih (fun M hM => hL M (List.mem_cons_of_mem A hM)),
                ← Matrix.mul_assoc, hL A List.mem_cons_self, Matrix.mul_assoc]
        apply sub_eq_zero.mpr; unfold pairProj; apply hprod; intro M hM; rw [List.mem_map] at hM
        rcases hM with ⟨k, _, rfl⟩; exact hlin _ _
      · have hC := sub_eq_zero.mp (comm_casimir2_S2z 6)
        have hlin : ∀ (a c : ℂ), (a • (casimir2 6 - c • (1 : Matrix (Site2 6) (Site2 6) ℂ))) * S2z 6 =
            S2z 6 * (a • (casimir2 6 - c • (1 : Matrix (Site2 6) (Site2 6) ℂ))) := by
          intro a c; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one, hC]
        have hprod : ∀ (L : List (Matrix (Site2 6) (Site2 6) ℂ)),
            (∀ M ∈ L, M * S2z 6 = S2z 6 * M) → L.prod * S2z 6 = S2z 6 * L.prod := by
          intro L hL; induction L with
          | nil => simp
          | cons A rest ih =>
            rw [List.prod_cons, Matrix.mul_assoc, ih (fun M hM => hL M (List.mem_cons_of_mem A hM)),
                ← Matrix.mul_assoc, hL A List.mem_cons_self, Matrix.mul_assoc]
        apply sub_eq_zero.mpr; unfold pairProj; apply hprod; intro M hM; rw [List.mem_map] at hM
        rcases hM with ⟨k, _, rfl⟩; exact hlin _ _
    have hpmz := (IsSU2Invariant2_iff_pmz 6 (pairProj 6 j)).mp hP_inv
    constructor
    · rw [S3p, Matrix.mul_add, Matrix.add_mul, ← embed12_mul, ← embed12_mul,
          sub_eq_zero.mp hpmz.1, embed12_comm_op3]
    · rw [S3z, Matrix.mul_add, Matrix.add_mul, ← embed12_mul, ← embed12_mul,
          sub_eq_zero.mp hpmz.2.2, embed12_comm_op3]
  have hw_slice : ∀ (j : Fin 7) (w : Site3 6 → ℂ),
      embed12 6 (pairProj 6 j) *ᵥ w = w →
      S3z 6 *ᵥ w = ((J.val : ℝ) : ℂ) • w →
      ∀ c : Fin 7,
        (¬(J.val ≤ j.val + 3 ∧ c.val ≤ j.val + 3 - J.val ∧ j.val + 3 - J.val - c.val ≤ 2 * j.val) →
          ∀ x : Site2 6, w (x.1, x.2, c) = 0) ∧
        (J.val ≤ j.val + 3 ∧ c.val ≤ j.val + 3 - J.val ∧ j.val + 3 - J.val - c.val ≤ 2 * j.val →
          ∃ α : ℂ, (fun x : Site2 6 => w (x.1, x.2, c)) =
            α • (S2m 6 ^ (j.val + 3 - J.val - c.val) *ᵥ hwVec 6 (6 - j.val))) := by
    intro j w hwP hwSz c
    let u : Site2 6 → ℂ := fun x => w (x.1, x.2, c)
    have hcard : Fintype.card (CGIdx 6) = Module.finrank ℂ (Site2 6 → ℂ) := by
      rw [Module.finrank_pi]; exact card_CGIdx 6
    let B := basisOfLinearIndependentOfCardEqFinrank (cgVec_linearIndependent 6) hcard
    have hB_eq : ∀ idx : CGIdx 6, B idx = cgVec 6 idx := fun idx => by
      simp [B, basisOfLinearIndependentOfCardEqFinrank]
    have hu_exp : u = ∑ idx : CGIdx 6, B.repr u idx • cgVec 6 idx := by
      have h := (B.sum_repr u).symm; simp_rw [hB_eq] at h; exact h
    have huP : pairProj 6 j *ᵥ u = u := by
      ext x; have := congrFun hwP (x.1, x.2, c); rwa [embed12_mulVec_apply] at this
    have huSz : S2z 6 *ᵥ u = (((J.val : ℂ) + (c.val : ℂ) - 3)) • u := by
      ext ⟨a, b⟩
      have h := congrFun hwSz (a, b, c)
      rw [S3z, add_mulVec, Pi.add_apply, embed12_mulVec_apply, op3_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
      have h3 : ∑ c' : Fin 7, SzMat 6 c c' * w (a, b, c') = ((3 - (c.val : ℂ))) * u (a, b) := by
        rw [Finset.sum_eq_single c]
        · simp only [SzMat, spinWeight, diagonal_apply_eq, u]; push_cast; ring
        · intro c' _ hc'; simp [SzMat, Ne.symm hc']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [h3] at h
      change (S2z 6 *ᵥ u) (a, b) = _
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination h
    have hcoeff_j : ∀ idx : CGIdx 6, idx.1 ≠ j → B.repr u idx = 0 := by
      intro idx hj
      have h1 : pairProj 6 j *ᵥ u = ∑ idx' : CGIdx 6, B.repr u idx' • (pairProj 6 j *ᵥ cgVec 6 idx') := by
        conv_lhs => rw [hu_exp]
        rw [mulVec_sum]; apply Finset.sum_congr rfl; intro idx' _; rw [mulVec_smul]
      rw [huP] at h1
      have h2 : ∑ idx' : CGIdx 6, (if idx'.1 = j then (0 : ℂ) else B.repr u idx') • cgVec 6 idx' = 0 := by
        have hsub : (∑ idx' : CGIdx 6, B.repr u idx' • cgVec 6 idx') -
                    (∑ idx' : CGIdx 6, B.repr u idx' • (pairProj 6 j *ᵥ cgVec 6 idx')) = 0 := by
          rw [← hu_exp, ← h1, sub_self]
        rw [← Finset.sum_sub_distrib] at hsub
        convert hsub using 2 with idx'
        rw [pairProj_mulVec_cgVec]
        by_cases he : idx'.1 = j <;> simp [he]
      have hli := (Fintype.linearIndependent_iff.mp (cgVec_linearIndependent 6)) _ h2 idx
      simpa [hj] using hli
    have hcoeff_m : ∀ idx : CGIdx 6, idx.1 = j → (j.val : ℤ) - (idx.2.val : ℤ) ≠ (J.val : ℤ) + (c.val : ℤ) - 3 →
        B.repr u idx = 0 := by
      intro idx hj hmne
      have h1 : (((J.val : ℂ) + (c.val : ℂ) - 3)) • u =
          ∑ idx' : CGIdx 6, S2z 6 *ᵥ (B.repr u idx' • cgVec 6 idx') := by
        rw [← huSz]; conv_lhs => rw [hu_exp]
        rw [mulVec_sum]
      have h2 : ∑ idx' : CGIdx 6,
          (B.repr u idx' * (((idx'.1.val : ℂ) - (idx'.2.val : ℂ)) - ((J.val : ℂ) + (c.val : ℂ) - 3))) • cgVec 6 idx' = 0 := by
        have hsub : (∑ idx' : CGIdx 6, B.repr u idx' • (S2z 6 *ᵥ cgVec 6 idx')) -
                    (((J.val : ℂ) + (c.val : ℂ) - 3)) • (∑ idx' : CGIdx 6, B.repr u idx' • cgVec 6 idx') = 0 := by
          rw [← hu_exp]; simp only [mulVec_smul] at h1; rw [← h1, sub_self]
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib] at hsub
        convert hsub using 2 with idx'
        rw [S2z_mulVec_cgVec, smul_smul, smul_smul, ← sub_smul]; congr 1; ring
      have hli := (Fintype.linearIndependent_iff.mp (cgVec_linearIndependent 6)) _ h2 idx
      have hneC : (((idx.1.val : ℂ) - (idx.2.val : ℂ)) - ((J.val : ℂ) + (c.val : ℂ) - 3)) ≠ 0 := by
        intro hz
        have hre := congrArg Complex.re hz
        simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
        have h3re : ((3 : ℂ)).re = (3 : ℝ) := by norm_num
        rw [h3re] at hre
        have hZ : (idx.1.val : ℤ) - (idx.2.val : ℤ) = (J.val : ℤ) + (c.val : ℤ) - 3 := by
          have : (((idx.1.val : ℤ) - (idx.2.val : ℤ) : ℤ) : ℝ) = (((J.val : ℤ) + (c.val : ℤ) - 3 : ℤ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast this
        have hjv : idx.1.val = j.val := congrArg Fin.val hj
        exact hmne (by omega)
      exact (mul_eq_zero.mp hli).resolve_right hneC
    constructor
    · intro hnot x; change u x = 0
      rw [hu_exp, Finset.sum_eq_zero]
      · rfl
      · intro idx _
        by_cases h1 : idx.1 = j
        · have hne : (j.val : ℤ) - (idx.2.val : ℤ) ≠ (J.val : ℤ) + (c.val : ℤ) - 3 := by
            have := idx.2.isLt; have hjv : idx.1.val = j.val := congrArg Fin.val h1; omega
          rw [hcoeff_m idx h1 hne, zero_smul]
        · rw [hcoeff_j idx h1, zero_smul]
    · intro hvalid
      let idx0 : CGIdx 6 := ⟨j, ⟨j.val + 3 - J.val - c.val, by omega⟩⟩
      refine ⟨B.repr u idx0, ?_⟩
      show u = B.repr u idx0 • ((S2m 6 ^ (j.val + 3 - J.val - c.val)) *ᵥ hwVec 6 (6 - j.val))
      conv_lhs => rw [hu_exp]
      rw [Finset.sum_eq_single idx0]
      · rfl
      · intro idx _ hne
        by_cases h1 : idx.1 = j
        · have hmne : (j.val : ℤ) - (idx.2.val : ℤ) ≠ (J.val : ℤ) + (c.val : ℤ) - 3 := by
            intro heq; apply hne
            cases idx with | mk j' r' =>
              dsimp at h1 heq; subst h1
              congr 1; exact Fin.ext (by dsimp; omega)
          rw [hcoeff_m idx h1 hmne, zero_smul]
        · rw [hcoeff_j idx h1, zero_smul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hzero_of_top : ∀ (j : Fin 7) (w : Site3 6 → ℂ),
      embed12 6 (pairProj 6 j) *ᵥ w = w →
      S3p 6 *ᵥ w = 0 →
      S3z 6 *ᵥ w = ((J.val : ℝ) : ℂ) • w →
      (∀ c : Fin 7, j.val + 3 - J.val ≤ c.val → ∀ x : Site2 6, w (x.1, x.2, c) = 0) →
      w = 0 := by
    intro j w hwP hwSp hwSz htop
    have hall : ∀ (k : ℕ), k ≤ 6 → ∀ (c : Fin 7), c.val = 6 - k → ∀ x : Site2 6, w (x.1, x.2, c) = 0 := by
      intro k; induction k with
      | zero =>
        intro _ c hc x
        by_cases hge : j.val + 3 - J.val ≤ c.val
        · exact htop c hge x
        · by_cases hvalid : J.val ≤ j.val + 3 ∧ c.val ≤ j.val + 3 - J.val ∧ j.val + 3 - J.val - c.val ≤ 2 * j.val
          · rcases (hw_slice j w hwP hwSz c).2 hvalid with ⟨α, hα⟩
            have hSp6 : S2p 6 *ᵥ (fun p : Site2 6 => w (p.1, p.2, c)) = 0 := by
              ext ⟨a, b⟩
              have h := congrFun hwSp (a, b, c)
              simp only [S3p, add_mulVec, Pi.add_apply, Pi.zero_apply, embed12_mulVec_apply, op3_mulVec_apply] at h
              have h3 : ∑ c' : Fin 7, SpMat 6 c c' * w (a, b, c') = 0 := by
                apply Finset.sum_eq_zero; intro c' _
                have : ¬(c.val + 1 = c'.val) := by omega
                simp [SpMat, Matrix.of_apply, this]
              rw [h3, add_zero] at h; exact h
            rw [hα, mulVec_smul] at hSp6
            set m' := j.val + 3 - J.val - c.val - 1
            have hm1 : j.val + 3 - J.val - c.val = m' + 1 := by omega
            rw [hm1, S2p_mulVec_S2m_pow_hw 6 (6 - j.val) m' (by omega), smul_smul] at hSp6
            have hcg_ne : (S2m 6 ^ m') *ᵥ hwVec 6 (6 - j.val) ≠ 0 := by
              have hm_lt : m' < 2 * j.val + 1 := by dsimp [m']; omega
              simpa [cgVec] using cgVec_ne_zero 6 ⟨j, ⟨m', hm_lt⟩⟩
            have hα0 : α = 0 := by
              have hmul : α * (((m' + 1 : ℕ) : ℂ) * (2 * ((6 : ℂ) - ((6 - j.val : ℕ) : ℂ)) - (m' : ℂ))) = 0 := by
                have := (smul_eq_zero.mp hSp6).resolve_right hcg_ne
                simpa using this
              have hcne : (((m' + 1 : ℕ) : ℂ) * (2 * ((6 : ℂ) - ((6 - j.val : ℕ) : ℂ)) - (m' : ℂ))) ≠ 0 := by
                have h1 : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                have h2 : 2 * ((6 : ℝ) - ((6 - j.val : ℕ) : ℝ)) - (m' : ℝ) ≠ 0 := by
                  have hsub : ((6 - j.val : ℕ) : ℝ) = (6 : ℝ) - (j.val : ℝ) := Nat.cast_sub (by omega)
                  rw [hsub]
                  have : (m' : ℝ) < 2 * (j.val : ℝ) := by exact_mod_cast (show m' < 2 * j.val by omega)
                  linarith
                exact_mod_cast mul_ne_zero h1 h2
              exact (mul_eq_zero.mp hmul).resolve_right hcne
            have := congrFun hα x; rw [hα0, zero_smul] at this; exact this
          · exact (hw_slice j w hwP hwSz c).1 hvalid x
      | succ k ih =>
        intro hk6 c hc x
        by_cases hge : j.val + 3 - J.val ≤ c.val
        · exact htop c hge x
        · by_cases hvalid : J.val ≤ j.val + 3 ∧ c.val ≤ j.val + 3 - J.val ∧ j.val + 3 - J.val - c.val ≤ 2 * j.val
          · rcases (hw_slice j w hwP hwSz c).2 hvalid with ⟨α, hα⟩
            have hSp_c : S2p 6 *ᵥ (fun p : Site2 6 => w (p.1, p.2, c)) = 0 := by
              ext ⟨a, b⟩
              have h := congrFun hwSp (a, b, c)
              simp only [S3p, add_mulVec, Pi.add_apply, Pi.zero_apply, embed12_mulVec_apply, op3_mulVec_apply] at h
              have h3 : ∑ c' : Fin 7, SpMat 6 c c' * w (a, b, c') = 0 := by
                apply Finset.sum_eq_zero; intro c' _
                by_cases hc' : c.val + 1 = c'.val
                · rw [ih (by omega) c' (by omega) (a, b), mul_zero]
                · simp [SpMat, Matrix.of_apply, hc']
              rw [h3, add_zero] at h; exact h
            rw [hα, mulVec_smul] at hSp_c
            set m' := j.val + 3 - J.val - c.val - 1
            have hm1 : j.val + 3 - J.val - c.val = m' + 1 := by omega
            rw [hm1, S2p_mulVec_S2m_pow_hw 6 (6 - j.val) m' (by omega), smul_smul] at hSp_c
            have hcg_ne : (S2m 6 ^ m') *ᵥ hwVec 6 (6 - j.val) ≠ 0 := by
              have hm_lt : m' < 2 * j.val + 1 := by dsimp [m']; omega
              simpa [cgVec] using cgVec_ne_zero 6 ⟨j, ⟨m', hm_lt⟩⟩
            have hα0 : α = 0 := by
              have hmul : α * (((m' + 1 : ℕ) : ℂ) * (2 * ((6 : ℂ) - ((6 - j.val : ℕ) : ℂ)) - (m' : ℂ))) = 0 := by
                have := (smul_eq_zero.mp hSp_c).resolve_right hcg_ne
                simpa using this
              have hcne : (((m' + 1 : ℕ) : ℂ) * (2 * ((6 : ℂ) - ((6 - j.val : ℕ) : ℂ)) - (m' : ℂ))) ≠ 0 := by
                have h1 : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                have h2 : 2 * ((6 : ℝ) - ((6 - j.val : ℕ) : ℝ)) - (m' : ℝ) ≠ 0 := by
                  have hsub : ((6 - j.val : ℕ) : ℝ) = (6 : ℝ) - (j.val : ℝ) := Nat.cast_sub (by omega)
                  rw [hsub]
                  have : (m' : ℝ) < 2 * (j.val : ℝ) := by exact_mod_cast (show m' < 2 * j.val by omega)
                  linarith
                exact_mod_cast mul_ne_zero h1 h2
              exact (mul_eq_zero.mp hmul).resolve_right hcne
            have := congrFun hα x; rw [hα0, zero_smul] at this; exact this
          · exact (hw_slice j w hwP hwSz c).1 hvalid x
    ext ⟨a, b, c⟩; exact hall (6 - c.val) (by omega) c (by omega) (a, b)
  have hw_props : ∀ j : Fin 7,
      embed12 6 (pairProj 6 j) *ᵥ (embed12 6 (pairProj 6 j) *ᵥ v) = embed12 6 (pairProj 6 j) *ᵥ v ∧
      S3p 6 *ᵥ (embed12 6 (pairProj 6 j) *ᵥ v) = 0 ∧
      S3z 6 *ᵥ (embed12 6 (pairProj 6 j) *ᵥ v) = ((J.val : ℝ) : ℂ) • (embed12 6 (pairProj 6 j) *ᵥ v) := by
    intro j; refine ⟨?_, ?_, ?_⟩
    · rw [mulVec_mulVec, ← embed12_mul, pairProj_sq]
    · rw [mulVec_mulVec, ← (hcomm_P j).1, ← mulVec_mulVec, hSp, mulVec_zero]
    · rw [mulVec_mulVec, ← (hcomm_P j).2, ← mulVec_mulVec, hSz, mulVec_smul]
  have hw_out : ∀ j : Fin 7, (j.val < n6_jmin J ∨ n6_jmin J + n6_dim J ≤ j.val) →
      embed12 6 (pairProj 6 j) *ᵥ v = 0 := by
    intro j hout
    rcases hw_props j with ⟨h1, h2, h3⟩
    have htri : ¬(J.val ≤ j.val + 3 ∧ j.val ≤ J.val + 3 ∧ 3 ≤ J.val + j.val) := by
      fin_cases J <;> (dsimp [n6_jmin, n6_dim] at hout ⊢; omega)
    by_cases hlow : J.val + j.val < 3
    · -- Upward induction on `c`: `slice(0) = 0` since `j + 3 - J > 2 * j`, and `S3p *ᵥ w = 0` propagates `slice(c) = 0 → slice(c+1) = 0`!
      have hup : ∀ (k : ℕ) (c : Fin 7), c.val = k → ∀ x : Site2 6, (embed12 6 (pairProj 6 j) *ᵥ v) (x.1, x.2, c) = 0 := by
        intro k; induction k with
        | zero =>
          intro c hc x
          exact (hw_slice j _ h1 h3 c).1 (by omega) x
        | succ k ih =>
          intro c hc x
          let cm : Fin 7 := ⟨k, by omega⟩
          have h0 := congrFun h2 (x.1, x.2, cm)
          rw [S3p, add_mulVec, Pi.add_apply, Pi.zero_apply, embed12_mulVec_apply, op3_mulVec_apply] at h0
          have h12_0 : (fun p : Site2 6 => (embed12 6 (pairProj 6 j) *ᵥ v) (p.1, p.2, cm)) = 0 := by
            ext p; exact ih cm rfl p
          rw [h12_0, mulVec_zero, Pi.zero_apply, zero_add, Finset.sum_eq_single c] at h0
          · simp only [SpMat, Matrix.of_apply, show cm.val + 1 = c.val by dsimp [cm]; omega, ↓reduceIte] at h0
            have hne : (Real.sqrt ((((cm.val : ℕ) : ℝ) + 1) * (((6 : ℕ) : ℝ) - ((cm.val : ℕ) : ℝ))) : ℂ) ≠ 0 := by
              rw [Complex.ofReal_ne_zero]; apply ne_of_gt; apply Real.sqrt_pos.mpr
              have hlt : cm.val < 6 := by dsimp [cm]; omega
              have : ((cm.val : ℕ) : ℝ) < ((6 : ℕ) : ℝ) := by exact_mod_cast hlt
              nlinarith
            exact (mul_eq_zero.mp h0).resolve_left hne
          · intro c' _ hc'
            have : cm.val + 1 ≠ c'.val := fun h => hc' (Fin.ext (by dsimp [cm] at h; omega))
            simp [SpMat, Matrix.of_apply, this]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      ext ⟨a, b, c⟩; exact hup c.val c rfl (a, b)
    · apply hzero_of_top j _ h1 h2 h3
      intro c hc x
      have hc7 := c.isLt
      exact (hw_slice j _ h1 h3 c).1 (fun ⟨hA, _, _⟩ => by omega) x
  have hw_in : ∀ r : Fin (n6_dim J),
      embed12 6 (pairProj 6 ⟨n6_js J r, by have := (n6_js_bounds J r).1; omega⟩) *ᵥ v =
        (star (b6 J r) ⬝ᵥ v) • b6 J r := by
    intro r
    rcases n6_js_bounds J r with ⟨hj6, hid, hdi6, hsum12⟩
    let j : Fin 7 := ⟨n6_js J r, by omega⟩
    let w := embed12 6 (pairProj 6 j) *ᵥ v
    rcases hw_props j with ⟨h1, h2, h3⟩
    let ctop : Fin 7 := ⟨j.val + 3 - J.val, by have := J.isLt; dsimp [j]; omega⟩
    have hctop_eq : ctop.val = (9 - J.val) - (6 - n6_js J r) := by dsimp [ctop, j]; omega
    have hctop_b6 : (fun p : Site2 6 => b6 J r (p.1, p.2, ctop)) =
        (((Real.sqrt (v3LNormSq 6 (9 - J.val) (6 - n6_js J r)))⁻¹ *
          (Real.sqrt (hwVecNormSq 6 (6 - n6_js J r)))⁻¹ : ℝ) : ℂ) • hwVec 6 (6 - n6_js J r) := by
      ext ⟨a, b⟩
      simp only [b6, e3L, v3L, hctop_eq, le_refl, ↓reduceIte, Nat.sub_self, coeff3L_zero,
        Complex.ofReal_one, one_mul, pow_zero, one_mulVec, e2hw, Pi.smul_apply, Complex.real_smul]
      push_cast; ring
    have hβ_ne : (((Real.sqrt (v3LNormSq 6 (9 - J.val) (6 - n6_js J r)))⁻¹ *
        (Real.sqrt (hwVecNormSq 6 (6 - n6_js J r)))⁻¹ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      have := Real.sqrt_pos.mpr (v3LNormSq_pos (n := 6) (d := 9 - J.val) (i := 6 - n6_js J r))
      have := Real.sqrt_pos.mpr (hwVecNormSq_pos (n := 6) (i := 6 - n6_js J r) (by omega))
      positivity
    rcases (hw_slice j w h1 h3 ctop).2 (by dsimp [j, ctop]; omega) with ⟨α, hα⟩
    set γ : ℂ := α / (((Real.sqrt (v3LNormSq 6 (9 - J.val) (6 - n6_js J r)))⁻¹ *
        (Real.sqrt (hwVecNormSq 6 (6 - n6_js J r)))⁻¹ : ℝ) : ℂ)
    have hγ : (fun p : Site2 6 => w (p.1, p.2, ctop)) = γ • (fun p : Site2 6 => b6 J r (p.1, p.2, ctop)) := by
      rw [hctop_b6, smul_smul, div_mul_cancel₀ _ hβ_ne]
      simpa [j, ctop, Nat.sub_self] using hα
    have hw_eq : w = γ • b6 J r := by
      apply sub_eq_zero.mp
      apply hzero_of_top j (w - γ • b6 J r)
      · rw [mulVec_sub, mulVec_smul, h1, embed12_pairProj_b6]; simp [j, w]
      · rw [mulVec_sub, mulVec_smul, h2, S3p_mulVec_b6, smul_zero, sub_self]
      · rw [mulVec_sub, mulVec_smul, h3, S3z_mulVec_b6, smul_sub, smul_comm]
      · intro c hc x
        by_cases hceq : c = ctop
        · subst hceq; have := congrFun hγ x
          simp only [Pi.sub_apply, Pi.smul_apply] at this ⊢; rw [this, sub_self]
        · have hgt : j.val + 3 - J.val < c.val := by
            have : c.val ≠ j.val + 3 - J.val := fun h => hceq (Fin.ext h); omega
          have hw0 := (hw_slice j w h1 h3 c).1 (by omega) x
          have hb0 : b6 J r (x.1, x.2, c) = 0 := by
            dsimp only [b6, e3L, Pi.smul_apply, Complex.real_smul, v3L]
            rw [if_neg (by have := J.isLt; dsimp [j] at hgt; omega), mul_zero]
          simp [hw0, hb0]
    have hγ_eq : γ = star (b6 J r) ⬝ᵥ v := by
      have hP_herm : (embed12 6 (pairProj 6 j))ᴴ = embed12 6 (pairProj 6 j) := by
        rw [embed12_conjTranspose, pairProj_conjTranspose]
      have hdot : star (b6 J r) ⬝ᵥ w = γ := by
        rw [hw_eq, dotProduct_smul, smul_eq_mul, b6_dot_self, mul_one]
      rw [← hdot]; dsimp only [w]
      rw [dotProduct_mulVec_conjTranspose, hP_herm, embed12_pairProj_b6]; simp [j]
    dsimp only [w] at hw_eq; rw [hw_eq, hγ_eq]
  conv_lhs => rw [hv_decomp]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 7 => n6_jmin J ≤ j.val ∧ j.val < n6_jmin J + n6_dim J)]
  have hzero_out : ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => ¬(n6_jmin J ≤ j.val ∧ j.val < n6_jmin J + n6_dim J)),
      embed12 6 (pairProj 6 j) *ᵥ v = 0 := by
    apply Finset.sum_eq_zero; intro j hj
    have hnot := (Finset.mem_filter.mp hj).2
    exact hw_out j (by omega)
  rw [hzero_out, add_zero]
  symm
  apply Finset.sum_bij (fun r _ => ⟨n6_js J r, by have := (n6_js_bounds J r).1; omega⟩)
  · intro r _; apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [n6_js]; omega
  · intro r₁ _ r₂ _ h; apply Fin.ext
    have := congrArg Fin.val h; dsimp [n6_js] at this; omega
  · intro j hj
    have hmem := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.val - n6_jmin J, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext; dsimp [n6_js]; omega
  · intro r _; exact (hw_in r).symm

/-! ### 6. Physical Recoupling Matrix `F_n6_phys J` & Unconditional `physicalRC_familyV` -/

noncomputable def F_n6_phys_mat (J : Fin 10) : Matrix (Fin (n6_dim J)) (Fin (n6_dim J)) ℝ :=
  Matrix.of fun r s => (star (b6 J r) ⬝ᵥ b6R J s).re

lemma F_n6_phys_cast (J : Fin 10) (r s : Fin (n6_dim J)) :
    ((F_n6_phys_mat J r s : ℝ) : ℂ) = star (b6 J r) ⬝ᵥ b6R J s := by
  dsimp only [F_n6_phys_mat, Matrix.of_apply]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im, dotProduct, Complex.im_sum, Pi.star_apply, RCLike.star_def]
    symm; apply Finset.sum_eq_zero; intro p _
    have h1 : (b6 J r p).im = 0 := b6_real J r p
    have h2 : (b6R J s p).im = 0 := by
      rcases p with ⟨a, b, c⟩
      have hrev : b6R J s (a, b, c) = b6 J s (c, b, a) := by
        dsimp only [b6R]; simp only [mulVec, dotProduct, reverse3, Matrix.of_apply]
        rw [Finset.sum_eq_single (c, b, a)]
        · simp
        · intro ⟨x, y, z⟩ _ hne; by_cases h : a = z ∧ b = y ∧ c = x
          · exact absurd (Prod.ext h.2.2.symm (Prod.ext h.2.1.symm h.1.symm)) hne
          · simp [h]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hrev]; exact b6_real J s (c, b, a)
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, h1, h2]; ring

noncomputable def F_n6_phys (J : Fin 10) : SymmInvolution (n6_dim J) where
  mat := F_n6_phys_mat J
  symm := by
    ext r s; apply Complex.ofReal_injective
    simp only [transpose_apply, F_n6_phys_cast, b6R]
    have hrev_herm : (reverse3 6)ᴴ = reverse3 6 := by
      ext ⟨a, b, c⟩ ⟨a', b', c'⟩
      simp only [conjTranspose_apply, reverse3, Matrix.of_apply]
      by_cases h1 : a = c' <;> by_cases h2 : b = b' <;> by_cases h3 : c = a' <;> simp [h1, h2, h3, Ne.symm]
    have h1 := dotProduct_mulVec_conjTranspose (reverse3 6) (b6 J s) (b6 J r)
    rw [hrev_herm] at h1
    have h2 : star (b6 J s) ⬝ᵥ (reverse3 6 *ᵥ b6 J r) = star (star (b6 J r) ⬝ᵥ b6R J s) := by
      rw [h1]; simp [b6R, dotProduct, star_sum, star_mul', mul_comm]
    rw [h2, ← F_n6_phys_cast J r s]; simp only [RCLike.star_def, Complex.conj_ofReal]; exact F_n6_phys_cast J r s
  sq := by
    ext r s; apply Complex.ofReal_injective
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, F_n6_phys_cast]
    have hexp := b6_expansion J (b6R J s) (S3p_mulVec_b6R J s) (S3z_mulVec_b6R J s)
    have hrev := congrArg (reverse3 6 *ᵥ ·) hexp
    have hrevL : reverse3 6 *ᵥ b6R J s = b6 J s := by
      unfold b6R; rw [mulVec_mulVec, reverse3_sq 6, one_mulVec]
    rw [hrevL, mulVec_sum] at hrev
    have hdot := congrArg (star (b6 J r) ⬝ᵥ ·) hrev
    rw [b6_orthonormal J r s, dotProduct_sum] at hdot
    rw [show ((1 : Matrix (Fin (n6_dim J)) (Fin (n6_dim J)) ℝ) r s : ℂ) = if r = s then 1 else 0 by
      by_cases h : r = s <;> simp [h, Matrix.one_apply]]
    rw [hdot]; apply Finset.sum_congr rfl; intro k _
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul]; change _ = _ * (star (b6 J r) ⬝ᵥ b6R J k); ring

lemma F_n6_phys_blockRC (J : Fin 10) :
    BlockRC (F_n6_phys J).mat
      (fun i => (familyV_aZ_j (n6_js J i) : ℝ) / (familyV_Da : ℝ))
      (fun i => (familyV_eZ_j (n6_js J i) : ℝ) / (familyV_De : ℝ)) := by
  let D : Matrix (Fin (n6_dim J)) (Fin (n6_dim J)) ℝ :=
    diagonal (fun i : Fin (n6_dim J) => (((n6_jmin J + i.val) * (n6_jmin J + i.val + 1) : ℕ) : ℝ))
  let T : Matrix (Fin (n6_dim J)) (Fin (n6_dim J)) ℝ := (F_n6_phys J).mat * D * (F_n6_phys J).mat
  have h12_C : ∀ r : Fin (n6_dim J),
      embed12 6 (casimir2 6) *ᵥ b6 J r = ∑ k : Fin (n6_dim J), ((D k r : ℝ) : ℂ) • b6 J k := by
    intro r; rw [Finset.sum_eq_single r]
    · simp only [D, diagonal_apply_eq]; exact embed12_casimir2_b6 J r
    · intro k _ hk; simp [D, diagonal_apply, hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h23_C : ∀ r : Fin (n6_dim J),
      embed23 6 (casimir2 6) *ᵥ b6 J r = ∑ k : Fin (n6_dim J), ((T k r : ℝ) : ℂ) • b6 J k := by
    intro r
    rw [← reverse3_mul_embed12_mul_reverse3 6 (casimir2 6) (comm_swapOp_casimir2 6),
        Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    change reverse3 6 *ᵥ (embed12 6 (casimir2 6) *ᵥ b6R J r) = _
    have hexp := b6_expansion J (b6R J r) (S3p_mulVec_b6R J r) (S3z_mulVec_b6R J r)
    have hstep1 : embed12 6 (casimir2 6) *ᵥ b6R J r =
        ∑ m : Fin (n6_dim J), ((star (b6 J m) ⬝ᵥ b6R J r) * ((D m m : ℝ) : ℂ)) • b6 J m := by
      conv_lhs => rw [hexp]
      rw [mulVec_sum]; apply Finset.sum_congr rfl; intro m _
      rw [mulVec_smul, embed12_casimir2_b6 J m, smul_smul]; congr 1; simp only [D, diagonal_apply_eq, n6_js]; push_cast; ring
    rw [hstep1, mulVec_sum]
    have hstep2 : ∀ m : Fin (n6_dim J),
        reverse3 6 *ᵥ (((star (b6 J m) ⬝ᵥ b6R J r) * ((D m m : ℝ) : ℂ)) • b6 J m) =
        ∑ k : Fin (n6_dim J), ((star (b6 J k) ⬝ᵥ b6R J m) * ((D m m : ℝ) : ℂ) *
          (star (b6 J m) ⬝ᵥ b6R J r)) • b6 J k := by
      intro m; rw [mulVec_smul]; change _ • b6R J m = _
      conv_lhs => rw [b6_expansion J (b6R J m) (S3p_mulVec_b6R J m) (S3z_mulVec_b6R J m)]
      rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro k _; rw [smul_smul]; congr 1; ring
    simp_rw [hstep2]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [← Finset.sum_smul]; congr 1
    dsimp only [T, F_n6_phys]
    rw [Matrix.mul_apply]
    simp only [D, Matrix.mul_diagonal, diagonal_apply_eq, Complex.ofReal_sum, Complex.ofReal_mul, F_n6_phys_cast]
  have hmul : ∀ {M N : Matrix (Site3 6) (Site3 6) ℂ} {X Y : Matrix (Fin (n6_dim J)) (Fin (n6_dim J)) ℝ},
      (∀ r, M *ᵥ b6 J r = ∑ k, (X k r : ℂ) • b6 J k) →
      (∀ r, N *ᵥ b6 J r = ∑ k, (Y k r : ℂ) • b6 J k) →
      ∀ r, (M * N) *ᵥ b6 J r = ∑ k, (((X * Y) k r : ℝ) : ℂ) • b6 J k := by
    intro M N X Y hM hN r
    rw [← mulVec_mulVec, hN r, mulVec_sum]
    have h1 : ∀ m, M *ᵥ ((Y m r : ℂ) • b6 J m) = ∑ k, ((X k m : ℂ) * (Y m r : ℂ)) • b6 J k := by
      intro m; rw [mulVec_smul, hM m, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro k _; rw [smul_smul, mul_comm]
    simp_rw [h1]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [← Finset.sum_smul]; congr 1; simp [Matrix.mul_apply]
  have hC3_b6 : ∀ r : Fin (n6_dim J),
      casimir3 6 *ᵥ b6 J r = (((J.val * (J.val + 1) : ℕ) : ℂ)) • b6 J r := by
    intro r; rw [casimir3_eq_pm]
    simp only [add_mulVec, ← mulVec_mulVec, S3p_mulVec_b6 J r, mulVec_zero, zero_add,
      pow_two, S3z_mulVec_b6 J r, mulVec_smul, smul_smul, ← add_smul]
    congr 1; push_cast; ring
  have hT_dot : ∀ r s : Fin (n6_dim J),
      ((T r s : ℝ) : ℂ) = star (b6 J r) ⬝ᵥ (embed23 6 (casimir2 6) *ᵥ b6 J s) := by
    intro r s; rw [h23_C s, dotProduct_sum, Finset.sum_eq_single r]
    · rw [dotProduct_smul, smul_eq_mul, b6_dot_self, mul_one]
    · intro k _ hk; rw [dotProduct_smul, smul_eq_mul, b6_orthonormal J r k, if_neg (Ne.symm hk), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- 1. Diagonal of `T`:
  have hT_diag : ∀ r : Fin (n6_dim J),
      T r r = (((J.val * (J.val + 1) + 36 : ℕ) : ℝ) - (((n6_jmin J + r.val) * (n6_jmin J + r.val + 1) : ℕ) : ℝ)) / 2 := by
    intro r; apply Complex.ofReal_injective; rw [hT_dot r r]
    have h := congrArg (fun M => star (b6 J r) ⬝ᵥ (M *ᵥ b6 J r)) (C12_add_C23_add_C13 6)
    have hswap_herm : (embed12 6 (swapOp 6))ᴴ = embed12 6 (swapOp 6) := by
      rw [embed12_conjTranspose]; congr 1; ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [conjTranspose_apply, swapOp, Matrix.of_apply]
      by_cases h1 : a = b' <;> by_cases h2 : b = a' <;> simp [h1, h2, Ne.symm]
    have hC13 : star (b6 J r) ⬝ᵥ ((embed12 6 (swapOp 6) * embed23 6 (casimir2 6) * embed12 6 (swapOp 6)) *ᵥ b6 J r) =
        star (b6 J r) ⬝ᵥ (embed23 6 (casimir2 6) *ᵥ b6 J r) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, embed12_swapOp_b6 J r,
          mulVec_smul, mulVec_smul, dotProduct_smul, smul_eq_mul,
          dotProduct_mulVec_conjTranspose, hswap_herm, embed12_swapOp_b6 J r]
      have hst : star (((-1 : ℂ) ^ (6 - n6_js J r)) • b6 J r) = ((-1 : ℂ) ^ (6 - n6_js J r)) • star (b6 J r) := by
        ext p; simp [star_mul']
      rw [hst, smul_dotProduct, smul_eq_mul]
      have hsgn : ((-1 : ℂ) ^ (6 - n6_js J r)) * ((-1 : ℂ) ^ (6 - n6_js J r)) = 1 := by rw [← mul_pow]; norm_num
      linear_combination (star (b6 J r) ⬝ᵥ (embed23 6 (casimir2 6) *ᵥ b6 J r)) * hsgn
    simp only [add_mulVec, dotProduct_add, Matrix.smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      embed12_casimir2_b6 J r, hC3_b6 r, hC13, b6_dot_self J r, mul_one] at h
    dsimp [n6_js] at h; push_cast at h ⊢; linear_combination (1 / 2 : ℂ) * h
  -- 2. Tridiagonality of `T` (from `C12_C23_double_comm 6`):
  have hT_tri : ∀ r s : Fin (n6_dim J), r.val + 1 < s.val ∨ s.val + 1 < r.val → T r s = 0 := by
    intro r s hfar; apply Complex.ofReal_injective; rw [hT_dot r s, Complex.ofReal_zero]
    have h := congrArg (fun M => star (b6 J r) ⬝ᵥ (M *ᵥ b6 J s)) (C12_C23_double_comm 6)
    have hC12_herm : (embed12 6 (casimir2 6))ᴴ = embed12 6 (casimir2 6) := by
      rw [embed12_conjTranspose, casimir2_conjTranspose 6]
    have h12_left : ∀ v : Site3 6 → ℂ,
        star (b6 J r) ⬝ᵥ (embed12 6 (casimir2 6) *ᵥ v) = (((n6_js J r * (n6_js J r + 1) : ℕ) : ℂ)) * (star (b6 J r) ⬝ᵥ v) := by
      intro v; rw [dotProduct_mulVec_conjTranspose, hC12_herm, embed12_casimir2_b6 J r]
      have hst : star ((((n6_js J r * (n6_js J r + 1) : ℕ) : ℂ)) • b6 J r) =
          (((n6_js J r * (n6_js J r + 1) : ℕ) : ℂ)) • star (b6 J r) := by ext p; simp [star_mul']
      rw [hst, smul_dotProduct, smul_eq_mul]
    have h0_rs : star (b6 J r) ⬝ᵥ b6 J s = 0 := by
      rw [b6_orthonormal J r s, if_neg (by intro he; subst he; omega)]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, embed12_casimir2_b6 J s, hC3_b6 s, one_mulVec,
      mulVec_smul, h12_left, h0_rs, mul_zero, add_zero, sub_zero] at h
    set lr : ℂ := ((n6_js J r * (n6_js J r + 1) : ℕ) : ℂ)
    set ls : ℂ := ((n6_js J s * (n6_js J s + 1) : ℕ) : ℂ)
    have hmul : ((lr - ls) ^ 2 - 2 * (lr + ls)) * (star (b6 J r) ⬝ᵥ (embed23 6 (casimir2 6) *ᵥ b6 J s)) = 0 := by
      linear_combination h
    have hne : (lr - ls) ^ 2 - 2 * (lr + ls) ≠ 0 := by
      intro hz
      have hre := congrArg Complex.re hz
      have hR : (((n6_js J r : ℝ) * ((n6_js J r : ℝ) + 1) - (n6_js J s : ℝ) * ((n6_js J s : ℝ) + 1)) ^ 2 -
          2 * ((n6_js J r : ℝ) * ((n6_js J r : ℝ) + 1) + (n6_js J s : ℝ) * ((n6_js J s : ℝ) + 1))) = 0 := by
        have hcast : ((lr - ls) ^ 2 - 2 * (lr + ls)).re =
            (((n6_js J r : ℝ) * ((n6_js J r : ℝ) + 1) - (n6_js J s : ℝ) * ((n6_js J s : ℝ) + 1)) ^ 2 -
              2 * ((n6_js J r : ℝ) * ((n6_js J r : ℝ) + 1) + (n6_js J s : ℝ) * ((n6_js J s : ℝ) + 1))) := by
          dsimp only [lr, ls]
          have : ((((n6_js J r * (n6_js J r + 1) : ℕ) : ℂ) - ((n6_js J s * (n6_js J s + 1) : ℕ) : ℂ)) ^ 2 -
              2 * (((n6_js J r * (n6_js J r + 1) : ℕ) : ℂ) + ((n6_js J s * (n6_js J s + 1) : ℕ) : ℂ))) =
              ((((n6_js J r : ℝ) * ((n6_js J r : ℝ) + 1) - (n6_js J s : ℝ) * ((n6_js J s : ℝ) + 1)) ^ 2 -
                2 * ((n6_js J r : ℝ) * ((n6_js J r : ℝ) + 1) + (n6_js J s : ℝ) * ((n6_js J s : ℝ) + 1)) : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, Complex.ofReal_re]
        rw [← hcast, hre, Complex.zero_re]
      have hfac : (((n6_js J r : ℝ) - (n6_js J s : ℝ)) ^ 2 - 1) * (((n6_js J r : ℝ) + (n6_js J s : ℝ) + 1) ^ 2 - 1) = 0 := by
        linear_combination hR
      have h1pos : 0 < ((n6_js J r : ℝ) - (n6_js J s : ℝ)) ^ 2 - 1 := by
        rcases hfar with hlt | hlt
        · have : (n6_js J r : ℝ) + 2 ≤ (n6_js J s : ℝ) := by exact_mod_cast (show n6_js J r + 2 ≤ n6_js J s by dsimp [n6_js]; omega)
          nlinarith
        · have : (n6_js J s : ℝ) + 2 ≤ (n6_js J r : ℝ) := by exact_mod_cast (show n6_js J s + 2 ≤ n6_js J r by dsimp [n6_js]; omega)
          nlinarith
      have h2pos : 0 < ((n6_js J r : ℝ) + (n6_js J s : ℝ) + 1) ^ 2 - 1 := by
        have hsum2 : 2 ≤ n6_js J r + n6_js J s := by rcases hfar with hlt | hlt <;> (dsimp [n6_js]; omega)
        have : (2 : ℝ) ≤ (n6_js J r : ℝ) + (n6_js J s : ℝ) := by exact_mod_cast hsum2
        nlinarith
      nlinarith
    exact (mul_eq_zero.mp hmul).resolve_left hne
  -- 3. Double-commutator diagonal identity of `T` (from `C23_C12_double_comm 6`):
  have hT_dc : ∀ r : Fin (n6_dim J),
      (T * T * D - (2 : ℝ) • (T * D * T) + D * T * T) r r =
        4 * T r r * D r r + 2 * (T * T) r r - 2 * ((J.val * (J.val + 1) + 36 : ℕ) : ℝ) * T r r := by
    intro r; apply Complex.ofReal_injective
    have h := congrArg (fun M => star (b6 J r) ⬝ᵥ (M *ᵥ b6 J r)) (C23_C12_double_comm 6)
    have hTT := hmul h23_C h23_C
    have hTD := hmul h23_C h12_C
    have hDT := hmul h12_C h23_C
    have hTTD := hmul hTT h12_C
    have hTDT := hmul hTD h23_C
    have hDTT := hmul hDT h23_C
    have hdot_mat : ∀ {M : Matrix (Site3 6) (Site3 6) ℂ} {X : Matrix (Fin (n6_dim J)) (Fin (n6_dim J)) ℝ},
        (∀ s, M *ᵥ b6 J s = ∑ k, (X k s : ℂ) • b6 J k) →
        star (b6 J r) ⬝ᵥ (M *ᵥ b6 J r) = (X r r : ℂ) := by
      intro M X hM; rw [hM r, dotProduct_sum, Finset.sum_eq_single r]
      · rw [dotProduct_smul, smul_eq_mul, b6_dot_self, mul_one]
      · intro k _ hk; rw [dotProduct_smul, smul_eq_mul, b6_orthonormal J r k, if_neg (Ne.symm hk), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hL : star (b6 J r) ⬝ᵥ
        ((embed23 6 (casimir2 6) * (embed23 6 (casimir2 6) * embed12 6 (casimir2 6) -
            embed12 6 (casimir2 6) * embed23 6 (casimir2 6)) -
          (embed23 6 (casimir2 6) * embed12 6 (casimir2 6) -
            embed12 6 (casimir2 6) * embed23 6 (casimir2 6)) * embed23 6 (casimir2 6)) *ᵥ b6 J r) =
        (((T * T * D - (2 : ℝ) • (T * D * T) + D * T * T) r r : ℝ) : ℂ) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mul_assoc]
      rw [hdot_mat hTTD, hdot_mat hTDT, hdot_mat hDTT]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
    have hR : star (b6 J r) ⬝ᵥ
        (((2 : ℂ) • (embed23 6 (casimir2 6) * embed12 6 (casimir2 6) + embed12 6 (casimir2 6) * embed23 6 (casimir2 6)) +
          (2 : ℂ) • (embed23 6 (casimir2 6) * embed23 6 (casimir2 6)) -
          (2 : ℂ) • (embed23 6 (casimir2 6) * (casimir3 6 + ((3 : ℂ) * (((((6 : ℕ) : ℝ) / 2) * (((6 : ℕ) : ℝ) / 2 + 1) : ℝ) : ℂ)) • 1))) *ᵥ b6 J r) =
        (((4 * T r r * D r r + 2 * (T * T) r r - 2 * ((J.val * (J.val + 1) + 36 : ℕ) : ℝ) * T r r : ℝ) : ℂ)) := by
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [hdot_mat hTD, hdot_mat hDT, hdot_mat hTT]
      have hlast : star (b6 J r) ⬝ᵥ
          ((embed23 6 (casimir2 6) * (casimir3 6 + ((3 : ℂ) * (((((6 : ℕ) : ℝ) / 2) * (((6 : ℕ) : ℝ) / 2 + 1) : ℝ) : ℂ)) • 1)) *ᵥ b6 J r) =
          (((J.val * (J.val + 1) + 36 : ℕ) : ℂ)) * (T r r : ℂ) := by
        rw [← mulVec_mulVec, add_mulVec, hC3_b6 r, Matrix.smul_mulVec, one_mulVec, ← add_smul,
            mulVec_smul, dotProduct_smul, smul_eq_mul, ← hT_dot r r]
        push_cast; ring
      rw [hlast]
      have hTD_rr : (T * D) r r = T r r * D r r := by dsimp only [D]; rw [Matrix.mul_diagonal]; simp
      have hDT_rr : (D * T) r r = D r r * T r r := by dsimp only [D]; rw [Matrix.diagonal_mul]; simp
      rw [hTD_rr, hDT_rr]; push_cast; ring
    rw [hL, hR] at h; exact h
  -- Apply `blockRC_of_tridiag_double_comm` with `F_n6_sector_tridiag_double_comm J` and `familyV_all_sectors_blockRC J`!
  rcases F_n6_sector_tridiag_double_comm J with ⟨hnum_diag, hnum_tri, hnum_dc⟩
  exact blockRC_of_tridiag_double_comm (n6_jmin J) ((J.val * (J.val + 1) + 36 : ℕ) : ℝ)
    (F_n6_sector J) (F_n6_phys J)
    (fun r => (hnum_diag r).trans (hT_diag r).symm)
    hnum_tri hT_tri hnum_dc hT_dc
    (fun i => (familyV_aZ_j (n6_js J i) : ℝ) / (familyV_Da : ℝ))
    (fun i => (familyV_eZ_j (n6_js J i) : ℝ) / (familyV_De : ℝ))
    (familyV_all_sectors_blockRC J)

/-- **UNCONDITIONAL PHYSICAL FAMILY V SUFFICIENCY (`E01-V` CLOSED ON `V_3^{\otimes 3}`)**:
The spin-3 (`n = 6`) `G₂` Family V Hamiltonian satisfies `PhysicalRC 6` on the full
343-dimensional Hilbert space `V_3^{\otimes 3}`! -/
theorem physicalRC_familyV :
    PhysicalRC 6 (∑ j : Fin 7, (familyV j : ℂ) • pairProj 6 j) := by
  let aV : Fin 7 → ℝ := fun j => (familyV_aZ_j j.val : ℝ) / (familyV_Da : ℝ)
  let eV : Fin 7 → ℝ := fun j => (familyV_eZ_j j.val : ℝ) / (familyV_De : ℝ)
  let hV_sc : Matrix (Site2 6) (Site2 6) ℂ := ∑ j : Fin 7, (aV j : ℂ) • pairProj 6 j
  let eV_sc : Matrix (Site2 6) (Site2 6) ℂ := ∑ j : Fin 7, (eV j : ℂ) • pairProj 6 j
  have hrc_sc : PhysicalRC 6 hV_sc := by
    refine ⟨eV_sc, ?_⟩
    apply sub_eq_zero.mp
    set M := reshetikhinD (embed12 6 hV_sc) (embed23 6 hV_sc) - (embed23 6 eV_sc - embed12 6 eV_sc)
    -- Step 1: `M` commutes with `S3p 6`, `S3m 6`, `S3z 6` because `hV_sc`, `eV_sc` are `SU(2)`-invariant!
    have hP_inv : ∀ j : Fin 7, IsSU2Invariant2 6 (pairProj 6 j) := by
      intro j; rw [IsSU2Invariant2_iff_pmz]
      refine ⟨?_, comm_pairProj_S2m 6 j, ?_⟩
      · have hC := sub_eq_zero.mp (comm_casimir2_S2p 6)
        have hlin : ∀ (a c : ℂ), (a • (casimir2 6 - c • (1 : Matrix (Site2 6) (Site2 6) ℂ))) * S2p 6 =
            S2p 6 * (a • (casimir2 6 - c • (1 : Matrix (Site2 6) (Site2 6) ℂ))) := by
          intro a c; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one, hC]
        have hprod : ∀ (L : List (Matrix (Site2 6) (Site2 6) ℂ)),
            (∀ A ∈ L, A * S2p 6 = S2p 6 * A) → L.prod * S2p 6 = S2p 6 * L.prod := by
          intro L hL; induction L with
          | nil => simp
          | cons A rest ih =>
            rw [List.prod_cons, Matrix.mul_assoc, ih (fun X hX => hL X (List.mem_cons_of_mem A hX)),
                ← Matrix.mul_assoc, hL A List.mem_cons_self, Matrix.mul_assoc]
        apply sub_eq_zero.mpr; unfold pairProj; apply hprod; intro X hX; rw [List.mem_map] at hX
        rcases hX with ⟨k, _, rfl⟩; exact hlin _ _
      · have hC := sub_eq_zero.mp (comm_casimir2_S2z 6)
        have hlin : ∀ (a c : ℂ), (a • (casimir2 6 - c • (1 : Matrix (Site2 6) (Site2 6) ℂ))) * S2z 6 =
            S2z 6 * (a • (casimir2 6 - c • (1 : Matrix (Site2 6) (Site2 6) ℂ))) := by
          intro a c; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one, hC]
        have hprod : ∀ (L : List (Matrix (Site2 6) (Site2 6) ℂ)),
            (∀ A ∈ L, A * S2z 6 = S2z 6 * A) → L.prod * S2z 6 = S2z 6 * L.prod := by
          intro L hL; induction L with
          | nil => simp
          | cons A rest ih =>
            rw [List.prod_cons, Matrix.mul_assoc, ih (fun X hX => hL X (List.mem_cons_of_mem A hX)),
                ← Matrix.mul_assoc, hL A List.mem_cons_self, Matrix.mul_assoc]
        apply sub_eq_zero.mpr; unfold pairProj; apply hprod; intro X hX; rw [List.mem_map] at hX
        rcases hX with ⟨k, _, rfl⟩; exact hlin _ _
    have hsum_comm_S3m : ∀ f : Fin 7 → ℝ,
        embed12 6 (∑ j : Fin 7, (f j : ℂ) • pairProj 6 j) * S3m 6 =
          S3m 6 * embed12 6 (∑ j : Fin 7, (f j : ℂ) • pairProj 6 j) ∧
        embed23 6 (∑ j : Fin 7, (f j : ℂ) • pairProj 6 j) * S3m 6 =
          S3m 6 * embed23 6 (∑ j : Fin 7, (f j : ℂ) • pairProj 6 j) := by
      intro f
      set H := ∑ j : Fin 7, (f j : ℂ) • pairProj 6 j
      have hH_S2m : H * S2m 6 = S2m 6 * H := by
        apply sub_eq_zero.mp; dsimp only [H]
        simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib]
        apply Finset.sum_eq_zero; intro j _
        rw [← smul_sub]; exact smul_eq_zero_of_right _ (comm_pairProj_S2m 6 j)
      have h12 : embed12 6 H * S3m 6 = S3m 6 * embed12 6 H := by
        rw [S3m, Matrix.mul_add, Matrix.add_mul, ← embed12_mul, ← embed12_mul, hH_S2m, embed12_comm_op3]
      have hH_swap : comm (swapOp 6) H = 0 := by
        apply sub_eq_zero.mpr; dsimp only [H]; rw [Matrix.mul_sum, Matrix.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        rw [Matrix.mul_smul, Matrix.smul_mul, sub_eq_zero.mp (comm_swapOp_pairProj 6 j)]
      have hS3m_rev : reverse3 6 * S3m 6 = S3m 6 * reverse3 6 := by
        have h := congrArg Matrix.conjTranspose (reverse3_mul_S3p 6)
        have hrev_herm : (reverse3 6)ᴴ = reverse3 6 := by
          ext ⟨a, b, c⟩ ⟨a', b', c'⟩
          simp only [conjTranspose_apply, reverse3, Matrix.of_apply]
          by_cases h1 : a = c' <;> by_cases h2 : b = b' <;> by_cases h3 : c = a' <;> simp [h1, h2, h3, Ne.symm]
        rw [conjTranspose_mul, conjTranspose_mul, S3p_conjTranspose, hrev_herm] at h; exact h.symm
      have h23 : embed23 6 H * S3m 6 = S3m 6 * embed23 6 H := by
        rw [← reverse3_mul_embed12_mul_reverse3 6 H hH_swap]
        calc reverse3 6 * embed12 6 H * reverse3 6 * S3m 6
            = reverse3 6 * embed12 6 H * (S3m 6 * reverse3 6) := by rw [Matrix.mul_assoc, hS3m_rev]
          _ = reverse3 6 * (embed12 6 H * S3m 6) * reverse3 6 := by simp only [Matrix.mul_assoc]
          _ = reverse3 6 * (S3m 6 * embed12 6 H) * reverse3 6 := by rw [h12]
          _ = S3m 6 * (reverse3 6 * embed12 6 H * reverse3 6) := by
                simp only [← Matrix.mul_assoc, hS3m_rev]
      exact ⟨h12, h23⟩
    have hMm : M * S3m 6 = S3m 6 * M := by
      rcases hsum_comm_S3m aV with ⟨hA1, hA2⟩
      rcases hsum_comm_S3m eV with ⟨hE1, hE2⟩
      have hsub_c : ∀ X Y, X * S3m 6 = S3m 6 * X → Y * S3m 6 = S3m 6 * Y → (X - Y) * S3m 6 = S3m 6 * (X - Y) := by
        intro X Y hX hY; rw [Matrix.sub_mul, Matrix.mul_sub, hX, hY]
      have hadd_c : ∀ X Y, X * S3m 6 = S3m 6 * X → Y * S3m 6 = S3m 6 * Y → (X + Y) * S3m 6 = S3m 6 * (X + Y) := by
        intro X Y hX hY; rw [Matrix.add_mul, Matrix.mul_add, hX, hY]
      have hmul_c : ∀ X Y, X * S3m 6 = S3m 6 * X → Y * S3m 6 = S3m 6 * Y → (X * Y) * S3m 6 = S3m 6 * (X * Y) := by
        intro X Y hX hY; rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, hX, Matrix.mul_assoc]
      dsimp only [M, reshetikhinD, comm]
      exact hsub_c _ _ (hsub_c _ _ (hmul_c _ _ (hsub_c _ _ (hmul_c _ _ hA1 hA2) (hmul_c _ _ hA2 hA1)) (hadd_c _ _ hA1 hA2))
        (hmul_c _ _ (hadd_c _ _ hA1 hA2) (hsub_c _ _ (hmul_c _ _ hA1 hA2) (hmul_c _ _ hA2 hA1)))) (hsub_c _ _ hE2 hE1)
    -- Step 2: Apply `su2_invariant3_eq_zero_of_hw 6`!
    apply su2_invariant3_eq_zero_of_hw 6 M hMm
    intro d v hd hSp hSz
    -- `2 * d ≤ 18` ⇒ `d ≤ 9`, so `J := ⟨9 - d, _⟩ : Fin 10`!
    let J : Fin 10 := ⟨9 - d, by omega⟩
    have hSz_J : S3z 6 *ᵥ v = ((J.val : ℝ) : ℂ) • v := by
      have : (3 * ((6 : ℕ) : ℝ) / 2 - (d : ℝ)) = (J.val : ℝ) := by
        dsimp [J]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      rwa [this] at hSz
    -- Expand `v` in `{b6 J r}` and show `M *ᵥ b6 J r = 0` from `F_n6_phys_blockRC J`!
    rw [b6_expansion J v hSp hSz_J, mulVec_sum]
    apply Finset.sum_eq_zero; intro r _; rw [mulVec_smul]
    suffices hMr : M *ᵥ b6 J r = 0 by rw [hMr, smul_zero]
    -- Matrix actions of `embed12 h`, `embed23 h` on `b6 J r`:
    have h12_f : ∀ (f : Fin 7 → ℝ) (s : Fin (n6_dim J)),
        embed12 6 (∑ j : Fin 7, (f j : ℂ) • pairProj 6 j) *ᵥ b6 J s =
        ∑ k : Fin (n6_dim J), ((diagonal (fun i => f ⟨n6_js J i, by have := (n6_js_bounds J i).1; omega⟩) k s : ℝ) : ℂ) • b6 J k := by
      intro f s
      have hsum : embed12 6 (∑ j : Fin 7, (f j : ℂ) • pairProj 6 j) =
          ∑ j : Fin 7, (f j : ℂ) • embed12 6 (pairProj 6 j) := by
        ext ⟨a, b, c⟩ ⟨a', b', c'⟩
        simp only [embed12, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases hc : c = c' <;> simp [hc]
      rw [hsum, Matrix.sum_mulVec, Finset.sum_eq_single ⟨n6_js J s, by have := (n6_js_bounds J s).1; omega⟩]
      · rw [Matrix.smul_mulVec, embed12_pairProj_b6, if_pos rfl, one_smul, Finset.sum_eq_single s]
        · simp [diagonal_apply_eq]
        · intro k _ hk; simp [diagonal_apply, hk]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro j _ hj; rw [Matrix.smul_mulVec, embed12_pairProj_b6]
        have hne : j.val ≠ n6_js J s := fun h => hj (Fin.ext h)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h23_f : ∀ (f : Fin 7 → ℝ) (s : Fin (n6_dim J)),
        embed23 6 (∑ j : Fin 7, (f j : ℂ) • pairProj 6 j) *ᵥ b6 J s =
        ∑ k : Fin (n6_dim J), ((((F_n6_phys J).mat * diagonal (fun i => f ⟨n6_js J i, by have := (n6_js_bounds J i).1; omega⟩) * (F_n6_phys J).mat) k s : ℝ) : ℂ) • b6 J k := by
      intro f s
      set H := ∑ j : Fin 7, (f j : ℂ) • pairProj 6 j
      have hH_swap : comm (swapOp 6) H = 0 := by
        apply sub_eq_zero.mpr; dsimp only [H]; rw [Matrix.mul_sum, Matrix.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        rw [Matrix.mul_smul, Matrix.smul_mul, sub_eq_zero.mp (comm_swapOp_pairProj 6 j)]
      rw [← reverse3_mul_embed12_mul_reverse3 6 H hH_swap, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      change reverse3 6 *ᵥ (embed12 6 H *ᵥ b6R J s) = _
      have hexp := b6_expansion J (b6R J s) (S3p_mulVec_b6R J s) (S3z_mulVec_b6R J s)
      have hstep1 : embed12 6 H *ᵥ b6R J s =
          ∑ m : Fin (n6_dim J), ((star (b6 J m) ⬝ᵥ b6R J s) * (f ⟨n6_js J m, by have := (n6_js_bounds J m).1; omega⟩ : ℂ)) • b6 J m := by
        conv_lhs => rw [hexp]
        rw [mulVec_sum]; apply Finset.sum_congr rfl; intro m _
        rw [mulVec_smul, h12_f f m, Finset.sum_eq_single m]
        · simp only [diagonal_apply_eq]; rw [smul_smul, mul_comm]
        · intro k _ hk; simp [diagonal_apply, hk]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hstep1, mulVec_sum]
      have hstep2 : ∀ m : Fin (n6_dim J),
          reverse3 6 *ᵥ (((star (b6 J m) ⬝ᵥ b6R J s) * (f ⟨n6_js J m, by have := (n6_js_bounds J m).1; omega⟩ : ℂ)) • b6 J m) =
          ∑ k : Fin (n6_dim J), ((star (b6 J k) ⬝ᵥ b6R J m) * (f ⟨n6_js J m, by have := (n6_js_bounds J m).1; omega⟩ : ℂ) *
            (star (b6 J m) ⬝ᵥ b6R J s)) • b6 J k := by
        intro m; rw [mulVec_smul]; change _ • b6R J m = _
        conv_lhs => rw [b6_expansion J (b6R J m) (S3p_mulVec_b6R J m) (S3z_mulVec_b6R J m)]
        rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro k _; rw [smul_smul]; congr 1; ring
      simp_rw [hstep2]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [← Finset.sum_smul]; congr 1
      dsimp only [F_n6_phys]
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Complex.ofReal_sum, Complex.ofReal_mul, F_n6_phys_cast]
    have hmul : ∀ {A B : Matrix (Site3 6) (Site3 6) ℂ} {X Y : Matrix (Fin (n6_dim J)) (Fin (n6_dim J)) ℝ},
        (∀ s, A *ᵥ b6 J s = ∑ k, (X k s : ℂ) • b6 J k) →
        (∀ s, B *ᵥ b6 J s = ∑ k, (Y k s : ℂ) • b6 J k) →
        ∀ s, (A * B) *ᵥ b6 J s = ∑ k, (((X * Y) k s : ℝ) : ℂ) • b6 J k := by
      intro A B X Y hA hB s
      rw [← mulVec_mulVec, hB s, mulVec_sum]
      have h1 : ∀ m, A *ᵥ ((Y m s : ℂ) • b6 J m) = ∑ k, ((X k m : ℂ) * (Y m s : ℂ)) • b6 J k := by
        intro m; rw [mulVec_smul, hA m, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro k _; rw [smul_smul, mul_comm]
      simp_rw [h1]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [← Finset.sum_smul]; congr 1; simp [Matrix.mul_apply]
    have hadd : ∀ {A B : Matrix (Site3 6) (Site3 6) ℂ} {X Y : Matrix (Fin (n6_dim J)) (Fin (n6_dim J)) ℝ},
        (∀ s, A *ᵥ b6 J s = ∑ k, (X k s : ℂ) • b6 J k) →
        (∀ s, B *ᵥ b6 J s = ∑ k, (Y k s : ℂ) • b6 J k) →
        ∀ s, (A + B) *ᵥ b6 J s = ∑ k, (((X + Y) k s : ℝ) : ℂ) • b6 J k := by
      intro A B X Y hA hB s; rw [add_mulVec, hA s, hB s, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; rw [← add_smul]; simp
    have hsub : ∀ {A B : Matrix (Site3 6) (Site3 6) ℂ} {X Y : Matrix (Fin (n6_dim J)) (Fin (n6_dim J)) ℝ},
        (∀ s, A *ᵥ b6 J s = ∑ k, (X k s : ℂ) • b6 J k) →
        (∀ s, B *ᵥ b6 J s = ∑ k, (Y k s : ℂ) • b6 J k) →
        ∀ s, (A - B) *ᵥ b6 J s = ∑ k, (((X - Y) k s : ℝ) : ℂ) • b6 J k := by
      intro A B X Y hA hB s; rw [sub_mulVec, hA s, hB s, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; rw [← sub_smul]; simp
    have hcomm_mat := hsub (hmul (h12_f aV) (h23_f aV)) (hmul (h23_f aV) (h12_f aV))
    have hD_mat := hsub (hmul hcomm_mat (hadd (h12_f aV) (h23_f aV))) (hmul (hadd (h12_f aV) (h23_f aV)) hcomm_mat)
    have hR_mat := hsub (h23_f eV) (h12_f eV)
    have hM_mat := hsub hD_mat hR_mat
    dsimp only [M, reshetikhinD, comm]; rw [hM_mat r]
    have hblk := F_n6_phys_blockRC J
    unfold BlockRC reshetikhinD comm at hblk; dsimp only at hblk
    have hzero_mat :
        ((diagonal (fun i => aV ⟨n6_js J i, by have := (n6_js_bounds J i).1; omega⟩) *
            ((F_n6_phys J).mat * diagonal (fun i => aV ⟨n6_js J i, by have := (n6_js_bounds J i).1; omega⟩) * (F_n6_phys J).mat) -
          (F_n6_phys J).mat * diagonal (fun i => aV ⟨n6_js J i, by have := (n6_js_bounds J i).1; omega⟩) * (F_n6_phys J).mat *
            diagonal (fun i => aV ⟨n6_js J i, by have := (n6_js_bounds J i).1; omega⟩)) *
         (diagonal (fun i => aV ⟨n6_js J i, by have := (n6_js_bounds J i).1; omega⟩) +
          (F_n6_phys J).mat * diagonal (fun i => aV ⟨n6_js J i, by have := (n6_js_bounds J i).1; omega⟩) * (F_n6_phys J).mat) -
         (diagonal (fun i => aV ⟨n6_js J i, by have := (n6_js_bounds J i).1; omega⟩) +
          (F_n6_phys J).mat * diagonal (fun i => aV ⟨n6_js J i, by have := (n6_js_bounds J i).1; omega⟩) * (F_n6_phys J).mat) *
         (diagonal (fun i => aV ⟨n6_js J i, by have := (n6_js_bounds J i).1; omega⟩) *
            ((F_n6_phys J).mat * diagonal (fun i => aV ⟨n6_js J i, by have := (n6_js_bounds J i).1; omega⟩) * (F_n6_phys J).mat) -
          (F_n6_phys J).mat * diagonal (fun i => aV ⟨n6_js J i, by have := (n6_js_bounds J i).1; omega⟩) * (F_n6_phys J).mat *
            diagonal (fun i => aV ⟨n6_js J i, by have := (n6_js_bounds J i).1; omega⟩))) -
        ((F_n6_phys J).mat * diagonal (fun i => eV ⟨n6_js J i, by have := (n6_js_bounds J i).1; omega⟩) * (F_n6_phys J).mat -
          diagonal (fun i => eV ⟨n6_js J i, by have := (n6_js_bounds J i).1; omega⟩)) = 0 :=
      sub_eq_zero.mpr hblk
    rw [hzero_mat]; simp
  -- Affine rescaling `familyV j = 24 * aV j - 17`:
  have haff := PhysicalRC.affine hrc_sc (24 : ℂ) (-17 : ℂ)
  convert haff using 1
  have hsum1 : (1 : Matrix (Site2 6) (Site2 6) ℂ) = ∑ j : Fin 7, pairProj 6 j := (pairProj_sum 6).symm
  conv_rhs => rw [hsum1, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [smul_smul, ← add_smul]; congr 1
  fin_cases j <;> simp [familyV, aV, familyV_aZ_j, familyV_Da] <;> norm_num

/-- **COMPLETE UNCONDITIONAL PHYSICAL THEOREM 1 (`AllSpin_Classification_Final.tex`, Theorem 1)**:
For EVERY positive spin `S = n/2` (`n ≥ 1`), a nonconstant real `SU(2)`-invariant nearest-neighbour
two-site Hamiltonian `h = ∑_{j=0}^n λ_j P_j` satisfies the full three-site physical Reshetikhin
condition `PhysicalRC n h` on `V_S^{\otimes 3}` **if and only if** `λ` is affine-equivalent to one
of the five integrable families I–V (`InFiveFamilies n lam`)! -/
theorem theorem1_physical (n : ℕ) (hn : 1 ≤ n) (lam : Fin (n + 1) → ℝ)
    (hnc : NonconstantSpec lam) :
    PhysicalRC n (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j) ↔ InFiveFamilies n lam := by
  constructor
  · exact theorem1_physical_necessity n hn lam hnc
  · rintro (⟨α, β, hα, h⟩ | ⟨α, β, hα, h⟩ | ⟨α, β, hα, h⟩ | ⟨α, β, hα, h⟩ | ⟨hn6, h⟩)
    · have hrc := (theorem1_physical_sufficiency_I_to_IV n hn).1
      have haff := PhysicalRC.affine hrc (α : ℂ) (β : ℂ)
      convert haff using 1
      have hsum1 : (1 : Matrix (Site2 n) (Site2 n) ℂ) = ∑ j : Fin (n + 1), pairProj n j := (pairProj_sum n).symm
      conv_rhs => rw [hsum1, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [smul_smul, ← add_smul, h j]; push_cast; rfl
    · have hrc := (theorem1_physical_sufficiency_I_to_IV n hn).2.1
      have haff := PhysicalRC.affine hrc (α : ℂ) (β : ℂ)
      convert haff using 1
      have hsum1 : (1 : Matrix (Site2 n) (Site2 n) ℂ) = ∑ j : Fin (n + 1), pairProj n j := (pairProj_sum n).symm
      conv_rhs => rw [hsum1, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [smul_smul, ← add_smul, h j]; push_cast; rfl
    · have hrc := (theorem1_physical_sufficiency_I_to_IV n hn).2.2.1
      have haff := PhysicalRC.affine hrc (α : ℂ) (β : ℂ)
      convert haff using 1
      have hsum1 : (1 : Matrix (Site2 n) (Site2 n) ℂ) = ∑ j : Fin (n + 1), pairProj n j := (pairProj_sum n).symm
      conv_rhs => rw [hsum1, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [smul_smul, ← add_smul, h j]; push_cast; rfl
    · have hrc := (theorem1_physical_sufficiency_I_to_IV n hn).2.2.2
      have haff := PhysicalRC.affine hrc (α : ℂ) (β : ℂ)
      convert haff using 1
      have hsum1 : (1 : Matrix (Site2 n) (Site2 n) ℂ) = ∑ j : Fin (n + 1), pairProj n j := (pairProj_sum n).symm
      conv_rhs => rw [hsum1, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [smul_smul, ← add_smul, h j]; push_cast; rfl
    · subst hn6
      rcases h with ⟨α, β, _, h⟩
      have haff := PhysicalRC.affine physicalRC_familyV (α : ℂ) (β : ℂ)
      convert haff using 1
      have hsum1 : (1 : Matrix (Site2 6) (Site2 6) ℂ) = ∑ j : Fin 7, pairProj 6 j := (pairProj_sum 6).symm
      conv_rhs => rw [hsum1, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [smul_smul, ← add_smul, h j]; push_cast; rfl

end AllSpin
