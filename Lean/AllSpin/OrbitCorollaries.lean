import AllSpin.OrbitBridge
import AllSpin.Sufficiency

/-!
# AllSpin.OrbitCorollaries

Derives all five Section 5 permutation-branch embedding theorems (`hPerm_block_k`,
`hPerm_next_ge4`, `hPerm_k3_block4`, `hPerm_block5_sign`, `hPerm_n6_block6`)
purely algebraically from:
1. `F : SymmInvolution (d + 1)` with `F.mat = Matrix.of (recouplingF n d)`, and
2. the physical `S₃` cycle-phase relation
   `parityDiag d * (F.mat * parityDiag d * F.mat) * parityDiag d = ((-1 : ℝ) ^ d) • F.mat`.

This eliminates all five `hPerm_*` assumptions from `SpinRecouplingData`!
-/

noncomputable section

open Matrix BigOperators Finset

namespace AllSpin

/-! ## 1. Helper: Generalized `buildOrbitConfig` for Any Sign `σ = ±(-1)^d` and Affine `reshetikhinD` -/

/-- Negating a `SymmInvolution` preserves symmetry and involutivity, leaves `Q = F P F` unchanged,
and flips the cycle sign `P Q P = τ • F` to `P Q P = (-τ) • (-F)`. -/
def SymmInvolution.neg {m : ℕ} (F : SymmInvolution m) : SymmInvolution m where
  mat := -F.mat
  symm := by simp [F.symm]
  sq := by simp [F.sq]

def buildOrbitConfig_neg (d : ℕ) (F : SymmInvolution (d + 1))
    (hcycle : parityDiag d * (F.mat * parityDiag d * F.mat) * parityDiag d =
      ((-1 : ℝ) ^ d) • F.mat)
    (u₀ w₀ : Fin (d + 1) → ℝ)
    (hu0_norm : u₀ ⬝ᵥ u₀ = 1) (hw0_norm : w₀ ⬝ᵥ w₀ = 1) (huw : u₀ ⬝ᵥ w₀ = 0)
    (hPu0 : parityDiag d *ᵥ u₀ = (-((-1 : ℝ) ^ d)) • u₀)
    (hPw0 : parityDiag d *ᵥ w₀ = ((-1 : ℝ) ^ d) • w₀) :
    OrbitConfig (d + 1) (-((-1 : ℝ) ^ d))
      (-(u₀ ⬝ᵥ (F.mat *ᵥ u₀))) (w₀ ⬝ᵥ (F.mat *ᵥ w₀)) (u₀ ⬝ᵥ (F.mat *ᵥ w₀)) := by
  -- Use buildOrbitConfig with σ = -(-1)^d by noting (-F) satisfies P Q P = (-(-1)^d) • (-F)!
  -- We construct the OrbitConfig directly from F.neg with σ = -(-1)^d.
  set σ : ℝ := -((-1 : ℝ) ^ d)
  set P := parityDiag d
  set Q := F.mat * P * F.mat
  have hσ2 : σ * σ = 1 := by dsimp [σ]; rw [neg_mul_neg, ← mul_pow]; norm_num
  have hP_symm : Pᵀ = P := parityDiag_symm d
  have hP_sq : P * P = 1 := parityDiag_sq d
  have hQ_symm : Qᵀ = Q := by simp only [Q, transpose_mul, F.symm, hP_symm, Matrix.mul_assoc]
  have hQ_sq : Q * Q = 1 := by
    calc Q * Q = F.mat * P * (F.mat * F.mat) * P * F.mat := by simp only [Q, Matrix.mul_assoc]
      _ = F.mat * (P * P) * F.mat := by rw [F.sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP_sq, Matrix.mul_one, F.sq]
  -- Let F' = -F.mat: then F'ᵀ = F', F'*F' = 1, F'*P*F' = Q, and P*Q*P = σ • F'!
  set F' := -F.mat
  have hF'_symm : F'ᵀ = F' := by simp [F', F.symm]
  have hF'_sq : F' * F' = 1 := by simp [F', F.sq]
  have hQ_eq : Q = F' * P * F' := by simp [Q, F']
  have hcycle' : P * Q * P = σ • F' := by
    simp only [F', σ, smul_neg, neg_smul, neg_neg]; exact hcycle
  have hPF : P * F' = σ • (Q * P) := by
    have h1 := congrArg (fun M => P * M) hcycle'
    simp only [← Matrix.mul_assoc, hP_sq, Matrix.one_mul, Matrix.mul_smul] at h1
    have h2 := congrArg (fun M => σ • M) h1
    simp only [smul_smul, hσ2, one_smul] at h2
    exact h2.symm
  have hFP : F' * P = σ • (P * Q) := by
    have h := congrArg Matrix.transpose hPF
    simp only [transpose_mul, transpose_smul, hF'_symm, hP_symm, hQ_symm] at h
    exact h
  have hQF : Q * F' = F' * P := by simp only [hQ_eq, Matrix.mul_assoc, hF'_sq, Matrix.mul_one]
  have hFQ : F' * Q = P * F' := by simp only [hQ_eq, ← Matrix.mul_assoc, hF'_sq, Matrix.one_mul]
  let u₁ : Fin (d + 1) → ℝ := F' *ᵥ u₀
  let u₂ : Fin (d + 1) → ℝ := σ • (Q *ᵥ u₀)
  let w₁ : Fin (d + 1) → ℝ := -(F' *ᵥ w₀)
  let w₂ : Fin (d + 1) → ℝ := (-σ) • (Q *ᵥ w₀)
  let Φ : Matrix (Fin (d + 1)) (Fin 6) ℝ :=
    Matrix.of fun r j => ![u₀, u₁, u₂, w₀, w₁, w₂] j r
  have hPu₁ : P *ᵥ u₁ = σ • u₂ := by
    dsimp [u₁, u₂]; rw [mulVec_mulVec, hPF, Matrix.smul_mulVec, ← mulVec_mulVec, hPu0, mulVec_smul, smul_smul]
  have hPu₂ : P *ᵥ u₂ = σ • u₁ := by
    have h := congrArg (fun v => P *ᵥ v) hPu₁
    rw [mulVec_mulVec, hP_sq, one_mulVec, mulVec_smul] at h
    have h2 := congrArg (fun v => σ • v) h
    simp only [smul_smul, hσ2, one_smul] at h2; exact h2.symm
  have hQu₀ : Q *ᵥ u₀ = σ • u₂ := by dsimp [u₂]; rw [smul_smul, hσ2, one_smul]
  have hQu₁ : Q *ᵥ u₁ = σ • u₁ := by
    dsimp [u₁]; rw [mulVec_mulVec, hQF, ← mulVec_mulVec, hPu0, mulVec_smul]
  have hQu₂ : Q *ᵥ u₂ = σ • u₀ := by dsimp [u₂]; rw [mulVec_smul, mulVec_mulVec, hQ_sq, one_mulVec]
  have hPw0' : P *ᵥ w₀ = (-σ) • w₀ := by dsimp [σ]; rw [neg_neg]; exact hPw0
  have hPw₁ : P *ᵥ w₁ = (-σ) • w₂ := by
    dsimp [w₁, w₂]
    rw [mulVec_neg, mulVec_mulVec, hPF, Matrix.smul_mulVec, ← mulVec_mulVec, hPw0', mulVec_smul,
      smul_smul, smul_smul, ← neg_smul]; congr 1; ring
  have hPw₂ : P *ᵥ w₂ = (-σ) • w₁ := by
    have h := congrArg (fun v => P *ᵥ v) hPw₁
    rw [mulVec_mulVec, hP_sq, one_mulVec, mulVec_smul] at h
    have h2 := congrArg (fun v => (-σ) • v) h
    simp only [smul_smul, neg_mul_neg, hσ2, one_smul] at h2; exact h2.symm
  have hQw₀ : Q *ᵥ w₀ = (-σ) • w₂ := by dsimp [w₂]; rw [smul_smul, neg_mul_neg, hσ2, one_smul]
  have hQw₁ : Q *ᵥ w₁ = (-σ) • w₁ := by
    dsimp [w₁]; rw [mulVec_neg, mulVec_mulVec, hQF, ← mulVec_mulVec, hPw0', mulVec_smul, smul_neg]
  have hQw₂ : Q *ᵥ w₂ = (-σ) • w₀ := by dsimp [w₂]; rw [mulVec_smul, mulVec_mulVec, hQ_sq, one_mulVec]
  have dot_symm : ∀ (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (_hM : Mᵀ = M)
      (x y : Fin (d + 1) → ℝ), x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
    intro M hM x y
    rw [dotProduct_mulVec, ← hM, vecMul_transpose, hM]
  have dot_orth : ∀ (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (_hMs : Mᵀ = M) (_hM2 : M * M = 1)
      (x y : Fin (d + 1) → ℝ), (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ y := by
    intro M hMs hM2 x y
    rw [← dot_symm M hMs, mulVec_mulVec, hM2, one_mulVec]
  -- All pairwise dot products
  have hu1_norm : u₁ ⬝ᵥ u₁ = 1 := by dsimp [u₁]; rw [dot_orth F' hF'_symm hF'_sq, hu0_norm]
  have hu2_norm : u₂ ⬝ᵥ u₂ = 1 := by
    dsimp [u₂]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dot_orth Q hQ_symm hQ_sq, hu0_norm]; linarith [hσ2]
  have hw1_norm : w₁ ⬝ᵥ w₁ = 1 := by
    dsimp [w₁]; rw [neg_dotProduct, dotProduct_neg, neg_neg, dot_orth F' hF'_symm hF'_sq, hw0_norm]
  have hw2_norm : w₂ ⬝ᵥ w₂ = 1 := by
    dsimp [w₂]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dot_orth Q hQ_symm hQ_sq, hw0_norm]; linarith [hσ2]
  have hu0u2 : u₀ ⬝ᵥ u₂ = u₀ ⬝ᵥ (F' *ᵥ u₀) := by
    have h1 : u₀ ⬝ᵥ (σ • u₂) = (P *ᵥ u₀) ⬝ᵥ u₁ := by
      rw [← hPu₁, dot_symm P hP_symm]
    rw [dotProduct_smul, hPu0, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
    have h2 := congrArg (σ * ·) h1
    simp only [← mul_assoc, hσ2, one_mul] at h2
    exact h2
  have hu1u2 : u₁ ⬝ᵥ u₂ = u₀ ⬝ᵥ (F' *ᵥ u₀) := by
    have h1 : u₁ ⬝ᵥ (σ • u₂) = (Q *ᵥ u₁) ⬝ᵥ u₀ := by
      rw [← hQu₀, dot_symm Q hQ_symm]
    rw [dotProduct_smul, hQu₁, smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_comm u₁ u₀] at h1
    have h2 := congrArg (σ * ·) h1
    simp only [← mul_assoc, hσ2, one_mul] at h2
    exact h2
  have hw0w2 : w₀ ⬝ᵥ w₂ = w₀ ⬝ᵥ w₁ := by
    have h1 : w₀ ⬝ᵥ ((-σ) • w₂) = (P *ᵥ w₀) ⬝ᵥ w₁ := by
      rw [← hPw₁, dot_symm P hP_symm]
    rw [dotProduct_smul, hPw0', smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
    have h2 := congrArg ((-σ) * ·) h1
    simp only [← mul_assoc, show (-σ) * (-σ) = 1 by linarith [hσ2], one_mul] at h2
    exact h2
  have hw1w2 : w₁ ⬝ᵥ w₂ = w₀ ⬝ᵥ w₁ := by
    have h1 : w₁ ⬝ᵥ ((-σ) • w₂) = (Q *ᵥ w₁) ⬝ᵥ w₀ := by
      rw [← hQw₀, dot_symm Q hQ_symm]
    rw [dotProduct_smul, hQw₁, smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_comm w₁ w₀] at h1
    have h2 := congrArg ((-σ) * ·) h1
    simp only [← mul_assoc, show (-σ) * (-σ) = 1 by linarith [hσ2], one_mul] at h2
    exact h2
  have hu0w1 : u₀ ⬝ᵥ w₁ = -(u₀ ⬝ᵥ (F' *ᵥ w₀)) := by dsimp [w₁]; rw [dotProduct_neg]
  have hu0w2 : u₀ ⬝ᵥ w₂ = u₀ ⬝ᵥ (F' *ᵥ w₀) := by
    have h1 : u₀ ⬝ᵥ ((-σ) • w₂) = (P *ᵥ u₀) ⬝ᵥ w₁ := by
      rw [← hPw₁, dot_symm P hP_symm]
    rw [dotProduct_smul, hPu0, smul_dotProduct, smul_eq_mul, smul_eq_mul, hu0w1] at h1
    have h2 := congrArg ((-σ) * ·) h1
    simp only [← mul_assoc, show (-σ) * (-σ) = 1 by linarith [hσ2],
      show (-σ) * σ = -1 by linarith [hσ2], one_mul, neg_one_mul, neg_neg] at h2
    exact h2
  have hu1w0 : u₁ ⬝ᵥ w₀ = u₀ ⬝ᵥ (F' *ᵥ w₀) := by
    dsimp [u₁]; rw [← dot_symm F' hF'_symm]
  have hu1w1 : u₁ ⬝ᵥ w₁ = 0 := by
    dsimp [u₁, w₁]; rw [dotProduct_neg, dot_orth F' hF'_symm hF'_sq, huw, neg_zero]
  have hu1w2 : u₁ ⬝ᵥ w₂ = -(u₀ ⬝ᵥ (F' *ᵥ w₀)) := by
    have h1 : u₁ ⬝ᵥ ((-σ) • w₂) = (Q *ᵥ u₁) ⬝ᵥ w₀ := by
      rw [← hQw₀, dot_symm Q hQ_symm]
    rw [dotProduct_smul, hQu₁, smul_dotProduct, smul_eq_mul, smul_eq_mul, hu1w0] at h1
    have h2 := congrArg ((-σ) * ·) h1
    simp only [← mul_assoc, show (-σ) * (-σ) = 1 by linarith [hσ2],
      show (-σ) * σ = -1 by linarith [hσ2], one_mul, neg_one_mul] at h2
    exact h2
  have hu2w0 : u₂ ⬝ᵥ w₀ = -(u₀ ⬝ᵥ (F' *ᵥ w₀)) := by
    have h1 : (σ • u₂) ⬝ᵥ w₀ = u₁ ⬝ᵥ (P *ᵥ w₀) := by
      rw [← hPu₁, ← dot_symm P hP_symm]
    rw [smul_dotProduct, hPw0', dotProduct_smul, smul_eq_mul, smul_eq_mul, hu1w0] at h1
    have h2 := congrArg (σ * ·) h1
    simp only [← mul_assoc, hσ2, show σ * (-σ) = -1 by linarith [hσ2], one_mul, neg_one_mul] at h2
    exact h2
  have hu2w1 : u₂ ⬝ᵥ w₁ = u₀ ⬝ᵥ (F' *ᵥ w₀) := by
    have h1 : (σ • u₂) ⬝ᵥ w₁ = u₀ ⬝ᵥ (Q *ᵥ w₁) := by
      rw [← hQu₀, ← dot_symm Q hQ_symm]
    rw [smul_dotProduct, hQw₁, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu0w1] at h1
    have h2 := congrArg (σ * ·) h1
    simp only [← mul_assoc, hσ2, show σ * (-σ) = -1 by linarith [hσ2], one_mul, neg_one_mul,
      neg_neg] at h2
    exact h2
  have hu2w2 : u₂ ⬝ᵥ w₂ = 0 := by
    dsimp [u₂, w₂]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dot_orth Q hQ_symm hQ_sq, huw, mul_zero, mul_zero]
  -- Simplify α, β, c using F' = -F.mat!
  have hα_eq : u₀ ⬝ᵥ (F' *ᵥ u₀) = -(u₀ ⬝ᵥ (F.mat *ᵥ u₀)) := by dsimp [F']; rw [neg_mulVec, dotProduct_neg]
  have hβ_eq : -(w₀ ⬝ᵥ (F' *ᵥ w₀)) = w₀ ⬝ᵥ (F.mat *ᵥ w₀) := by dsimp [F']; rw [neg_mulVec, dotProduct_neg, neg_neg]
  have hc_eq : -(u₀ ⬝ᵥ (F' *ᵥ w₀)) = u₀ ⬝ᵥ (F.mat *ᵥ w₀) := by dsimp [F']; rw [neg_mulVec, dotProduct_neg, neg_neg]
  refine
    { P := P
      Q := Q
      Φ := Φ
      hP_symm := hP_symm
      hQ_symm := hQ_symm
      hP_sq := hP_sq
      hQ_sq := hQ_sq
      hσ := by rw [sq]; exact hσ2
      hgram := ?_
      hPΦ := ?_
      hQΦ := ?_ }
  · ext i j
    have hij : (Φᵀ * Φ) i j = (![u₀, u₁, u₂, w₀, w₁, w₂] i) ⬝ᵥ (![u₀, u₁, u₂, w₀, w₁, w₂] j) := by
      simp [Φ, mul_apply, dotProduct]
    rw [hij]
    have h01 : u₀ ⬝ᵥ u₁ = -(u₀ ⬝ᵥ (F.mat *ᵥ u₀)) := hα_eq
    have h02 : u₀ ⬝ᵥ u₂ = -(u₀ ⬝ᵥ (F.mat *ᵥ u₀)) := hu0u2.trans hα_eq
    have h12 : u₁ ⬝ᵥ u₂ = -(u₀ ⬝ᵥ (F.mat *ᵥ u₀)) := hu1u2.trans hα_eq
    have h34 : w₀ ⬝ᵥ w₁ = w₀ ⬝ᵥ (F.mat *ᵥ w₀) := by dsimp [w₁]; rw [dotProduct_neg, hβ_eq]
    have h35 : w₀ ⬝ᵥ w₂ = w₀ ⬝ᵥ (F.mat *ᵥ w₀) := hw0w2.trans h34
    have h45 : w₁ ⬝ᵥ w₂ = w₀ ⬝ᵥ (F.mat *ᵥ w₀) := hw1w2.trans h34
    have h04 : u₀ ⬝ᵥ w₁ = u₀ ⬝ᵥ (F.mat *ᵥ w₀) := hu0w1.trans hc_eq
    have h05 : u₀ ⬝ᵥ w₂ = -(u₀ ⬝ᵥ (F.mat *ᵥ w₀)) := by rw [hu0w2, ← hc_eq, neg_neg]
    have h13 : u₁ ⬝ᵥ w₀ = -(u₀ ⬝ᵥ (F.mat *ᵥ w₀)) := by rw [hu1w0, ← hc_eq, neg_neg]
    have h15 : u₁ ⬝ᵥ w₂ = u₀ ⬝ᵥ (F.mat *ᵥ w₀) := hu1w2.trans hc_eq
    have h23 : u₂ ⬝ᵥ w₀ = u₀ ⬝ᵥ (F.mat *ᵥ w₀) := hu2w0.trans hc_eq
    have h24 : u₂ ⬝ᵥ w₁ = -(u₀ ⬝ᵥ (F.mat *ᵥ w₀)) := by rw [hu2w1, ← hc_eq, neg_neg]
    fin_cases i <;> fin_cases j <;>
      simp only [orbitGram, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ]
    · exact hu0_norm
    · exact h01
    · exact h02
    · exact huw
    · exact h04
    · exact h05
    · rw [dotProduct_comm]; exact h01
    · exact hu1_norm
    · exact h12
    · exact h13
    · exact hu1w1
    · exact h15
    · rw [dotProduct_comm]; exact h02
    · rw [dotProduct_comm]; exact h12
    · exact hu2_norm
    · exact h23
    · exact h24
    · exact hu2w2
    · rw [dotProduct_comm]; exact huw
    · rw [dotProduct_comm]; exact h13
    · rw [dotProduct_comm]; exact h23
    · exact hw0_norm
    · exact h34
    · exact h35
    · rw [dotProduct_comm]; exact h04
    · rw [dotProduct_comm]; exact hu1w1
    · rw [dotProduct_comm]; exact h24
    · rw [dotProduct_comm]; exact h34
    · exact hw1_norm
    · exact h45
    · rw [dotProduct_comm]; exact h05
    · rw [dotProduct_comm]; exact h15
    · rw [dotProduct_comm]; exact hu2w2
    · rw [dotProduct_comm]; exact h35
    · rw [dotProduct_comm]; exact h45
    · exact hw2_norm
  · ext r j
    have hlhs : (P * Φ) r j = (P *ᵥ (![u₀, u₁, u₂, w₀, w₁, w₂] j)) r := by
      simp [Φ, mul_apply, mulVec, dotProduct]
    rw [hlhs]
    fin_cases j <;>
      simp [hPu0, hPu₁, hPu₂, hPw0', hPw₁, hPw₂, Φ, orbitP, mul_apply, Fin.sum_univ_six, mul_comm]
  · ext r j
    have hlhs : (Q * Φ) r j = (Q *ᵥ (![u₀, u₁, u₂, w₀, w₁, w₂] j)) r := by
      simp [Φ, mul_apply, mulVec, dotProduct]
    rw [hlhs]
    fin_cases j <;>
      simp [hQu₀, hQu₁, hQu₂, hQw₀, hQw₁, hQw₂, Φ, orbitQ, mul_apply, Fin.sum_univ_six, mul_comm]


/-- Parameter-cast an `OrbitConfig` along equalities `(σ, α, β, c)` while keeping `P, Q, Φ` definitionally unchanged. -/
def OrbitConfig.cast {d : ℕ} {σ σ' α α' β β' c c' : ℝ}
    (hσ : σ = σ') (hα : α = α') (hβ : β = β') (hc : c = c')
    (cfg : OrbitConfig d σ α β c) : OrbitConfig d σ' α' β' c' where
  P := cfg.P
  Q := cfg.Q
  Φ := cfg.Φ
  hP_symm := cfg.hP_symm
  hQ_symm := cfg.hQ_symm
  hP_sq := cfg.hP_sq
  hQ_sq := cfg.hQ_sq
  hσ := hσ ▸ cfg.hσ
  hgram := by subst hσ; subst hα; subst hβ; subst hc; exact cfg.hgram
  hPΦ := by subst hσ; exact cfg.hPΦ
  hQΦ := by subst hσ; exact cfg.hQΦ

/-- Helper: `Φ * orbitU x y * Φᵀ = x • outer u₀ u₀ + y • outer w₀ w₀` for any `Φ` with columns `u₀, u₁, u₂, w₀, w₁, w₂`. -/
lemma phi_orbitU_phiT {m : ℕ} (Φ : Matrix (Fin m) (Fin 6) ℝ) (x y : ℝ) :
    Φ * orbitU x y * Φᵀ =
      x • outer (fun r => Φ r 0) (fun r => Φ r 0) +
      y • outer (fun r => Φ r 3) (fun r => Φ r 3) := by
  ext r s
  simp only [mul_apply, transpose_apply, orbitU, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, outer, smul_eq_mul, Fin.sum_univ_six]
  norm_num; ring

/-- Helper: `Φ * orbitV x y * Φᵀ = x • outer u₁ u₁ + y • outer w₁ w₁`. -/
lemma phi_orbitV_phiT {m : ℕ} (Φ : Matrix (Fin m) (Fin 6) ℝ) (x y : ℝ) :
    Φ * orbitV x y * Φᵀ =
      x • outer (fun r => Φ r 1) (fun r => Φ r 1) +
      y • outer (fun r => Φ r 4) (fun r => Φ r 4) := by
  ext r s
  simp only [mul_apply, transpose_apply, orbitV, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, outer, smul_eq_mul, Fin.sum_univ_six]
  norm_num; ring

/-- Helper: `F * outer u u * F = outer (F *ᵥ u) (F *ᵥ u)` for symmetric `F`. -/
lemma conj_outer_symm {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (hF : Fᵀ = F) (u : Fin m → ℝ) :
    F * outer u u * F = outer (F *ᵥ u) (F *ᵥ u) := by
  ext r s
  simp only [mul_apply, outer, mulVec, dotProduct, Matrix.of_apply]
  symm
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
  have hFs : F j s = F s j := by have := congrFun (congrFun hF s) j; simpa [transpose_apply] using this
  rw [hFs]; ring

/-- Helper: `P * Q * P = Q * P * Q` from `P * Q * P = τ • F` with `τ² = 1`, `P² = 1`, `F² = 1`. -/
lemma braid_of_cycle {m : ℕ} (P F : Matrix (Fin m) (Fin m) ℝ) (τ : ℝ)
    (hτ : τ * τ = 1) (hP2 : P * P = 1) (hF2 : F * F = 1)
    (hcycle : P * (F * P * F) * P = τ • F) :
    P * (F * P * F) * P = (F * P * F) * P * (F * P * F) := by
  set Q := F * P * F
  have h1 : Q * P * Q = F * (P * Q * P) * F := by
    calc Q * P * Q = F * P * F * P * (F * P * F) := rfl
      _ = F * (P * (F * P * F) * P) * F := by simp only [Matrix.mul_assoc]
  rw [h1, hcycle, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hF2, Matrix.mul_one]

/-- Helper: `reshetikhinD (1 - 2 A) (1 - 2 B) = (-8) • reshetikhinD A B` and `reshetikhinD P Q = (-2) • Q - (-2) • P`. -/
lemma reshetikhinD_one_sub_two {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    reshetikhinD (1 - (2 : ℝ) • A) (1 - (2 : ℝ) • B) = (-8 : ℝ) • reshetikhinD A B := by
  have h2A : (2 : ℝ) • A = 2 * A := by rw [two_smul, two_mul]
  have h2B : (2 : ℝ) • B = 2 * B := by rw [two_smul, two_mul]
  have h8 : (-8 : ℝ) • reshetikhinD A B = -(8 * reshetikhinD A B) := by
    have h8_mat : (8 : Matrix (Fin m) (Fin m) ℝ) = (8 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j; simp [one_apply, Matrix.ofNat_apply]
    rw [h8_mat, Matrix.smul_mul, Matrix.one_mul, neg_smul]
  rw [h2A, h2B, h8, reshetikhinD_expand, reshetikhinD_expand]
  noncomm_ring

/-! ## 2. Corollary 1: `perm_block_k_of_cycle` (Section 5.2) -/

theorem perm_block_k_of_cycle (n k : ℕ) (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (F : SymmInvolution (k + 1)) (hF : F.mat = Matrix.of (recouplingF n k))
    (hcycle : parityDiag k * (F.mat * parityDiag k * F.mat) * parityDiag k = ((-1 : ℝ) ^ k) • F.mat)
    (a e : Fin (n + 1) → ℝ)
    (hrc : BlockRC F.mat (fun i : Fin (k + 1) => a ⟨i.val, by omega⟩)
                         (fun i : Fin (k + 1) => e ⟨i.val, by omega⟩))
    (ha_prev : ∀ i : Fin (n + 1), i.val < k → a i = (1 - (-1 : ℝ) ^ i.val) / 2)
    (he_prev : ∀ i : Fin (n + 1), i.val < k → e i = -(1 - (-1 : ℝ) ^ i.val) / 4) :
    let x := 1 - 2 * a ⟨k, by omega⟩ - (-1 : ℝ) ^ k
    let η := -8 * e ⟨k, by omega⟩ - 2 * (1 - (-1 : ℝ) ^ k)
    ∃ (d : ℕ) (β c : ℝ) (cfg : OrbitConfig d ((-1 : ℝ) ^ k) (tVal n k) β c),
      reshetikhinD (cfg.P + cfg.Φ * orbitU x 0 * cfg.Φᵀ)
                   (cfg.Q + cfg.Φ * orbitV x 0 * cfg.Φᵀ) -
      reshetikhinD cfg.P cfg.Q =
      η • (outer (fun r => cfg.Φ r 1) (fun r => cfg.Φ r 1) -
           outer (fun r => cfg.Φ r 0) (fun r => cfg.Φ r 0)) := by
  intro x η
  let u₀ : Fin (k + 1) → ℝ := fun i => if i = ⟨k, by omega⟩ then 1 else 0
  let w₀ : Fin (k + 1) → ℝ := fun i => if i = ⟨k - 1, by omega⟩ then 1 else 0
  have hu0_norm : u₀ ⬝ᵥ u₀ = 1 := by simp [u₀, dotProduct]
  have hw0_norm : w₀ ⬝ᵥ w₀ = 1 := by simp [w₀, dotProduct]
  have huw : u₀ ⬝ᵥ w₀ = 0 := by
    simp only [u₀, w₀, dotProduct]
    apply Finset.sum_eq_zero; intro i _
    by_cases h1 : i = ⟨k, by omega⟩
    · have h2 : i ≠ ⟨k - 1, by omega⟩ := fun h => by
        have := congrArg Fin.val (h1.symm.trans h); dsimp at this; omega
      simp [h2]
    · simp [h1]
  have hPu0 : parityDiag k *ᵥ u₀ = ((-1 : ℝ) ^ k) • u₀ := parityDiag_mulVec_single k ⟨k, by omega⟩
  have hPw0 : parityDiag k *ᵥ w₀ = (-((-1 : ℝ) ^ k)) • w₀ := by
    have h := parityDiag_mulVec_single k ⟨k - 1, by omega⟩
    have hpow : (-1 : ℝ) ^ (k - 1) = -((-1 : ℝ) ^ k) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk_eq, pow_succ]
      ring
    simpa only [hpow] using h
  let cfg0 := buildOrbitConfig k F hcycle u₀ w₀ hu0_norm hw0_norm huw hPu0 hPw0
  have hα : u₀ ⬝ᵥ (F.mat *ᵥ u₀) = tVal n k := by
    simp only [u₀, dotProduct, mulVec]
    rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (k + 1))]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (k + 1))]
      · simp [hF, recouplingF_kk n k hkn]
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro i _ hi; simp [hi]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  refine ⟨k + 1, -(w₀ ⬝ᵥ (F.mat *ᵥ w₀)), -(u₀ ⬝ᵥ (F.mat *ᵥ w₀)), cfg0.cast rfl hα rfl rfl, ?_⟩
  change reshetikhinD (cfg0.P + cfg0.Φ * orbitU x 0 * cfg0.Φᵀ)
                      (cfg0.Q + cfg0.Φ * orbitV x 0 * cfg0.Φᵀ) -
         reshetikhinD cfg0.P cfg0.Q =
         η • (outer (fun r => cfg0.Φ r 1) (fun r => cfg0.Φ r 1) -
              outer (fun r => cfg0.Φ r 0) (fun r => cfg0.Φ r 0))
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := diagonal (fun i : Fin (k + 1) => a ⟨i.val, by omega⟩)
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := F.mat * A * F.mat
  let EA : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := diagonal (fun i : Fin (k + 1) => e ⟨i.val, by omega⟩)
  let EB : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := F.mat * EA * F.mat
  have hP_eq : cfg0.P = parityDiag k := rfl
  have hQ_eq : cfg0.Q = F.mat * parityDiag k * F.mat := rfl
  have hΦ0 : (fun r => cfg0.Φ r 0) = u₀ := rfl
  have hΦ1 : (fun r => cfg0.Φ r 1) = F.mat *ᵥ u₀ := rfl
  have h12A : 1 - (2 : ℝ) • A = cfg0.P + cfg0.Φ * orbitU x 0 * cfg0.Φᵀ := by
    rw [phi_orbitU_phiT, zero_smul, add_zero, hP_eq, hΦ0]
    ext i j
    simp only [A, parityDiag, outer, u₀, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      one_apply, diagonal_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = ⟨k, by omega⟩
      · subst hik; simp [x]
      · have hlt : i.val < k := by have := i.isLt; have : i.val ≠ k := fun h => hik (Fin.ext h); omega
        rw [if_pos rfl, if_neg hik, ha_prev ⟨i.val, by omega⟩ hlt]; simp; ring
    · by_cases hik : i = ⟨k, by omega⟩ <;> by_cases hjk : j = ⟨k, by omega⟩
      · exact absurd (hik.trans hjk.symm) hij
      · simp [hij, hjk]
      · simp [hij, hik]
      · simp [hij, hik]
  have h12B : 1 - (2 : ℝ) • B = cfg0.Q + cfg0.Φ * orbitV x 0 * cfg0.Φᵀ := by
    have hconj : F.mat * (1 - (2 : ℝ) • A) * F.mat = 1 - (2 : ℝ) • B := by
      simp only [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
        Matrix.smul_mul, F.sq]
    rw [← hconj, h12A, phi_orbitU_phiT, phi_orbitV_phiT, zero_smul, add_zero, zero_smul, add_zero,
      hP_eq, hQ_eq, hΦ0, hΦ1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      conj_outer_symm F.mat F.symm u₀]
  have hEA_eq : (-8 : ℝ) • EA + (2 : ℝ) • cfg0.P - (2 : ℝ) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) =
      η • outer (fun r => cfg0.Φ r 0) (fun r => cfg0.Φ r 0) := by
    rw [hP_eq, hΦ0]
    ext i j
    simp only [EA, parityDiag, outer, u₀, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      one_apply, diagonal_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = ⟨k, by omega⟩
      · subst hik; simp [η]; ring
      · have hlt : i.val < k := by have := i.isLt; have : i.val ≠ k := fun h => hik (Fin.ext h); omega
        rw [if_pos rfl, if_neg hik, he_prev ⟨i.val, by omega⟩ hlt]; simp; ring
    · by_cases hik : i = ⟨k, by omega⟩ <;> by_cases hjk : j = ⟨k, by omega⟩
      · exact absurd (hik.trans hjk.symm) hij
      · simp [hij, hjk]
      · simp [hij, hik]
      · simp [hij, hik]
  have hEB_eq : (-8 : ℝ) • EB + (2 : ℝ) • cfg0.Q - (2 : ℝ) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) =
      η • outer (fun r => cfg0.Φ r 1) (fun r => cfg0.Φ r 1) := by
    have hconj : F.mat * ((-8 : ℝ) • EA + (2 : ℝ) • cfg0.P - (2 : ℝ) • 1) * F.mat =
        (-8 : ℝ) • EB + (2 : ℝ) • cfg0.Q - (2 : ℝ) • 1 := by
      simp only [EB, hP_eq, hQ_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, F.sq]
    rw [← hconj, hEA_eq, hΦ0, hΦ1, Matrix.mul_smul, Matrix.smul_mul, conj_outer_symm F.mat F.symm u₀]
  have hPQ : reshetikhinD cfg0.P cfg0.Q = (-2 : ℝ) • cfg0.Q - (-2 : ℝ) • cfg0.P :=
    familyI_sufficiency cfg0.P cfg0.Q cfg0.hP_sq cfg0.hQ_sq
      (braid_of_cycle cfg0.P F.mat ((-1 : ℝ) ^ k) (by rw [← mul_pow]; norm_num) cfg0.hP_sq F.sq hcycle)
  have hrc' : reshetikhinD A B = EB - EA := hrc
  rw [← h12A, ← h12B, reshetikhinD_one_sub_two, hrc', hPQ, smul_sub]
  ext i j
  have hAij := congrFun (congrFun hEA_eq i) j
  have hBij := congrFun (congrFun hEB_eq i) j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hAij hBij ⊢
  linarith

/-! ## 3. Corollary 2: `perm_next_ge4_of_cycle` (Section 5.2, `4 ≤ k < n`) -/

theorem perm_next_ge4_of_cycle (n k : ℕ) (hk4 : 4 ≤ k) (hkn : k < n)
    (F : SymmInvolution (k + 2)) (hF : F.mat = Matrix.of (recouplingF n (k + 1)))
    (hcycle : parityDiag (k + 1) * (F.mat * parityDiag (k + 1) * F.mat) * parityDiag (k + 1) =
      ((-1 : ℝ) ^ (k + 1)) • F.mat)
    (a e : Fin (n + 1) → ℝ)
    (hrc : BlockRC F.mat (fun i : Fin (k + 2) => a ⟨i.val, by omega⟩)
                         (fun i : Fin (k + 2) => e ⟨i.val, by omega⟩))
    (ha_prev : ∀ i : Fin (n + 1), i.val < k → a i = (1 - (-1 : ℝ) ^ i.val) / 2)
    (he_prev : ∀ i : Fin (n + 1), i.val < k → e i = -(1 - (-1 : ℝ) ^ i.val) / 4) :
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
            outer (fun r => cfg.Φ r 3) (fun r => cfg.Φ r 3)) := by
  intro x y ηu ηw
  let u₀ : Fin (k + 2) → ℝ := fun i => if i = ⟨k, by omega⟩ then 1 else 0
  let w₀ : Fin (k + 2) → ℝ := fun i => if i = ⟨k + 1, by omega⟩ then 1 else 0
  have hu0_norm : u₀ ⬝ᵥ u₀ = 1 := by simp [u₀, dotProduct]
  have hw0_norm : w₀ ⬝ᵥ w₀ = 1 := by simp [w₀, dotProduct]
  have huw : u₀ ⬝ᵥ w₀ = 0 := by
    simp only [u₀, w₀, dotProduct]
    apply Finset.sum_eq_zero; intro i _
    by_cases h1 : i = ⟨k, by omega⟩
    · have h2 : i ≠ ⟨k + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val (h1.symm.trans h); dsimp at this; omega
      simp [h2]
    · simp [h1]
  have hσ_eq : -((-1 : ℝ) ^ (k + 1)) = (-1 : ℝ) ^ k := by rw [pow_succ]; ring
  have hPu0 : parityDiag (k + 1) *ᵥ u₀ = (-((-1 : ℝ) ^ (k + 1))) • u₀ := by
    rw [hσ_eq]; exact parityDiag_mulVec_single (k + 1) ⟨k, by omega⟩
  have hPw0 : parityDiag (k + 1) *ᵥ w₀ = ((-1 : ℝ) ^ (k + 1)) • w₀ :=
    parityDiag_mulVec_single (k + 1) ⟨k + 1, by omega⟩
  let cfg0 := buildOrbitConfig_neg (k + 1) F hcycle u₀ w₀ hu0_norm hw0_norm huw hPu0 hPw0
  have hα : -(u₀ ⬝ᵥ (F.mat *ᵥ u₀)) = -qVal n k := by
    congr 1
    simp only [u₀, dotProduct, mulVec]
    rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (k + 2))]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (k + 2))]
      · simp [hF, recouplingF_next_kk n k hkn]
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro i _ hi; simp [hi]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hβ : w₀ ⬝ᵥ (F.mat *ᵥ w₀) = rVal n k := by
    simp only [w₀, dotProduct, mulVec]
    rw [Finset.sum_eq_single (⟨k + 1, by omega⟩ : Fin (k + 2))]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (⟨k + 1, by omega⟩ : Fin (k + 2))]
      · simp [hF, recouplingF_next_k1k1 n k hkn]
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro i _ hi; simp [hi]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hc_val : u₀ ⬝ᵥ (F.mat *ᵥ w₀) = recouplingF n (k + 1) ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
    simp only [u₀, w₀, dotProduct, mulVec]
    rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (k + 2))]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (⟨k + 1, by omega⟩ : Fin (k + 2))]
      · simp [hF]
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro i _ hi; simp [hi]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hc_ne : u₀ ⬝ᵥ (F.mat *ᵥ w₀) ≠ 0 := by
    rw [hc_val]; exact recouplingF_last_col_ne_zero n (k + 1) (by omega) ⟨k, by omega⟩
  -- Prove 6-vector linear independence of cfg0.Φ using even rows (0, 2) and odd rows (1, 3)!
  have hli0 : LinearIndependent ℝ (fun i : Fin 6 => fun r : Fin (k + 2) => cfg0.Φ r i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- Evaluate hg at any row r < k: u₀ r = 0, w₀ r = 0,
    -- u₁ r = -F r k, u₂ r = σ * (-1)^r * (-F r k), w₁ r = F r (k+1), w₂ r = -σ * (-1)^r * F r (k+1)!
    have hrow : ∀ (r : Fin (k + 2)), r.val < k →
        (-(g 1) + ((-1 : ℝ) ^ k) * (-1 : ℝ) ^ r.val * (-(g 2))) * recouplingF n (k + 1) r ⟨k, by omega⟩ +
        (g 4 + (-((-1 : ℝ) ^ k)) * (-1 : ℝ) ^ r.val * (g 5)) * recouplingF n (k + 1) r ⟨k + 1, by omega⟩ = 0 := by
      intro r hr
      have hgr := congrFun hg r
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Fin.sum_univ_six] at hgr
      have hΦ0 : cfg0.Φ r 0 = 0 := by
        change u₀ r = 0; simp [u₀, show r ≠ ⟨k, by omega⟩ from fun h => by have := congrArg Fin.val h; dsimp at this; omega]
      have hΦ3 : cfg0.Φ r 3 = 0 := by
        change w₀ r = 0; simp [w₀, show r ≠ ⟨k + 1, by omega⟩ from fun h => by have := congrArg Fin.val h; dsimp at this; omega]
      have hΦ1 : cfg0.Φ r 1 = -recouplingF n (k + 1) r ⟨k, by omega⟩ := by
        change ((-F.mat) *ᵥ u₀) r = _
        simp only [mulVec, dotProduct, u₀, Matrix.neg_apply, hF, Matrix.of_apply]
        rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (k + 2))]
        · simp
        · intro j _ hj; simp [hj]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hΦ4 : cfg0.Φ r 4 = recouplingF n (k + 1) r ⟨k + 1, by omega⟩ := by
        change (-((-F.mat) *ᵥ w₀)) r = _
        simp only [Pi.neg_apply, mulVec, dotProduct, w₀, Matrix.neg_apply, hF, Matrix.of_apply]
        rw [Finset.sum_eq_single (⟨k + 1, by omega⟩ : Fin (k + 2))]
        · simp
        · intro j _ hj; simp [hj]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      -- Use P * Φ = Φ * orbitP to read off Φ r 2 = σ * (-1)^r * Φ r 1 and Φ r 5 = -σ * (-1)^r * Φ r 4!
      have hΦ2 : cfg0.Φ r 2 = (-1 : ℝ) ^ k * (-1 : ℝ) ^ r.val * cfg0.Φ r 1 := by
        have hP := congrFun (congrFun cfg0.hPΦ r) 1
        simp only [cfg0.hPΦ, mul_apply, parityDiag, diagonal_apply, orbitP, Matrix.of_apply,
          Fin.sum_univ_six] at hP
        -- P * Φ at (r, 1) = (-1)^r * Φ r 1; Φ * orbitP at (r, 1) = σ * Φ r 2!
        have hL : (cfg0.P * cfg0.Φ) r 1 = (-1 : ℝ) ^ r.val * cfg0.Φ r 1 := by
          change (parityDiag (k + 1) * cfg0.Φ) r 1 = _
          rw [parityDiag, Matrix.diagonal_mul]
        have hR : (cfg0.Φ * orbitP (-((-1 : ℝ) ^ (k + 1)))) r 1 = (-1 : ℝ) ^ k * cfg0.Φ r 2 := by
          simp only [orbitP, mul_apply, Matrix.of_apply, Fin.sum_univ_six, hσ_eq]; norm_num; ring
        have hEq : (-1 : ℝ) ^ r.val * cfg0.Φ r 1 = (-1 : ℝ) ^ k * cfg0.Φ r 2 := by
          rw [← hL, ← hR]; exact congrFun (congrFun cfg0.hPΦ r) 1
        have h2 := congrArg ((-1 : ℝ) ^ k * ·) hEq
        have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        linarith [show (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * cfg0.Φ r 2) = cfg0.Φ r 2 by rw [← mul_assoc, hsq, one_mul]]
      have hΦ5 : cfg0.Φ r 5 = -((-1 : ℝ) ^ k) * (-1 : ℝ) ^ r.val * cfg0.Φ r 4 := by
        have hL : (cfg0.P * cfg0.Φ) r 4 = (-1 : ℝ) ^ r.val * cfg0.Φ r 4 := by
          change (parityDiag (k + 1) * cfg0.Φ) r 4 = _
          rw [parityDiag, Matrix.diagonal_mul]
        have hR : (cfg0.Φ * orbitP (-((-1 : ℝ) ^ (k + 1)))) r 4 = -((-1 : ℝ) ^ k) * cfg0.Φ r 5 := by
          simp only [orbitP, mul_apply, Matrix.of_apply, Fin.sum_univ_six, hσ_eq]; norm_num; ring
        have hEq : (-1 : ℝ) ^ r.val * cfg0.Φ r 4 = -((-1 : ℝ) ^ k) * cfg0.Φ r 5 := by
          rw [← hL, ← hR]; exact congrFun (congrFun cfg0.hPΦ r) 4
        have h2 := congrArg (-((-1 : ℝ) ^ k) * ·) hEq
        have hsq : -((-1 : ℝ) ^ k) * -((-1 : ℝ) ^ k) = 1 := by rw [neg_mul_neg, ← mul_pow]; norm_num
        linarith [show -((-1 : ℝ) ^ k) * (-((-1 : ℝ) ^ k) * cfg0.Φ r 5) = cfg0.Φ r 5 by rw [← mul_assoc, hsq, one_mul]]
      rw [hΦ0, hΦ3, hΦ2, hΦ5, hΦ1, hΦ4] at hgr
      linarith
    -- Even rows r = 0 and r = 2 (both < k since 4 ≤ k):
    have he0 := hrow ⟨0, by omega⟩ (by dsimp; omega)
    have he2 := hrow ⟨2, by omega⟩ (by dsimp; omega)
    simp only [Fin.val_mk, pow_zero, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one] at he0 he2
    have hdet_e := recouplingF_next_two_row_det_ne_zero n k hkn ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp)
    have hA_even : -(g 1) + (-1 : ℝ) ^ k * -(g 2) = 0 ∧ g 4 + -((-1 : ℝ) ^ k) * g 5 = 0 := by
      set A := -(g 1) + (-1 : ℝ) ^ k * -(g 2)
      set B := g 4 + -((-1 : ℝ) ^ k) * g 5
      set f00 := recouplingF n (k + 1) ⟨0, by omega⟩ ⟨k, by omega⟩
      set f01 := recouplingF n (k + 1) ⟨0, by omega⟩ ⟨k + 1, by omega⟩
      set f20 := recouplingF n (k + 1) ⟨2, by omega⟩ ⟨k, by omega⟩
      set f21 := recouplingF n (k + 1) ⟨2, by omega⟩ ⟨k + 1, by omega⟩
      have hA0 : A * (f00 * f21 - f20 * f01) = 0 := by linear_combination f21 * he0 - f01 * he2
      have hB0 : B * (f00 * f21 - f20 * f01) = 0 := by linear_combination -f20 * he0 + f00 * he2
      exact ⟨(mul_eq_zero.mp hA0).resolve_right hdet_e, (mul_eq_zero.mp hB0).resolve_right hdet_e⟩
    -- Odd rows r = 1 and r = 3 (both < k since 4 ≤ k):
    have ho1 := hrow ⟨1, by omega⟩ (show (1 : ℕ) < k by omega)
    have ho3 := hrow ⟨3, by omega⟩ (show (3 : ℕ) < k by omega)
    simp only [Fin.val_mk, pow_one, show (-1 : ℝ) ^ 3 = -1 by norm_num] at ho1 ho3
    have hdet_o := recouplingF_next_two_row_det_ne_zero n k hkn ⟨1, by omega⟩ ⟨3, by omega⟩ (by simp)
    have hA_odd : -(g 1) + (-1 : ℝ) ^ k * (-1) * -(g 2) = 0 ∧ g 4 + -((-1 : ℝ) ^ k) * (-1) * g 5 = 0 := by
      set A := -(g 1) + (-1 : ℝ) ^ k * (-1) * -(g 2)
      set B := g 4 + -((-1 : ℝ) ^ k) * (-1) * g 5
      set f10 := recouplingF n (k + 1) ⟨1, by omega⟩ ⟨k, by omega⟩
      set f11 := recouplingF n (k + 1) ⟨1, by omega⟩ ⟨k + 1, by omega⟩
      set f30 := recouplingF n (k + 1) ⟨3, by omega⟩ ⟨k, by omega⟩
      set f31 := recouplingF n (k + 1) ⟨3, by omega⟩ ⟨k + 1, by omega⟩
      have hA0 : A * (f10 * f31 - f30 * f11) = 0 := by linear_combination f31 * ho1 - f11 * ho3
      have hB0 : B * (f10 * f31 - f30 * f11) = 0 := by linear_combination -f30 * ho1 + f10 * ho3
      exact ⟨(mul_eq_zero.mp hA0).resolve_right hdet_o, (mul_eq_zero.mp hB0).resolve_right hdet_o⟩
    have hσ_ne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hg1 : g 1 = 0 := by linarith [hA_even.1, hA_odd.1]
    have hg2 : g 2 = 0 := by
      have : (-1 : ℝ) ^ k * g 2 = 0 := by linarith [hA_even.1, hg1]
      exact (mul_eq_zero.mp this).resolve_left hσ_ne
    have hg4 : g 4 = 0 := by linarith [hA_even.2, hA_odd.2]
    have hg5 : g 5 = 0 := by
      have : (-1 : ℝ) ^ k * g 5 = 0 := by linarith [hA_even.2, hg4]
      exact (mul_eq_zero.mp this).resolve_left hσ_ne
    have hg0 : g 0 = 0 := by
      have h := congrFun hg ⟨k, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Fin.sum_univ_six,
        hg1, hg2, hg4, hg5, zero_mul, add_zero, zero_add] at h
      have hΦ0 : cfg0.Φ ⟨k, by omega⟩ 0 = 1 := by change u₀ ⟨k, by omega⟩ = 1; simp [u₀]
      have hΦ3 : cfg0.Φ ⟨k, by omega⟩ 3 = 0 := by
        change w₀ ⟨k, by omega⟩ = 0
        simp [w₀, show (⟨k, by omega⟩ : Fin (k + 2)) ≠ ⟨k + 1, by omega⟩ from fun heq => by have := congrArg Fin.val heq; dsimp at this; omega]
      rw [hΦ0, hΦ3] at h; linarith
    have hg3 : g 3 = 0 := by
      have h := congrFun hg ⟨k + 1, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Fin.sum_univ_six,
        hg0, hg1, hg2, hg4, hg5, zero_mul, add_zero, zero_add] at h
      have hΦ3 : cfg0.Φ ⟨k + 1, by omega⟩ 3 = 1 := by change w₀ ⟨k + 1, by omega⟩ = 1; simp [w₀]
      rw [hΦ3] at h; linarith
    intro i; fin_cases i <;> assumption
  -- Residual equation for cfg0:
  have hres0 :
      reshetikhinD (cfg0.P + cfg0.Φ * orbitU x y * cfg0.Φᵀ)
                   (cfg0.Q + cfg0.Φ * orbitV x y * cfg0.Φᵀ) -
      reshetikhinD cfg0.P cfg0.Q =
      ηu • (outer (fun r => cfg0.Φ r 1) (fun r => cfg0.Φ r 1) -
            outer (fun r => cfg0.Φ r 0) (fun r => cfg0.Φ r 0)) +
      ηw • (outer (fun r => cfg0.Φ r 4) (fun r => cfg0.Φ r 4) -
            outer (fun r => cfg0.Φ r 3) (fun r => cfg0.Φ r 3)) := by
    let A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := diagonal (fun i : Fin (k + 2) => a ⟨i.val, by omega⟩)
    let B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := F.mat * A * F.mat
    let EA : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := diagonal (fun i : Fin (k + 2) => e ⟨i.val, by omega⟩)
    let EB : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := F.mat * EA * F.mat
    have hP_eq : cfg0.P = parityDiag (k + 1) := rfl
    have hQ_eq : cfg0.Q = F.mat * parityDiag (k + 1) * F.mat := rfl
    have hΦ0 : (fun r => cfg0.Φ r 0) = u₀ := rfl
    have hΦ3 : (fun r => cfg0.Φ r 3) = w₀ := rfl
    have hΦ1_outer : outer (fun r => cfg0.Φ r 1) (fun r => cfg0.Φ r 1) = F.mat * outer u₀ u₀ * F.mat := by
      have h1 : (fun r => cfg0.Φ r 1) = -(F.mat *ᵥ u₀) := by ext r; change ((-F.mat) *ᵥ u₀) r = _; rw [neg_mulVec, Pi.neg_apply]
      rw [h1, conj_outer_symm F.mat F.symm u₀]; ext r s; simp [outer]
    have hΦ4_outer : outer (fun r => cfg0.Φ r 4) (fun r => cfg0.Φ r 4) = F.mat * outer w₀ w₀ * F.mat := by
      have h4 : (fun r => cfg0.Φ r 4) = F.mat *ᵥ w₀ := by ext r; change (-((-F.mat) *ᵥ w₀)) r = _; rw [neg_mulVec, neg_neg]
      rw [h4, conj_outer_symm F.mat F.symm w₀]
    have h12A : 1 - (2 : ℝ) • A = cfg0.P + cfg0.Φ * orbitU x y * cfg0.Φᵀ := by
      rw [phi_orbitU_phiT, hP_eq, hΦ0, hΦ3]
      ext i j
      simp only [A, parityDiag, outer, u₀, w₀, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        one_apply, diagonal_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        by_cases hik : i = ⟨k, by omega⟩
        · subst hik
          have hne : (⟨k, by omega⟩ : Fin (k + 2)) ≠ ⟨k + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [hne, x]
        · by_cases hik1 : i = ⟨k + 1, by omega⟩
          · subst hik1; simp [hik, y]
          · have hlt : i.val < k := by
              have := i.isLt
              have h1 : i.val ≠ k := fun h => hik (Fin.ext h)
              have h2 : i.val ≠ k + 1 := fun h => hik1 (Fin.ext h)
              omega
            rw [if_pos rfl, if_neg hik, if_neg hik1, ha_prev ⟨i.val, by omega⟩ hlt]; simp; ring
      · have hzero : ∀ (c : Fin (k + 2)), (if i = c then (1 : ℝ) else 0) * (if j = c then 1 else 0) = 0 := by
          intro c; by_cases h1 : i = c
          · have h2 : j ≠ c := fun h => hij (h1.trans h.symm)
            simp [h2]
          · simp [h1]
        simp [hij, hzero]
    have h12B : 1 - (2 : ℝ) • B = cfg0.Q + cfg0.Φ * orbitV x y * cfg0.Φᵀ := by
      have hconj : F.mat * (1 - (2 : ℝ) • A) * F.mat = 1 - (2 : ℝ) • B := by
        simp only [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, F.sq]
      rw [← hconj, h12A, phi_orbitU_phiT, phi_orbitV_phiT, hP_eq, hQ_eq, hΦ0, hΦ3,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← hΦ1_outer, ← hΦ4_outer]
    have hEA_eq : (-8 : ℝ) • EA + (2 : ℝ) • cfg0.P - (2 : ℝ) • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) =
        ηu • outer (fun r => cfg0.Φ r 0) (fun r => cfg0.Φ r 0) +
        ηw • outer (fun r => cfg0.Φ r 3) (fun r => cfg0.Φ r 3) := by
      rw [hP_eq, hΦ0, hΦ3]
      ext i j
      simp only [EA, parityDiag, outer, u₀, w₀, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        one_apply, diagonal_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        by_cases hik : i = ⟨k, by omega⟩
        · subst hik
          have hne : (⟨k, by omega⟩ : Fin (k + 2)) ≠ ⟨k + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [hne, ηu]; ring
        · by_cases hik1 : i = ⟨k + 1, by omega⟩
          · subst hik1; simp [hik, ηw]; ring
          · have hlt : i.val < k := by
              have := i.isLt
              have h1 : i.val ≠ k := fun h => hik (Fin.ext h)
              have h2 : i.val ≠ k + 1 := fun h => hik1 (Fin.ext h)
              omega
            rw [if_pos rfl, if_neg hik, if_neg hik1, he_prev ⟨i.val, by omega⟩ hlt]; simp; ring
      · have hzero : ∀ (c : Fin (k + 2)), (if i = c then (1 : ℝ) else 0) * (if j = c then 1 else 0) = 0 := by
          intro c; by_cases h1 : i = c
          · have h2 : j ≠ c := fun h => hij (h1.trans h.symm)
            simp [h2]
          · simp [h1]
        simp [hij, hzero]
    have hEB_eq : (-8 : ℝ) • EB + (2 : ℝ) • cfg0.Q - (2 : ℝ) • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) =
        ηu • outer (fun r => cfg0.Φ r 1) (fun r => cfg0.Φ r 1) +
        ηw • outer (fun r => cfg0.Φ r 4) (fun r => cfg0.Φ r 4) := by
      have hconj : F.mat * ((-8 : ℝ) • EA + (2 : ℝ) • cfg0.P - (2 : ℝ) • 1) * F.mat =
          (-8 : ℝ) • EB + (2 : ℝ) • cfg0.Q - (2 : ℝ) • 1 := by
        simp only [EB, hP_eq, hQ_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, F.sq]
      rw [← hconj, hEA_eq, hΦ0, hΦ3, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← hΦ1_outer, ← hΦ4_outer]
    have hPQ : reshetikhinD cfg0.P cfg0.Q = (-2 : ℝ) • cfg0.Q - (-2 : ℝ) • cfg0.P :=
      familyI_sufficiency cfg0.P cfg0.Q cfg0.hP_sq cfg0.hQ_sq
        (braid_of_cycle cfg0.P F.mat ((-1 : ℝ) ^ (k + 1)) (by rw [← mul_pow]; norm_num) cfg0.hP_sq F.sq hcycle)
    have hrc' : reshetikhinD A B = EB - EA := hrc
    rw [← h12A, ← h12B, reshetikhinD_one_sub_two, hrc', hPQ, smul_sub]
    ext i j
    have hAij := congrFun (congrFun hEA_eq i) j
    have hBij := congrFun (congrFun hEB_eq i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hAij hBij ⊢
    linarith
  exact ⟨k + 2, u₀ ⬝ᵥ (F.mat *ᵥ w₀), cfg0.cast hσ_eq hα hβ rfl, hc_ne, hli0, hres0⟩


/-! ## 4. Corollary 3: `perm_k3_block4_of_cycle` (Section 5.3, `k = 3`, `4 ≤ n`) -/

theorem perm_k3_block4_of_cycle (n : ℕ) (hn4 : 4 ≤ n)
    (F : SymmInvolution 5) (hF : F.mat = Matrix.of (recouplingF n 4))
    (hcycle : parityDiag 4 * (F.mat * parityDiag 4 * F.mat) * parityDiag 4 = ((-1 : ℝ) ^ 4) • F.mat)
    (a e : Fin (n + 1) → ℝ)
    (hrc : BlockRC F.mat (fun i : Fin 5 => a ⟨i.val, by omega⟩)
                         (fun i : Fin 5 => e ⟨i.val, by omega⟩))
    (ha0 : a ⟨0, by omega⟩ = 0) (ha1 : a ⟨1, by omega⟩ = 1) (ha2 : a ⟨2, by omega⟩ = 0)
    (he0 : e ⟨0, by omega⟩ = 0) (he1 : e ⟨1, by omega⟩ = -1 / 2) (he2 : e ⟨2, by omega⟩ = 0) :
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
            outer (fun r => cfg.Φ r 3) (fun r => cfg.Φ r 3)) := by
  intro x y ηu ηw
  let u₀ : Fin 5 → ℝ := fun i => if i = ⟨3, by omega⟩ then 1 else 0
  let w₀ : Fin 5 → ℝ := fun i => if i = ⟨4, by omega⟩ then 1 else 0
  have hu0_norm : u₀ ⬝ᵥ u₀ = 1 := by simp [u₀, dotProduct]
  have hw0_norm : w₀ ⬝ᵥ w₀ = 1 := by simp [w₀, dotProduct]
  have huw : u₀ ⬝ᵥ w₀ = 0 := by simp [u₀, w₀, dotProduct, Fin.sum_univ_five]
  have hσ_eq : -((-1 : ℝ) ^ 4) = (-1 : ℝ) := by norm_num
  have hPu0 : parityDiag 4 *ᵥ u₀ = (-((-1 : ℝ) ^ 4)) • u₀ := by
    have h := parityDiag_mulVec_single 4 ⟨3, by omega⟩
    simpa [u₀, show (-1 : ℝ) ^ 3 = -((-1 : ℝ) ^ 4) by norm_num] using h
  have hPw0 : parityDiag 4 *ᵥ w₀ = ((-1 : ℝ) ^ 4) • w₀ := by
    simpa [w₀] using parityDiag_mulVec_single 4 ⟨4, by omega⟩
  let cfg0 := buildOrbitConfig_neg 4 F hcycle u₀ w₀ hu0_norm hw0_norm huw hPu0 hPw0
  have hα : -(u₀ ⬝ᵥ (F.mat *ᵥ u₀)) = -1 / 2 := by
    have hq3 : recouplingF n 4 ⟨3, by omega⟩ ⟨3, by omega⟩ = 1 / 2 := by
      rw [recouplingF_next_kk n 3 (by omega), qVal_3 n hn4]
    have hval : u₀ ⬝ᵥ (F.mat *ᵥ u₀) = recouplingF n 4 ⟨3, by omega⟩ ⟨3, by omega⟩ := by
      simp [u₀, dotProduct, mulVec, hF, Fin.sum_univ_five]
    rw [hval, hq3]; ring
  have hβ : w₀ ⬝ᵥ (F.mat *ᵥ w₀) = rVal n 3 := by
    have hval : w₀ ⬝ᵥ (F.mat *ᵥ w₀) = recouplingF n 4 ⟨4, by omega⟩ ⟨4, by omega⟩ := by
      simp [w₀, dotProduct, mulVec, hF, Fin.sum_univ_five]
    rw [hval]; exact recouplingF_next_k1k1 n 3 (by omega)
  have hc_ne : u₀ ⬝ᵥ (F.mat *ᵥ w₀) ≠ 0 := by
    have hval : u₀ ⬝ᵥ (F.mat *ᵥ w₀) = recouplingF n 4 ⟨3, by omega⟩ ⟨4, by omega⟩ := by
      simp [u₀, w₀, dotProduct, mulVec, hF, Fin.sum_univ_five]
    rw [hval]; exact recouplingF_last_col_ne_zero n 4 hn4 ⟨3, by omega⟩
  -- 5-vector linear independence of {u₀, u₁, w₀, w₁, w₂} from even rows (0, 2) and odd row (1)!
  have hli0 : LinearIndependent ℝ (fun i : Fin 5 => fun r : Fin 5 =>
      cfg0.Φ r (if i.val < 2 then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hΦ_col : ∀ r : Fin 5,
        cfg0.Φ r 1 = -recouplingF n 4 r ⟨3, by omega⟩ ∧
        cfg0.Φ r 4 = recouplingF n 4 r ⟨4, by omega⟩ ∧
        cfg0.Φ r 5 = (-1 : ℝ) ^ r.val * recouplingF n 4 r ⟨4, by omega⟩ := by
      intro r
      have h1 : cfg0.Φ r 1 = -recouplingF n 4 r ⟨3, by omega⟩ := by
        change ((-F.mat) *ᵥ u₀) r = _
        simp [mulVec, dotProduct, u₀, hF, Fin.sum_univ_five]
      have h4 : cfg0.Φ r 4 = recouplingF n 4 r ⟨4, by omega⟩ := by
        change (-((-F.mat) *ᵥ w₀)) r = _
        simp [mulVec, dotProduct, w₀, hF, Fin.sum_univ_five]
      have h5 : cfg0.Φ r 5 = (-1 : ℝ) ^ r.val * cfg0.Φ r 4 := by
        have hL : (cfg0.P * cfg0.Φ) r 4 = (-1 : ℝ) ^ r.val * cfg0.Φ r 4 := by
          change (parityDiag 4 * cfg0.Φ) r 4 = _; rw [parityDiag, Matrix.diagonal_mul]
        have hR : (cfg0.Φ * orbitP (-((-1 : ℝ) ^ 4))) r 4 = cfg0.Φ r 5 := by
          simp only [orbitP, mul_apply, Matrix.of_apply, Fin.sum_univ_six, hσ_eq]; norm_num
        have hEq := congrFun (congrFun cfg0.hPΦ r) 4
        rw [hL, hR] at hEq; exact hEq.symm
      rw [h4] at h5
      exact ⟨h1, h4, h5⟩
    have hrow : ∀ (r : Fin 5), r.val < 3 →
        -(g 1) * recouplingF n 4 r ⟨3, by omega⟩ +
        (g 3 + (-1 : ℝ) ^ r.val * g 4) * recouplingF n 4 r ⟨4, by omega⟩ = 0 := by
      intro r hr
      have hgr := congrFun hg r
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Fin.sum_univ_five] at hgr
      have h0 : cfg0.Φ r 0 = 0 := by
        have hne : r ≠ ⟨3, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        change u₀ r = 0; simp only [u₀, hne, ↓reduceIte]
      have h3 : cfg0.Φ r 3 = 0 := by
        have hne : r ≠ ⟨4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        change w₀ r = 0; simp only [w₀, hne, ↓reduceIte]
      rcases hΦ_col r with ⟨h1, h4, h5⟩
      norm_num at hgr
      rw [h0, h1, h3, h4, h5] at hgr
      linarith
    have he0 := hrow ⟨0, by omega⟩ (by dsimp; omega)
    have he2 := hrow ⟨2, by omega⟩ (by dsimp; omega)
    have ho1 := hrow ⟨1, by omega⟩ (by dsimp; omega)
    simp only [Fin.val_mk, pow_zero, pow_one, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul] at he0 he2 ho1
    have hdet_e := recouplingF_next_two_row_det_ne_zero n 3 (by omega) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp)
    have hg1 : g 1 = 0 := by
      set f00 := recouplingF n 4 ⟨0, by omega⟩ ⟨3, by omega⟩
      set f01 := recouplingF n 4 ⟨0, by omega⟩ ⟨4, by omega⟩
      set f20 := recouplingF n 4 ⟨2, by omega⟩ ⟨3, by omega⟩
      set f21 := recouplingF n 4 ⟨2, by omega⟩ ⟨4, by omega⟩
      have h : (-(g 1)) * (f00 * f21 - f20 * f01) = 0 := by linear_combination f21 * he0 - f01 * he2
      have hng := (mul_eq_zero.mp h).resolve_right hdet_e
      linarith
    have hg34_plus : g 3 + g 4 = 0 := by
      set f00 := recouplingF n 4 ⟨0, by omega⟩ ⟨3, by omega⟩
      set f01 := recouplingF n 4 ⟨0, by omega⟩ ⟨4, by omega⟩
      set f20 := recouplingF n 4 ⟨2, by omega⟩ ⟨3, by omega⟩
      set f21 := recouplingF n 4 ⟨2, by omega⟩ ⟨4, by omega⟩
      have h : (g 3 + g 4) * (f00 * f21 - f20 * f01) = 0 := by linear_combination -f20 * he0 + f00 * he2
      exact (mul_eq_zero.mp h).resolve_right hdet_e
    have hg34_minus : g 3 - g 4 = 0 := by
      rw [hg1] at ho1
      have hne : recouplingF n 4 ⟨1, by omega⟩ ⟨4, by omega⟩ ≠ 0 :=
        recouplingF_last_col_ne_zero n 4 hn4 ⟨1, by omega⟩
      have h : (g 3 - g 4) * recouplingF n 4 ⟨1, by omega⟩ ⟨4, by omega⟩ = 0 := by linarith
      exact (mul_eq_zero.mp h).resolve_right hne
    have hg3 : g 3 = 0 := by linarith
    have hg4 : g 4 = 0 := by linarith
    have hg0 : g 0 = 0 := by
      have h := congrFun hg ⟨3, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Fin.sum_univ_five,
        hg1, hg3, hg4, zero_mul, add_zero] at h
      norm_num at h
      have hΦ0 : cfg0.Φ 3 0 = 1 := by change u₀ 3 = 1; simp [u₀]
      have hΦ3 : cfg0.Φ 3 3 = 0 := by change w₀ 3 = 0; simp [w₀]
      rw [hΦ0, hΦ3] at h; linarith
    have hg2 : g 2 = 0 := by
      have h := congrFun hg ⟨4, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Fin.sum_univ_five,
        hg0, hg1, hg3, hg4, zero_mul, add_zero, zero_add] at h
      have hΦ3 : cfg0.Φ ⟨4, by omega⟩ (if (2 : Fin 5).val < 2 then ⟨(2 : Fin 5).val, by omega⟩ else ⟨(2 : Fin 5).val + 1, by omega⟩) = 1 := by
        change w₀ ⟨4, by omega⟩ = 1; simp [w₀]
      rw [hΦ3] at h; linarith
    intro i; fin_cases i <;> assumption
  -- Residual equation on block 4:
  have hres0 :
      reshetikhinD (cfg0.P + cfg0.Φ * orbitU x y * cfg0.Φᵀ)
                   (cfg0.Q + cfg0.Φ * orbitV x y * cfg0.Φᵀ) -
      reshetikhinD cfg0.P cfg0.Q =
      ηu • (outer (fun r => cfg0.Φ r 1) (fun r => cfg0.Φ r 1) -
            outer (fun r => cfg0.Φ r 0) (fun r => cfg0.Φ r 0)) +
      ηw • (outer (fun r => cfg0.Φ r 4) (fun r => cfg0.Φ r 4) -
            outer (fun r => cfg0.Φ r 3) (fun r => cfg0.Φ r 3)) := by
    let A : Matrix (Fin 5) (Fin 5) ℝ := diagonal (fun i : Fin 5 => a ⟨i.val, by omega⟩)
    let B : Matrix (Fin 5) (Fin 5) ℝ := F.mat * A * F.mat
    let EA : Matrix (Fin 5) (Fin 5) ℝ := diagonal (fun i : Fin 5 => e ⟨i.val, by omega⟩)
    let EB : Matrix (Fin 5) (Fin 5) ℝ := F.mat * EA * F.mat
    have hP_eq : cfg0.P = parityDiag 4 := rfl
    have hQ_eq : cfg0.Q = F.mat * parityDiag 4 * F.mat := rfl
    have hΦ0 : (fun r => cfg0.Φ r 0) = u₀ := rfl
    have hΦ3 : (fun r => cfg0.Φ r 3) = w₀ := rfl
    have hΦ1_outer : outer (fun r => cfg0.Φ r 1) (fun r => cfg0.Φ r 1) = F.mat * outer u₀ u₀ * F.mat := by
      have h1 : (fun r => cfg0.Φ r 1) = -(F.mat *ᵥ u₀) := by ext r; change ((-F.mat) *ᵥ u₀) r = _; rw [neg_mulVec, Pi.neg_apply]
      rw [h1, conj_outer_symm F.mat F.symm u₀]; ext r s; simp [outer]
    have hΦ4_outer : outer (fun r => cfg0.Φ r 4) (fun r => cfg0.Φ r 4) = F.mat * outer w₀ w₀ * F.mat := by
      have h4 : (fun r => cfg0.Φ r 4) = F.mat *ᵥ w₀ := by ext r; change (-((-F.mat) *ᵥ w₀)) r = _; rw [neg_mulVec, neg_neg]
      rw [h4, conj_outer_symm F.mat F.symm w₀]
    have h12A : 1 - (2 : ℝ) • A = cfg0.P + cfg0.Φ * orbitU x y * cfg0.Φᵀ := by
      rw [phi_orbitU_phiT, hP_eq, hΦ0, hΦ3]
      ext i j
      simp only [A, parityDiag, outer, u₀, w₀, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        one_apply, diagonal_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        have ha0' : a 0 = 0 := ha0
        fin_cases i
        · simp only [Fin.zero_eta, Fin.val_mk, Fin.isValue]; rw [ha0']; norm_num
        · simp only [Fin.mk_one, Fin.val_mk, Fin.isValue]; rw [ha1]; norm_num
        · simp only [Fin.reduceFinMk, Fin.val_mk, Fin.isValue]; rw [ha2]; norm_num
        · simp only [Fin.reduceFinMk, Fin.val_mk, Fin.isValue, x]; norm_num; ring
        · simp only [Fin.reduceFinMk, Fin.val_mk, Fin.isValue, y]; norm_num; ring
      · have hzero : ∀ (c : Fin 5), (if i = c then (1 : ℝ) else 0) * (if j = c then 1 else 0) = 0 := by
          intro c; by_cases h1 : i = c
          · have h2 : j ≠ c := fun h => hij (h1.trans h.symm); simp [h2]
          · simp [h1]
        simp [hij, hzero]
    have h12B : 1 - (2 : ℝ) • B = cfg0.Q + cfg0.Φ * orbitV x y * cfg0.Φᵀ := by
      have hconj : F.mat * (1 - (2 : ℝ) • A) * F.mat = 1 - (2 : ℝ) • B := by
        simp only [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, F.sq]
      rw [← hconj, h12A, phi_orbitU_phiT, phi_orbitV_phiT, hP_eq, hQ_eq, hΦ0, hΦ3,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← hΦ1_outer, ← hΦ4_outer]
    have hEA_eq : (-8 : ℝ) • EA + (2 : ℝ) • cfg0.P - (2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) =
        ηu • outer (fun r => cfg0.Φ r 0) (fun r => cfg0.Φ r 0) +
        ηw • outer (fun r => cfg0.Φ r 3) (fun r => cfg0.Φ r 3) := by
      rw [hP_eq, hΦ0, hΦ3]
      ext i j
      simp only [EA, parityDiag, outer, u₀, w₀, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        one_apply, diagonal_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        have he0' : e 0 = 0 := he0
        fin_cases i
        · simp only [Fin.zero_eta, Fin.val_mk, Fin.isValue]; rw [he0']; norm_num
        · simp only [Fin.mk_one, Fin.val_mk, Fin.isValue]; rw [he1]; norm_num
        · simp only [Fin.reduceFinMk, Fin.val_mk, Fin.isValue]; rw [he2]; norm_num
        · simp only [Fin.reduceFinMk, Fin.val_mk, Fin.isValue, ηu]; norm_num; ring
        · simp only [Fin.reduceFinMk, Fin.val_mk, Fin.isValue, ηw]; norm_num
      · have hzero : ∀ (c : Fin 5), (if i = c then (1 : ℝ) else 0) * (if j = c then 1 else 0) = 0 := by
          intro c; by_cases h1 : i = c
          · have h2 : j ≠ c := fun h => hij (h1.trans h.symm); simp [h2]
          · simp [h1]
        simp [hij, hzero]
    have hEB_eq : (-8 : ℝ) • EB + (2 : ℝ) • cfg0.Q - (2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) =
        ηu • outer (fun r => cfg0.Φ r 1) (fun r => cfg0.Φ r 1) +
        ηw • outer (fun r => cfg0.Φ r 4) (fun r => cfg0.Φ r 4) := by
      have hconj : F.mat * ((-8 : ℝ) • EA + (2 : ℝ) • cfg0.P - (2 : ℝ) • 1) * F.mat =
          (-8 : ℝ) • EB + (2 : ℝ) • cfg0.Q - (2 : ℝ) • 1 := by
        simp only [EB, hP_eq, hQ_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, F.sq]
      rw [← hconj, hEA_eq, hΦ0, hΦ3, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← hΦ1_outer, ← hΦ4_outer]
    have hPQ : reshetikhinD cfg0.P cfg0.Q = (-2 : ℝ) • cfg0.Q - (-2 : ℝ) • cfg0.P :=
      familyI_sufficiency cfg0.P cfg0.Q cfg0.hP_sq cfg0.hQ_sq
        (braid_of_cycle cfg0.P F.mat ((-1 : ℝ) ^ 4) (by norm_num) cfg0.hP_sq F.sq hcycle)
    have hrc' : reshetikhinD A B = EB - EA := hrc
    rw [← h12A, ← h12B, reshetikhinD_one_sub_two, hrc', hPQ, smul_sub]
    ext i j
    have hAij := congrFun (congrFun hEA_eq i) j
    have hBij := congrFun (congrFun hEB_eq i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hAij hBij ⊢
    linarith
  exact ⟨5, u₀ ⬝ᵥ (F.mat *ᵥ w₀), cfg0.cast hσ_eq hα hβ rfl, hc_ne, hli0, hres0⟩

/-! ## 5. Corollary 4: `perm_block5_sign_of_cycle` (Section 5.4, `5 ≤ n`) -/

set_option maxHeartbeats 400000 in
theorem perm_block5_sign_of_cycle (n : ℕ) (hn5 : 5 ≤ n)
    (F : SymmInvolution 6) (hF : F.mat = Matrix.of (recouplingF n 5))
    (hcycle : parityDiag 5 * (F.mat * parityDiag 5 * F.mat) * parityDiag 5 = ((-1 : ℝ) ^ 5) • F.mat)
    (a e : Fin (n + 1) → ℝ)
    (hrc : BlockRC F.mat (fun i : Fin 6 => a ⟨i.val, by omega⟩)
                         (fun i : Fin 6 => e ⟨i.val, by omega⟩))
    (ha0 : a ⟨0, by omega⟩ = 0) (ha2 : a ⟨2, by omega⟩ = 0) (ha4 : a ⟨4, by omega⟩ = 0)
    (he0 : e ⟨0, by omega⟩ = 0) (he2 : e ⟨2, by omega⟩ = 0) (he4 : e ⟨4, by omega⟩ = 0) :
    ∃ (d : ℕ) (U V : Matrix (Fin d) (Fin 3) ℝ) (s : Fin 3 → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ s ⬝ᵥ s = 1 ∧
      s 0 ^ 2 = block5P1 n ∧ s 1 ^ 2 = block5P3 n ∧ s 2 ^ 2 = block5P5 n ∧
      Uᵀ * V = -(1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (3 / 2 : ℝ) • outer s s ∧
      reshetikhinD (U * diagonal ![a ⟨1, by omega⟩, a ⟨3, by omega⟩, a ⟨5, by omega⟩] * Uᵀ)
                   (V * diagonal ![a ⟨1, by omega⟩, a ⟨3, by omega⟩, a ⟨5, by omega⟩] * Vᵀ) =
      V * diagonal ![e ⟨1, by omega⟩, e ⟨3, by omega⟩, e ⟨5, by omega⟩] * Vᵀ -
      U * diagonal ![e ⟨1, by omega⟩, e ⟨3, by omega⟩, e ⟨5, by omega⟩] * Uᵀ := by
  let U : Matrix (Fin 6) (Fin 3) ℝ := Matrix.of fun r j => if r.val = 2 * j.val + 1 then 1 else 0
  let V : Matrix (Fin 6) (Fin 3) ℝ := F.mat * U
  have hUU : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_six]
  have hVV : Vᵀ * V = 1 := by
    calc Vᵀ * V = Uᵀ * (F.mat * F.mat) * U := by simp only [V, transpose_mul, F.symm, Matrix.mul_assoc]
      _ = 1 := by rw [F.sq, Matrix.mul_one, hUU]
  -- Algebraic identity from P Q P = -F: M := Uᵀ * V = Uᵀ * F * U satisfies 2 M² - M - 1 = 0!
  let M : Matrix (Fin 3) (Fin 3) ℝ := Uᵀ * V
  have hM_symm : Mᵀ = M := by
    simp only [M, V, transpose_mul, transpose_transpose, F.symm, Matrix.mul_assoc]
  have hP_eq : parityDiag 5 = 1 - (2 : ℝ) • (U * Uᵀ) := by
    ext i j
    simp only [parityDiag, U, Matrix.sub_apply, Matrix.smul_apply, one_apply, diagonal_apply,
      mul_apply, transpose_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.reduceFinMk, Fin.val_mk, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.mk.injEq] <;> norm_num
  have hPU : parityDiag 5 * U = -U := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [parityDiag, U, mul_apply, Fin.sum_univ_six] <;> norm_num
  have hU_P : Uᵀ * parityDiag 5 = -Uᵀ := by
    have h := congrArg Matrix.transpose hPU
    simpa [transpose_mul, parityDiag_symm] using h
  have hM_quad : (2 : ℝ) • (M * M) - M - 1 = 0 := by
    have h1 := congrArg (fun X => Uᵀ * X * U) hcycle
    have hL : Uᵀ * (parityDiag 5 * (F.mat * parityDiag 5 * F.mat) * parityDiag 5) * U =
        1 - (2 : ℝ) • (M * M) := by
      calc Uᵀ * (parityDiag 5 * (F.mat * parityDiag 5 * F.mat) * parityDiag 5) * U
          = (Uᵀ * parityDiag 5) * (F.mat * parityDiag 5 * F.mat) * (parityDiag 5 * U) := by
              simp only [Matrix.mul_assoc]
        _ = (-Uᵀ) * (F.mat * parityDiag 5 * F.mat) * (-U) := by rw [hU_P, hPU]
        _ = Uᵀ * (F.mat * (1 - (2 : ℝ) • (U * Uᵀ)) * F.mat) * U := by
              rw [hP_eq]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        _ = Uᵀ * (F.mat * F.mat) * U - (2 : ℝ) • ((Uᵀ * (F.mat * U)) * (Uᵀ * (F.mat * U))) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
                Matrix.smul_mul, Matrix.mul_assoc]
        _ = 1 - (2 : ℝ) • (M * M) := by rw [F.sq, Matrix.mul_one, hUU]
    have hR : Uᵀ * (((-1 : ℝ) ^ 5) • F.mat) * U = -M := by
      rw [show (-1 : ℝ) ^ 5 = -1 by norm_num, Matrix.mul_smul, Matrix.smul_mul, neg_one_smul]
      simp only [M, V, Matrix.mul_assoc]
    rw [hL, hR] at h1
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
    linarith
  -- Let N = (2/3) • (M + (1/2) • 1). Then Nᵀ = N and N * N = N (orthogonal rank-1 projector)!
  let N : Matrix (Fin 3) (Fin 3) ℝ := (2 / 3 : ℝ) • (M + (1 / 2 : ℝ) • 1)
  have hN_symm : Nᵀ = N := by simp [N, hM_symm]
  have hN_sq : N * N = N := by
    have hM2 : M * M = (1 / 2 : ℝ) • M + (1 / 2 : ℝ) • 1 := by
      ext i j; have := congrFun (congrFun hM_quad i) j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul] at this ⊢
      linarith
    dsimp only [N]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, hM2, smul_add]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  -- Compute the diagonal entries of N from Racah.lean + block5_weights_from_racah!
  have hM_diag : M 0 0 = recouplingF n 5 ⟨1, by omega⟩ ⟨1, by omega⟩ ∧
      M 1 1 = recouplingF n 5 ⟨3, by omega⟩ ⟨3, by omega⟩ ∧
      M 2 2 = recouplingF n 5 ⟨5, by omega⟩ ⟨5, by omega⟩ := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [M, V, U, hF, mul_apply, Fin.sum_univ_six]
  have hbw := block5_weights_from_racah n hn5
  have hN00 : N 0 0 = block5P1 n := by
    simp only [N, Matrix.smul_apply, Matrix.add_apply, one_apply_eq, smul_eq_mul, hM_diag.1]
    linarith [hbw.1]
  have hN11 : N 1 1 = block5P3 n := by
    simp only [N, Matrix.smul_apply, Matrix.add_apply, one_apply_eq, smul_eq_mul, hM_diag.2.1]
    linarith [hbw.2.1]
  have hN22 : N 2 2 = block5P5 n := by
    simp only [N, Matrix.smul_apply, Matrix.add_apply, one_apply_eq, smul_eq_mul, hM_diag.2.2]
    linarith [hbw.2.2]
  -- Also N 0 0 + N 1 1 + N 2 2 = 1 and N 0 0 > 0!
  have hN_tr : N 0 0 + N 1 1 + N 2 2 = 1 := by
    rw [hN00, hN11, hN22]
    have h5 : (5 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn5
    have hp1 : 0 < 2 * (n : ℝ) - 7 := by linarith
    have hp2 : 0 < 2 * (n : ℝ) - 5 := by linarith
    have hp3 : 0 < 2 * (n : ℝ) - 3 := by linarith
    set D : ℝ := 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3)
    have hD : D ≠ 0 := by positivity
    apply mul_right_cancel₀ hD
    have hd1 : 4 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) ≠ 0 := by positivity
    have hd2 : 6 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 3) ≠ 0 := by positivity
    have hd3 : 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) ≠ 0 := by positivity
    have h1 : block5P1 n * D = 3 * (2 * (n : ℝ) - 7) * (3 * (n : ℝ) - 8) * (3 * (n : ℝ) - 5) := by
      dsimp only [block5P1, D]
      rw [show 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) =
            (4 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3)) * (3 * (2 * (n : ℝ) - 7)) by ring,
          ← mul_assoc, div_mul_cancel₀ _ hd1]; ring
    have h2 : block5P3 n * D = 2 * (2 * (n : ℝ) - 5) * (n : ℝ) * (3 * (n : ℝ) - 8) := by
      dsimp only [block5P3, D]
      rw [show 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) =
            (6 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 3)) * (2 * (2 * (n : ℝ) - 5)) by ring,
          ← mul_assoc, div_mul_cancel₀ _ hd2]; ring
    have h3 : block5P5 n * D = (2 * (n : ℝ) - 3) * 5 * ((n : ℝ) - 4) * (3 * (n : ℝ) - 7) := by
      dsimp only [block5P5, D]
      rw [show 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) =
            (12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5)) * (2 * (n : ℝ) - 3) by ring,
          ← mul_assoc, div_mul_cancel₀ _ hd3]; ring
    rw [add_mul, add_mul, h1, h2, h3, one_mul]
    dsimp only [D]; ring
  have hN00_pos : 0 < N 0 0 := by
    rw [hN00]; dsimp only [block5P1]
    have h5 : (5 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn5
    have : 0 < 3 * (n : ℝ) - 8 := by linarith
    have : 0 < 3 * (n : ℝ) - 5 := by linarith
    have : 0 < 2 * (n : ℝ) - 5 := by linarith
    have : 0 < 2 * (n : ℝ) - 3 := by linarith
    positivity
  -- For ANY 3×3 symmetric idempotent N with tr(N) = 1 and N 0 0 > 0, N = outer s s where s i = N i 0 / √(N 0 0)!
  -- Proof: N * N = N & Nᵀ = N implies ∑_k (N i k)² = N i i, so ∑_{i,k} (N i k)² = tr(N) = 1!
  -- Now let s i = N i 0 / √(N 0 0); then s ⬝ᵥ s = (N² 0 0) / N 0 0 = 1, and (N - outer s s) is
  -- symmetric idempotent with trace 1 - 1 = 0, hence Frobenius norm² = tr = 0, so N = outer s s!
  let s : Fin 3 → ℝ := fun i => N i 0 / Real.sqrt (N 0 0)
  have hs_norm : s ⬝ᵥ s = 1 := by
    have h00 : (N * N) 0 0 = N 0 0 := congrFun (congrFun hN_sq 0) 0
    have hdot : ∑ i : Fin 3, N i 0 ^ 2 = N 0 0 := by
      rw [← h00, mul_apply]
      apply Finset.sum_congr rfl; intro i _
      have hi := congrFun (congrFun hN_symm 0) i
      simp only [transpose_apply] at hi
      rw [← hi, sq]
    calc s ⬝ᵥ s = ∑ i : Fin 3, (N i 0 ^ 2) / N 0 0 := by
          simp only [dotProduct, s]
          apply Finset.sum_congr rfl; intro i _
          rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt (le_of_lt hN00_pos)]
      _ = (∑ i : Fin 3, N i 0 ^ 2) / N 0 0 := by rw [← Finset.sum_div]
      _ = 1 := by rw [hdot, div_self (ne_of_gt hN00_pos)]
  have hNs : N *ᵥ s = s := by
    ext i
    have hi0 : (N * N) i 0 = N i 0 := congrFun (congrFun hN_sq i) 0
    calc (N *ᵥ s) i = ∑ j : Fin 3, (N i j * N j 0) / Real.sqrt (N 0 0) := by
          simp only [mulVec, dotProduct, s, mul_div_assoc]
      _ = (∑ j : Fin 3, N i j * N j 0) / Real.sqrt (N 0 0) := by rw [← Finset.sum_div]
      _ = (N * N) i 0 / Real.sqrt (N 0 0) := by rw [← mul_apply]
      _ = s i := by rw [hi0]
  have hN_outer : N = outer s s := by
    let D : Matrix (Fin 3) (Fin 3) ℝ := N - outer s s
    have hD_symm : Dᵀ = D := by
      simp only [D, transpose_sub, hN_symm]; congr 1
      ext i j; simp [outer, mul_comm]
    have hD_sq : D * D = D := by
      have hNO : N * outer s s = outer s s := by
        ext i j; simp only [mul_apply, outer, Matrix.of_apply]
        have hi := congrFun hNs i
        simp only [mulVec, dotProduct] at hi
        rw [← hi, Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
      have hON : outer s s * N = outer s s := by
        have h := congrArg Matrix.transpose hNO
        have hoT : (outer s s)ᵀ = outer s s := by ext i j; simp [outer, mul_comm]
        simpa [transpose_mul, hN_symm, hoT] using h
      have hOO : outer s s * outer s s = outer s s := by
        ext i j; simp only [mul_apply, outer, Matrix.of_apply]
        calc ∑ k : Fin 3, s i * s k * (s k * s j)
            = s i * (s ⬝ᵥ s) * s j := by
                simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
          _ = s i * s j := by rw [hs_norm, mul_one]
      dsimp only [D]
      simp only [Matrix.sub_mul, Matrix.mul_sub, hN_sq, hNO, hON, hOO]
      abel
    have hD_frob : ∑ i : Fin 3, ∑ j : Fin 3, (D i j) ^ 2 = 0 := by
      have htr : ∑ i : Fin 3, D i i = 0 := by
        simp only [D, Matrix.sub_apply, outer, Matrix.of_apply, Finset.sum_sub_distrib]
        have h1 : ∑ i : Fin 3, N i i = 1 := by simpa [Fin.sum_univ_three] using hN_tr
        have h2 : ∑ i : Fin 3, s i * s i = 1 := hs_norm
        linarith
      have hsq : ∀ i : Fin 3, ∑ j : Fin 3, (D i j) ^ 2 = D i i := by
        intro i
        have hi := congrFun (congrFun hD_sq i) i
        rw [← hi, mul_apply]
        apply Finset.sum_congr rfl; intro j _
        have hj := congrFun (congrFun hD_symm j) i
        simp only [transpose_apply] at hj
        rw [hj, sq]
      simp_rw [hsq]; exact htr
    have hD0 : D = 0 := by
      ext i j
      have hle : (D i j) ^ 2 ≤ ∑ i' : Fin 3, ∑ j' : Fin 3, (D i' j') ^ 2 := by
        have h1 : (D i j) ^ 2 ≤ ∑ j' : Fin 3, (D i j') ^ 2 :=
          Finset.single_le_sum (fun j' _ => sq_nonneg _) (Finset.mem_univ j)
        have h2 : (∑ j' : Fin 3, (D i j') ^ 2) ≤ ∑ i' : Fin 3, ∑ j' : Fin 3, (D i' j') ^ 2 :=
          Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _) (Finset.mem_univ i)
        linarith
      have hsq0 : (D i j) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    exact sub_eq_zero.mp hD0
  have hM_eq : Uᵀ * V = -(1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (3 / 2 : ℝ) • outer s s := by
    change M = _
    rw [← hN_outer]
    dsimp only [N]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hs0 : s 0 ^ 2 = block5P1 n := by
    have := congrFun (congrFun hN_outer 0) 0; simp only [outer, Matrix.of_apply, ← sq] at this; rw [← this, hN00]
  have hs1 : s 1 ^ 2 = block5P3 n := by
    have := congrFun (congrFun hN_outer 1) 1; simp only [outer, Matrix.of_apply, ← sq] at this; rw [← this, hN11]
  have hs2 : s 2 ^ 2 = block5P5 n := by
    have := congrFun (congrFun hN_outer 2) 2; simp only [outer, Matrix.of_apply, ← sq] at this; rw [← this, hN22]
  -- Match diagonal matrices with U * diag * Uᵀ and V * diag * Vᵀ!
  have hdiag_U : ∀ (f : Fin (n + 1) → ℝ), f ⟨0, by omega⟩ = 0 → f ⟨2, by omega⟩ = 0 → f ⟨4, by omega⟩ = 0 →
      diagonal (fun i : Fin 6 => f ⟨i.val, by omega⟩) =
      U * diagonal ![f ⟨1, by omega⟩, f ⟨3, by omega⟩, f ⟨5, by omega⟩] * Uᵀ := by
    intro f hf0 hf2 hf4
    rw [Matrix.mul_assoc]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [mul_apply, Matrix.diagonal_mul, U, transpose_apply, diagonal_apply, Matrix.of_apply,
        Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two]
      have hf0' : f 0 = 0 := hf0
      fin_cases i
      · simp only [Fin.zero_eta, Fin.val_mk, Fin.isValue]; rw [hf0']; norm_num
      · simp only [Fin.mk_one, Fin.val_mk, Fin.isValue]; norm_num
      · simp only [Fin.reduceFinMk, Fin.val_mk, Fin.isValue]; rw [hf2]; norm_num
      · simp only [Fin.reduceFinMk, Fin.val_mk, Fin.isValue]; norm_num
      · simp only [Fin.reduceFinMk, Fin.val_mk, Fin.isValue]; rw [hf4]; norm_num
      · simp only [Fin.reduceFinMk, Fin.val_mk, Fin.isValue]; norm_num
    · rw [diagonal_apply_ne _ hij]; symm
      rw [mul_apply]
      apply Finset.sum_eq_zero; intro k _
      rw [Matrix.diagonal_mul, transpose_apply]
      simp only [U, Matrix.of_apply]
      by_cases h1 : i.val = 2 * k.val + 1
      · have h2 : j.val ≠ 2 * k.val + 1 := fun h => hij (Fin.ext (h1.trans h.symm))
        simp [h2]
      · simp [h1]
  have hA_eq := hdiag_U a ha0 ha2 ha4
  have hE_eq := hdiag_U e he0 he2 he4
  have hB_eq : F.mat * diagonal (fun i : Fin 6 => a ⟨i.val, by omega⟩) * F.mat =
      V * diagonal ![a ⟨1, by omega⟩, a ⟨3, by omega⟩, a ⟨5, by omega⟩] * Vᵀ := by
    rw [hA_eq]; simp only [V, transpose_mul, F.symm, Matrix.mul_assoc]
  have hEB_eq : F.mat * diagonal (fun i : Fin 6 => e ⟨i.val, by omega⟩) * F.mat =
      V * diagonal ![e ⟨1, by omega⟩, e ⟨3, by omega⟩, e ⟨5, by omega⟩] * Vᵀ := by
    rw [hE_eq]; simp only [V, transpose_mul, F.symm, Matrix.mul_assoc]
  refine ⟨6, U, V, s, hUU, hVV, hs_norm, hs0, hs1, hs2, hM_eq, ?_⟩
  have hrc' : reshetikhinD (diagonal (fun i : Fin 6 => a ⟨i.val, by omega⟩))
      (F.mat * diagonal (fun i : Fin 6 => a ⟨i.val, by omega⟩) * F.mat) =
      F.mat * diagonal (fun i : Fin 6 => e ⟨i.val, by omega⟩) * F.mat -
      diagonal (fun i : Fin 6 => e ⟨i.val, by omega⟩) := hrc
  rw [← hA_eq, ← hB_eq, ← hE_eq, ← hEB_eq]; exact hrc'

/-! ## 6. Corollary 5: `perm_n6_block6_of_cycle` (Section 5.5, `n = 6`) -/

theorem perm_n6_block6_of_cycle (n : ℕ) (hn6 : n = 6)
    (F : SymmInvolution 7) (hF : F.mat = Matrix.of (recouplingF n 6))
    (hcycle : parityDiag 6 * (F.mat * parityDiag 6 * F.mat) * parityDiag 6 = ((-1 : ℝ) ^ 6) • F.mat)
    (a e : Fin (n + 1) → ℝ)
    (hrc : BlockRC F.mat (fun i : Fin 7 => a ⟨i.val, by omega⟩)
                         (fun i : Fin 7 => e ⟨i.val, by omega⟩))
    (ha0 : a ⟨0, by omega⟩ = 0) (ha1 : a ⟨1, by omega⟩ = 1) (ha2 : a ⟨2, by omega⟩ = 0)
    (ha3 : a ⟨3, by omega⟩ = 1 / 4) (ha4 : a ⟨4, by omega⟩ = 0) (ha5 : a ⟨5, by omega⟩ = 1)
    (he0 : e ⟨0, by omega⟩ = 0) (he1 : e ⟨1, by omega⟩ = -1 / 2) (he2 : e ⟨2, by omega⟩ = 0)
    (he3 : e ⟨3, by omega⟩ = -(1 / 4) ^ 3 / 2) (he4 : e ⟨4, by omega⟩ = 0) (he5 : e ⟨5, by omega⟩ = -1 / 2) :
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
            outer (fun r => cfg.Φ r 3) (fun r => cfg.Φ r 3)) := by
  subst hn6
  intro y ηw
  let u₀ : Fin 7 → ℝ := fun i => if i = ⟨3, by omega⟩ then 1 else 0
  let w₀ : Fin 7 → ℝ := fun i => if i = ⟨6, by omega⟩ then 1 else 0
  have hu0_norm : u₀ ⬝ᵥ u₀ = 1 := by simp [u₀, dotProduct]
  have hw0_norm : w₀ ⬝ᵥ w₀ = 1 := by simp [w₀, dotProduct]
  have huw : u₀ ⬝ᵥ w₀ = 0 := by simp [u₀, w₀, dotProduct, Fin.sum_univ_seven]
  have hσ_eq : -((-1 : ℝ) ^ 6) = (-1 : ℝ) := by norm_num
  have hPu0 : parityDiag 6 *ᵥ u₀ = (-((-1 : ℝ) ^ 6)) • u₀ := by
    have h := parityDiag_mulVec_single 6 ⟨3, by omega⟩
    simpa [u₀, show (-1 : ℝ) ^ 3 = -((-1 : ℝ) ^ 6) by norm_num] using h
  have hPw0 : parityDiag 6 *ᵥ w₀ = ((-1 : ℝ) ^ 6) • w₀ := by
    simpa [w₀] using parityDiag_mulVec_single 6 ⟨6, by omega⟩
  let cfg0 := buildOrbitConfig_neg 6 F hcycle u₀ w₀ hu0_norm hw0_norm huw hPu0 hPw0
  have hα : -(u₀ ⬝ᵥ (F.mat *ᵥ u₀)) = 1 / 2 := by
    have hval : u₀ ⬝ᵥ (F.mat *ᵥ u₀) = recouplingF 6 6 ⟨3, by omega⟩ ⟨3, by omega⟩ := by
      simp [u₀, dotProduct, mulVec, hF, Fin.sum_univ_seven]
    rw [hval, recouplingF_6_3]; ring
  have hβ : w₀ ⬝ᵥ (F.mat *ᵥ w₀) = 1 / 7 := by
    have hval : w₀ ⬝ᵥ (F.mat *ᵥ w₀) = recouplingF 6 6 ⟨6, by omega⟩ ⟨6, by omega⟩ := by
      simp [w₀, dotProduct, mulVec, hF, Fin.sum_univ_seven]
    rw [hval, recouplingF_6_6]
  have hc_sq : (u₀ ⬝ᵥ (F.mat *ᵥ w₀)) ^ 2 = 1 / 7 := by
    have hval : u₀ ⬝ᵥ (F.mat *ᵥ w₀) = recouplingF 6 6 ⟨3, by omega⟩ ⟨6, by omega⟩ := by
      simp [u₀, w₀, dotProduct, mulVec, hF, Fin.sum_univ_seven]
    rw [hval]; exact recouplingF_6_36_sq
  have hres0 :
      reshetikhinD (cfg0.P + cfg0.Φ * orbitU (3 / 2) y * cfg0.Φᵀ)
                   (cfg0.Q + cfg0.Φ * orbitV (3 / 2) y * cfg0.Φᵀ) -
      reshetikhinD cfg0.P cfg0.Q =
      (-63 / 16 : ℝ) • (outer (fun r => cfg0.Φ r 1) (fun r => cfg0.Φ r 1) -
                        outer (fun r => cfg0.Φ r 0) (fun r => cfg0.Φ r 0)) +
      ηw • (outer (fun r => cfg0.Φ r 4) (fun r => cfg0.Φ r 4) -
            outer (fun r => cfg0.Φ r 3) (fun r => cfg0.Φ r 3)) := by
    let A : Matrix (Fin 7) (Fin 7) ℝ := diagonal (fun i : Fin 7 => a i)
    let B : Matrix (Fin 7) (Fin 7) ℝ := F.mat * A * F.mat
    let EA : Matrix (Fin 7) (Fin 7) ℝ := diagonal (fun i : Fin 7 => e i)
    let EB : Matrix (Fin 7) (Fin 7) ℝ := F.mat * EA * F.mat
    have hP_eq : cfg0.P = parityDiag 6 := rfl
    have hQ_eq : cfg0.Q = F.mat * parityDiag 6 * F.mat := rfl
    have hΦ0 : (fun r => cfg0.Φ r 0) = u₀ := rfl
    have hΦ3 : (fun r => cfg0.Φ r 3) = w₀ := rfl
    have hΦ1_outer : outer (fun r => cfg0.Φ r 1) (fun r => cfg0.Φ r 1) = F.mat * outer u₀ u₀ * F.mat := by
      have h1 : (fun r => cfg0.Φ r 1) = -(F.mat *ᵥ u₀) := by ext r; change ((-F.mat) *ᵥ u₀) r = _; rw [neg_mulVec, Pi.neg_apply]
      rw [h1, conj_outer_symm F.mat F.symm u₀]; ext r s; simp [outer]
    have hΦ4_outer : outer (fun r => cfg0.Φ r 4) (fun r => cfg0.Φ r 4) = F.mat * outer w₀ w₀ * F.mat := by
      have h4 : (fun r => cfg0.Φ r 4) = F.mat *ᵥ w₀ := by ext r; change (-((-F.mat) *ᵥ w₀)) r = _; rw [neg_mulVec, neg_neg]
      rw [h4, conj_outer_symm F.mat F.symm w₀]
    have h12A : 1 - (2 : ℝ) • A = cfg0.P + cfg0.Φ * orbitU (3 / 2) y * cfg0.Φᵀ := by
      rw [phi_orbitU_phiT, hP_eq, hΦ0, hΦ3]
      ext i j
      simp only [A, parityDiag, outer, u₀, w₀, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        one_apply, diagonal_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        have ha0' : a 0 = 0 := ha0
        have ha1' : a 1 = 1 := ha1
        have ha2' : a 2 = 0 := ha2
        have ha3' : a 3 = 1 / 4 := ha3
        have ha4' : a 4 = 0 := ha4
        have ha5' : a 5 = 1 := ha5
        fin_cases i <;> simp [ha0', ha1', ha2', ha3', ha4', ha5', y] <;> norm_num <;> ring
      · have hzero : ∀ (c : Fin 7), (if i = c then (1 : ℝ) else 0) * (if j = c then 1 else 0) = 0 := by
          intro c; by_cases h1 : i = c
          · have h2 : j ≠ c := fun h => hij (h1.trans h.symm); simp [h2]
          · simp [h1]
        simp [hij, hzero]
    have h12B : 1 - (2 : ℝ) • B = cfg0.Q + cfg0.Φ * orbitV (3 / 2) y * cfg0.Φᵀ := by
      have hconj : F.mat * (1 - (2 : ℝ) • A) * F.mat = 1 - (2 : ℝ) • B := by
        simp only [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, F.sq]
      rw [← hconj, h12A, phi_orbitU_phiT, phi_orbitV_phiT, hP_eq, hQ_eq, hΦ0, hΦ3,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← hΦ1_outer, ← hΦ4_outer]
    have hEA_eq : (-8 : ℝ) • EA + (2 : ℝ) • cfg0.P - (2 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) =
        (-63 / 16 : ℝ) • outer (fun r => cfg0.Φ r 0) (fun r => cfg0.Φ r 0) +
        ηw • outer (fun r => cfg0.Φ r 3) (fun r => cfg0.Φ r 3) := by
      rw [hP_eq, hΦ0, hΦ3]
      ext i j
      simp only [EA, parityDiag, outer, u₀, w₀, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        one_apply, diagonal_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        have he0' : e 0 = 0 := he0
        have he1' : e 1 = -1 / 2 := he1
        have he2' : e 2 = 0 := he2
        have he3' : e 3 = -(1 / 4) ^ 3 / 2 := he3
        have he4' : e 4 = 0 := he4
        have he5' : e 5 = -1 / 2 := he5
        fin_cases i <;> simp [he0', he1', he2', he3', he4', he5', ηw] <;> norm_num <;> ring
      · have hzero : ∀ (c : Fin 7), (if i = c then (1 : ℝ) else 0) * (if j = c then 1 else 0) = 0 := by
          intro c; by_cases h1 : i = c
          · have h2 : j ≠ c := fun h => hij (h1.trans h.symm); simp [h2]
          · simp [h1]
        simp [hij, hzero]
    have hEB_eq : (-8 : ℝ) • EB + (2 : ℝ) • cfg0.Q - (2 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) =
        (-63 / 16 : ℝ) • outer (fun r => cfg0.Φ r 1) (fun r => cfg0.Φ r 1) +
        ηw • outer (fun r => cfg0.Φ r 4) (fun r => cfg0.Φ r 4) := by
      have hconj : F.mat * ((-8 : ℝ) • EA + (2 : ℝ) • cfg0.P - (2 : ℝ) • 1) * F.mat =
          (-8 : ℝ) • EB + (2 : ℝ) • cfg0.Q - (2 : ℝ) • 1 := by
        simp only [EB, hP_eq, hQ_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, F.sq]
      rw [← hconj, hEA_eq, hΦ0, hΦ3, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← hΦ1_outer, ← hΦ4_outer]
    have hPQ : reshetikhinD cfg0.P cfg0.Q = (-2 : ℝ) • cfg0.Q - (-2 : ℝ) • cfg0.P :=
      familyI_sufficiency cfg0.P cfg0.Q cfg0.hP_sq cfg0.hQ_sq
        (braid_of_cycle cfg0.P F.mat ((-1 : ℝ) ^ 6) (by norm_num) cfg0.hP_sq F.sq hcycle)
    have hrc' : reshetikhinD A B = EB - EA := hrc
    rw [← h12A, ← h12B, reshetikhinD_one_sub_two, hrc', hPQ, smul_sub]
    ext i j
    have hAij := congrFun (congrFun hEA_eq i) j
    have hBij := congrFun (congrFun hEB_eq i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hAij hBij ⊢
    linarith
  exact ⟨7, u₀ ⬝ᵥ (F.mat *ᵥ w₀), cfg0.cast hσ_eq hα hβ rfl, hc_sq, hres0⟩

end AllSpin
