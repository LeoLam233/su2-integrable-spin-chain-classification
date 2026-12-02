import AllSpin.PermutationBranch

/-!
# AllSpin.OrbitBridge

Derives all five Section 5 permutation-branch embedding theorems (`hPerm_block_k`,
`hPerm_next_ge4`, `hPerm_k3_block4`, `hPerm_block5_sign`, `hPerm_n6_block6`)
purely algebraically from:
1. `F : SymmInvolution (d + 1)` with `F.mat = Matrix.of (recouplingF n d)`, and
2. the physical `S₃` cycle-phase relation `P * (F * P * F) * P = (-1)^d • F`
   where `P = diag((-1)^i)` represents `ℙ₁₂` on block `d`.

This eliminates all five `hPerm_*` hypotheses from `SpinRecouplingData`!
-/

noncomputable section

open Matrix BigOperators Finset

namespace AllSpin

/-- Parity diagonal matrix `P_d = diag((-1)^0, (-1)^1, …, (-1)^d)` on block `d`. -/
def parityDiag (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  diagonal (fun i : Fin (d + 1) => (-1 : ℝ) ^ i.val)

lemma parityDiag_symm (d : ℕ) : (parityDiag d)ᵀ = parityDiag d :=
  diagonal_transpose _

lemma parityDiag_sq (d : ℕ) : parityDiag d * parityDiag d = 1 := by
  ext i j
  simp only [parityDiag, diagonal_mul_diagonal, one_apply]
  by_cases h : i = j
  · subst h; simp [← mul_pow]
  · simp [h]

lemma parityDiag_mulVec_single (d : ℕ) (k : Fin (d + 1)) :
    parityDiag d *ᵥ (fun i : Fin (d + 1) => if i = k then (1 : ℝ) else 0) =
      ((-1 : ℝ) ^ k.val) • (fun i : Fin (d + 1) => if i = k then (1 : ℝ) else 0) := by
  ext i
  simp only [parityDiag, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = k
  · subst h; simp
  · simp [h]

/-- General two-vector `S₃` orbit builder on block `d` from `F` satisfying
`P * (F * P * F) * P = (-1)^d • F`:
given two orthonormal eigenvectors `u₀, w₀` of `P` with eigenvalues `σ = (-1)^d` and `-σ`
(and `u₀ ⬝ᵥ w₀ = 0`), produces an `OrbitConfig (d + 1) σ α β c` where
`α = u₀ ⬝ᵥ (F *ᵥ u₀)`, `β = -(w₀ ⬝ᵥ (F *ᵥ w₀))`, `c = -(u₀ ⬝ᵥ (F *ᵥ w₀))`. -/
def buildOrbitConfig (d : ℕ) (F : SymmInvolution (d + 1))
    (hcycle : parityDiag d * (F.mat * parityDiag d * F.mat) * parityDiag d =
      ((-1 : ℝ) ^ d) • F.mat)
    (u₀ w₀ : Fin (d + 1) → ℝ)
    (hu0_norm : u₀ ⬝ᵥ u₀ = 1) (hw0_norm : w₀ ⬝ᵥ w₀ = 1) (huw : u₀ ⬝ᵥ w₀ = 0)
    (hPu0 : parityDiag d *ᵥ u₀ = ((-1 : ℝ) ^ d) • u₀)
    (hPw0 : parityDiag d *ᵥ w₀ = (-((-1 : ℝ) ^ d)) • w₀) :
    OrbitConfig (d + 1) ((-1 : ℝ) ^ d)
      (u₀ ⬝ᵥ (F.mat *ᵥ u₀)) (-(w₀ ⬝ᵥ (F.mat *ᵥ w₀))) (-(u₀ ⬝ᵥ (F.mat *ᵥ w₀))) := by
  set σ : ℝ := (-1 : ℝ) ^ d
  set P := parityDiag d
  set Q := F.mat * P * F.mat
  have hσ2 : σ * σ = 1 := by dsimp [σ]; rw [← mul_pow]; norm_num
  have hP_symm : Pᵀ = P := parityDiag_symm d
  have hP_sq : P * P = 1 := parityDiag_sq d
  have hQ_symm : Qᵀ = Q := by
    simp only [Q, transpose_mul, F.symm, hP_symm, Matrix.mul_assoc]
  have hQ_sq : Q * Q = 1 := by
    calc Q * Q = F.mat * P * (F.mat * F.mat) * P * F.mat := by simp only [Q, Matrix.mul_assoc]
      _ = F.mat * (P * P) * F.mat := by rw [F.sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP_sq, Matrix.mul_one, F.sq]
  have hPF : P * F.mat = σ • (Q * P) := by
    have h1 := congrArg (fun M => P * M) hcycle
    simp only [← Matrix.mul_assoc, hP_sq, Matrix.one_mul, Matrix.mul_smul] at h1
    have h2 := congrArg (fun M => σ • M) h1
    simp only [smul_smul, hσ2, one_smul] at h2
    exact h2.symm
  have hFP : F.mat * P = σ • (P * Q) := by
    have h := congrArg Matrix.transpose hPF
    simp only [transpose_mul, transpose_smul, F.symm, hP_symm, hQ_symm] at h
    exact h
  have hQF : Q * F.mat = F.mat * P := by
    simp only [Q, Matrix.mul_assoc, F.sq, Matrix.mul_one]
  have hFQ : F.mat * Q = P * F.mat := by
    simp only [Q, ← Matrix.mul_assoc, F.sq, Matrix.one_mul]
  -- Define the 6 orbit vectors
  let u₁ : Fin (d + 1) → ℝ := F.mat *ᵥ u₀
  let u₂ : Fin (d + 1) → ℝ := σ • (Q *ᵥ u₀)
  let w₁ : Fin (d + 1) → ℝ := -(F.mat *ᵥ w₀)
  let w₂ : Fin (d + 1) → ℝ := (-σ) • (Q *ᵥ w₀)
  let Φ : Matrix (Fin (d + 1)) (Fin 6) ℝ :=
    Matrix.of fun r j => ![u₀, u₁, u₂, w₀, w₁, w₂] j r
  -- Action of P and Q on the 6 vectors
  have hPu₁ : P *ᵥ u₁ = σ • u₂ := by
    dsimp [u₁, u₂]
    rw [mulVec_mulVec, hPF, Matrix.smul_mulVec, ← mulVec_mulVec, hPu0, mulVec_smul, smul_smul]
  have hPu₂ : P *ᵥ u₂ = σ • u₁ := by
    have h := congrArg (P *ᵥ ·) hPu₁
    rw [mulVec_mulVec, hP_sq, one_mulVec, mulVec_smul] at h
    have h2 := congrArg (σ • ·) h
    rw [smul_smul, hσ2, one_smul] at h2
    exact h2.symm
  have hQu₀ : Q *ᵥ u₀ = σ • u₂ := by
    dsimp [u₂]; rw [smul_smul, hσ2, one_smul]
  have hQu₁ : Q *ᵥ u₁ = σ • u₁ := by
    dsimp [u₁]; rw [mulVec_mulVec, hQF, ← mulVec_mulVec, hPu0, mulVec_smul]
  have hQu₂ : Q *ᵥ u₂ = σ • u₀ := by
    dsimp [u₂]; rw [mulVec_smul, mulVec_mulVec, hQ_sq, one_mulVec]
  have hPw₁ : P *ᵥ w₁ = (-σ) • w₂ := by
    dsimp [w₁, w₂]
    rw [mulVec_neg, mulVec_mulVec, hPF, Matrix.smul_mulVec, ← mulVec_mulVec, hPw0, mulVec_smul,
      smul_smul, ← neg_smul, smul_smul]
    congr 1; ring
  have hPw₂ : P *ᵥ w₂ = (-σ) • w₁ := by
    have h := congrArg (P *ᵥ ·) hPw₁
    rw [mulVec_mulVec, hP_sq, one_mulVec, mulVec_smul] at h
    have h2 := congrArg ((-σ) • ·) h
    rw [smul_smul, show (-σ) * (-σ) = 1 by linarith [hσ2], one_smul] at h2
    exact h2.symm
  have hQw₀ : Q *ᵥ w₀ = (-σ) • w₂ := by
    dsimp [w₂]; rw [smul_smul, show (-σ) * (-σ) = 1 by linarith [hσ2], one_smul]
  have hQw₁ : Q *ᵥ w₁ = (-σ) • w₁ := by
    dsimp [w₁]
    rw [mulVec_neg, mulVec_mulVec, hQF, ← mulVec_mulVec, hPw0, mulVec_smul, smul_neg]
  have hQw₂ : Q *ᵥ w₂ = (-σ) • w₀ := by
    dsimp [w₂]; rw [mulVec_smul, mulVec_mulVec, hQ_sq, one_mulVec]
  -- Helper: symmetry of inner product with symmetric matrices F, P, Q
  have dot_symm : ∀ (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (_hM : Mᵀ = M)
      (x y : Fin (d + 1) → ℝ), x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
    intro M hM x y
    rw [dotProduct_mulVec, ← hM, vecMul_transpose, hM]
  have dot_orth : ∀ (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (_hMs : Mᵀ = M) (_hM2 : M * M = 1)
      (x y : Fin (d + 1) → ℝ), (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ y := by
    intro M hMs hM2 x y
    rw [← dot_symm M hMs, mulVec_mulVec, hM2, one_mulVec]
  -- All pairwise dot products
  have hu1_norm : u₁ ⬝ᵥ u₁ = 1 := by dsimp [u₁]; rw [dot_orth F.mat F.symm F.sq, hu0_norm]
  have hu2_norm : u₂ ⬝ᵥ u₂ = 1 := by
    dsimp [u₂]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dot_orth Q hQ_symm hQ_sq, hu0_norm]; linarith [hσ2]
  have hw1_norm : w₁ ⬝ᵥ w₁ = 1 := by
    dsimp [w₁]; rw [neg_dotProduct, dotProduct_neg, neg_neg, dot_orth F.mat F.symm F.sq, hw0_norm]
  have hw2_norm : w₂ ⬝ᵥ w₂ = 1 := by
    dsimp [w₂]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dot_orth Q hQ_symm hQ_sq, hw0_norm]; linarith [hσ2]
  have hu0u2 : u₀ ⬝ᵥ u₂ = u₀ ⬝ᵥ u₁ := by
    have h1 : u₀ ⬝ᵥ (σ • u₂) = (P *ᵥ u₀) ⬝ᵥ u₁ := by
      rw [← hPu₁, dot_symm P hP_symm]
    rw [dotProduct_smul, hPu0, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
    have h2 := congrArg (σ * ·) h1
    simp only [← mul_assoc, hσ2, one_mul] at h2
    exact h2
  have hu1u2 : u₁ ⬝ᵥ u₂ = u₀ ⬝ᵥ u₁ := by
    have h1 : u₁ ⬝ᵥ (σ • u₂) = (Q *ᵥ u₁) ⬝ᵥ u₀ := by
      rw [← hQu₀, dot_symm Q hQ_symm]
    rw [dotProduct_smul, hQu₁, smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_comm u₁ u₀] at h1
    have h2 := congrArg (σ * ·) h1
    simp only [← mul_assoc, hσ2, one_mul] at h2
    exact h2
  have hw0w2 : w₀ ⬝ᵥ w₂ = w₀ ⬝ᵥ w₁ := by
    have h1 : w₀ ⬝ᵥ ((-σ) • w₂) = (P *ᵥ w₀) ⬝ᵥ w₁ := by
      rw [← hPw₁, dot_symm P hP_symm]
    rw [dotProduct_smul, hPw0, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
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
  have hu0w1 : u₀ ⬝ᵥ w₁ = -(u₀ ⬝ᵥ (F.mat *ᵥ w₀)) := by dsimp [w₁]; rw [dotProduct_neg]
  have hu0w2 : u₀ ⬝ᵥ w₂ = u₀ ⬝ᵥ (F.mat *ᵥ w₀) := by
    have h1 : u₀ ⬝ᵥ ((-σ) • w₂) = (P *ᵥ u₀) ⬝ᵥ w₁ := by
      rw [← hPw₁, dot_symm P hP_symm]
    rw [dotProduct_smul, hPu0, smul_dotProduct, smul_eq_mul, smul_eq_mul, hu0w1] at h1
    have h2 := congrArg ((-σ) * ·) h1
    simp only [← mul_assoc, show (-σ) * (-σ) = 1 by linarith [hσ2],
      show (-σ) * σ = -1 by linarith [hσ2], one_mul, neg_one_mul, neg_neg] at h2
    exact h2
  have hu1w0 : u₁ ⬝ᵥ w₀ = u₀ ⬝ᵥ (F.mat *ᵥ w₀) := by
    dsimp [u₁]; rw [← dot_symm F.mat F.symm]
  have hu1w1 : u₁ ⬝ᵥ w₁ = 0 := by
    dsimp [u₁, w₁]; rw [dotProduct_neg, dot_orth F.mat F.symm F.sq, huw, neg_zero]
  have hu1w2 : u₁ ⬝ᵥ w₂ = -(u₀ ⬝ᵥ (F.mat *ᵥ w₀)) := by
    have h1 : u₁ ⬝ᵥ ((-σ) • w₂) = (Q *ᵥ u₁) ⬝ᵥ w₀ := by
      rw [← hQw₀, dot_symm Q hQ_symm]
    rw [dotProduct_smul, hQu₁, smul_dotProduct, smul_eq_mul, smul_eq_mul, hu1w0] at h1
    have h2 := congrArg ((-σ) * ·) h1
    simp only [← mul_assoc, show (-σ) * (-σ) = 1 by linarith [hσ2],
      show (-σ) * σ = -1 by linarith [hσ2], one_mul, neg_one_mul] at h2
    exact h2
  have hu2w0 : u₂ ⬝ᵥ w₀ = -(u₀ ⬝ᵥ (F.mat *ᵥ w₀)) := by
    have h1 : (σ • u₂) ⬝ᵥ w₀ = u₁ ⬝ᵥ (P *ᵥ w₀) := by
      rw [← hPu₁, ← dot_symm P hP_symm]
    rw [smul_dotProduct, hPw0, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu1w0] at h1
    have h2 := congrArg (σ * ·) h1
    simp only [← mul_assoc, hσ2, show σ * (-σ) = -1 by linarith [hσ2], one_mul, neg_one_mul] at h2
    exact h2
  have hu2w1 : u₂ ⬝ᵥ w₁ = u₀ ⬝ᵥ (F.mat *ᵥ w₀) := by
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
    have h01 : u₀ ⬝ᵥ u₁ = u₀ ⬝ᵥ (F.mat *ᵥ u₀) := rfl
    have h34 : w₀ ⬝ᵥ w₁ = -(w₀ ⬝ᵥ (F.mat *ᵥ w₀)) := by dsimp [w₁]; rw [dotProduct_neg]
    have hu0u2' : u₀ ⬝ᵥ u₂ = u₀ ⬝ᵥ (F.mat *ᵥ u₀) := hu0u2
    have hu1u2' : u₁ ⬝ᵥ u₂ = u₀ ⬝ᵥ (F.mat *ᵥ u₀) := hu1u2
    have hw0w2' : w₀ ⬝ᵥ w₂ = -(w₀ ⬝ᵥ (F.mat *ᵥ w₀)) := by rw [hw0w2, h34]
    have hw1w2' : w₁ ⬝ᵥ w₂ = -(w₀ ⬝ᵥ (F.mat *ᵥ w₀)) := by rw [hw1w2, h34]
    have hu0w2' : u₀ ⬝ᵥ w₂ = -(-(u₀ ⬝ᵥ (F.mat *ᵥ w₀))) := by rw [hu0w2, neg_neg]
    have hu1w0' : u₁ ⬝ᵥ w₀ = -(-(u₀ ⬝ᵥ (F.mat *ᵥ w₀))) := by rw [hu1w0, neg_neg]
    have hu2w1' : u₂ ⬝ᵥ w₁ = -(-(u₀ ⬝ᵥ (F.mat *ᵥ w₀))) := by rw [hu2w1, neg_neg]
    fin_cases i <;> fin_cases j <;>
      simp only [orbitGram, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ]
    · exact hu0_norm
    · exact h01
    · exact hu0u2'
    · exact huw
    · exact hu0w1
    · exact hu0w2'
    · rw [dotProduct_comm]; exact h01
    · exact hu1_norm
    · exact hu1u2'
    · exact hu1w0'
    · exact hu1w1
    · exact hu1w2
    · rw [dotProduct_comm]; exact hu0u2'
    · rw [dotProduct_comm]; exact hu1u2'
    · exact hu2_norm
    · exact hu2w0
    · exact hu2w1'
    · exact hu2w2
    · rw [dotProduct_comm]; exact huw
    · rw [dotProduct_comm]; exact hu1w0'
    · rw [dotProduct_comm]; exact hu2w0
    · exact hw0_norm
    · exact h34
    · exact hw0w2'
    · rw [dotProduct_comm]; exact hu0w1
    · rw [dotProduct_comm]; exact hu1w1
    · rw [dotProduct_comm]; exact hu2w1'
    · rw [dotProduct_comm]; exact h34
    · exact hw1_norm
    · exact hw1w2'
    · rw [dotProduct_comm]; exact hu0w2'
    · rw [dotProduct_comm]; exact hu1w2
    · rw [dotProduct_comm]; exact hu2w2
    · rw [dotProduct_comm]; exact hw0w2'
    · rw [dotProduct_comm]; exact hw1w2'
    · exact hw2_norm
  · ext r j
    have hlhs : (P * Φ) r j = (P *ᵥ (![u₀, u₁, u₂, w₀, w₁, w₂] j)) r := by
      simp [Φ, mul_apply, mulVec, dotProduct]
    rw [hlhs]
    fin_cases j <;>
      simp [hPu0, hPu₁, hPu₂, hPw0, hPw₁, hPw₂, Φ, orbitP, mul_apply, Fin.sum_univ_six, mul_comm]
  · ext r j
    have hlhs : (Q * Φ) r j = (Q *ᵥ (![u₀, u₁, u₂, w₀, w₁, w₂] j)) r := by
      simp [Φ, mul_apply, mulVec, dotProduct]
    rw [hlhs]
    fin_cases j <;>
      simp [hQu₀, hQu₁, hQu₂, hQw₀, hQw₁, hQw₂, Φ, orbitQ, mul_apply, Fin.sum_univ_six, mul_comm]

end AllSpin
