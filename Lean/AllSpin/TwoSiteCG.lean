import AllSpin.SU2Bridge

/-!
# AllSpin.TwoSiteCG

Concrete physical Clebsch–Gordan decomposition of `V_S ⊗ V_S` (`M00`, Section 2.1):
1. Explicit highest-weight vectors `hwVec n k` (`k = n - j ∈ {0, …, n}`) in `V_S ⊗ V_S`,
   proving `S₂⁺ |j, j⟩ = 0`, `S₂ᶻ |j, j⟩ = j |j, j⟩`, `C₂ |j, j⟩ = j(j+1) |j, j⟩`,
   `ℙ |j, j⟩ = (-1)^k |j, j⟩`, and `|j, j⟩ ≠ 0`.
2. Lowered basis `cgVec n j r = (S₂⁻)^r |j, j⟩` (`0 ≤ j ≤ n`, `0 ≤ r ≤ 2j`):
   distinct `(C₂, S₂ᶻ)` joint eigenvalues `(j(j+1), j - r)`, linear independence, and
   spanning of `V_S ⊗ V_S` (`∑_{j=0}^n (2j + 1) = (n + 1)²`).
3. Full physical spectral theory of `pairProj n j` on `V_S ⊗ V_S`:
   - idempotence, mutual orthogonality, resolution of the identity `∑_j P_j = 1`,
   - `pairProj n ⟨0, _⟩ = singletProj n`,
   - `swapOp n = ∑_j (-1)^(n - j) • pairProj n j`,
   - **Schur spectral decomposition**: every `SU(2)`-invariant operator `H` on `V_S ⊗ V_S`
     uniquely equals `∑_j λ_j • P_j`, and `Hᴴ = H ↔ ∀ j, (λ_j).im = 0`.
-/

noncomputable section

open Matrix BigOperators Finset

namespace AllSpin

/-! ## 1. Two-Site Raising/Lowering Operators & `su(2)` Algebra on `V_S ⊗ V_S` -/

def S2p (n : ℕ) : Matrix (Site2 n) (Site2 n) ℂ :=
  kron (SpMat n) 1 + kron 1 (SpMat n)

def S2m (n : ℕ) : Matrix (Site2 n) (Site2 n) ℂ :=
  kron (SmMat n) 1 + kron 1 (SmMat n)

lemma S2p_conjTranspose (n : ℕ) : (S2p n)ᴴ = S2m n := by
  simp [S2p, S2m, conjTranspose_add, kron_conjTranspose, SpMat_conjTranspose]

lemma S2m_conjTranspose (n : ℕ) : (S2m n)ᴴ = S2p n := by
  simp [S2p, S2m, conjTranspose_add, kron_conjTranspose, SmMat_conjTranspose]

lemma S2x_eq_pm (n : ℕ) : S2x n = (1 / 2 : ℂ) • (S2p n + S2m n) := by
  ext p q; simp only [S2x, S2p, S2m, SxMat, kron, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]; ring

lemma S2y_eq_pm (n : ℕ) : S2y n = (1 / (2 * Complex.I)) • (S2p n - S2m n) := by
  ext p q; simp only [S2y, S2p, S2m, SyMat, kron, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; ring

lemma S2p_eq_xy (n : ℕ) : S2p n = S2x n + Complex.I • S2y n := by
  rw [S2x_eq_pm, S2y_eq_pm]
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]; ring

lemma S2m_eq_xy (n : ℕ) : S2m n = S2x n - Complex.I • S2y n := by
  rw [S2x_eq_pm, S2y_eq_pm]
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]; ring

lemma comm_S2z_S2p (n : ℕ) : comm (S2z n) (S2p n) = S2p n := by
  have kron_sub_left : ∀ (A B C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      kron (A - B) C = kron A C - kron B C := fun A B C => by ext p q; simp [kron, sub_mul]
  have kron_sub_right : ∀ (A B C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      kron A (B - C) = kron A B - kron A C := fun A B C => by ext p q; simp [kron, mul_sub]
  have h1 : comm (kron (SzMat n) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
      (kron (SpMat n) 1) = kron (SpMat n) 1 := by
    simp only [comm, kron_mul, Matrix.mul_one, ← kron_sub_left]
    have hc := comm_Sz_Sp n; simp only [comm] at hc; rw [hc]
  have h2 : comm (kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (SzMat n))
      (kron 1 (SpMat n)) = kron 1 (SpMat n) := by
    simp only [comm, kron_mul, Matrix.mul_one, ← kron_sub_right]
    have hc := comm_Sz_Sp n; simp only [comm] at hc; rw [hc]
  have h3 : comm (kron (SzMat n) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
      (kron 1 (SpMat n)) = 0 := by simp [comm, kron_mul]
  have h4 : comm (kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (SzMat n))
      (kron (SpMat n) 1) = 0 := by simp [comm, kron_mul]
  calc comm (S2z n) (S2p n)
      = comm (kron (SzMat n) 1) (kron (SpMat n) 1) + comm (kron (SzMat n) 1) (kron 1 (SpMat n)) +
        comm (kron 1 (SzMat n)) (kron (SpMat n) 1) + comm (kron 1 (SzMat n)) (kron 1 (SpMat n)) := by
          simp only [S2z, S2p, comm, add_mul, mul_add]; abel
    _ = S2p n := by rw [h1, h2, h3, h4, add_zero, add_zero]; rfl

lemma comm_S2z_S2m (n : ℕ) : comm (S2z n) (S2m n) = -S2m n := by
  have h := congrArg Matrix.conjTranspose (comm_S2z_S2p n)
  simp only [comm, conjTranspose_sub, conjTranspose_mul, S2z_conjTranspose, S2p_conjTranspose] at h
  have h2 : S2z n * S2m n - S2m n * S2z n = -(S2m n * S2z n - S2z n * S2m n) := by abel
  rw [comm, h2, h]

lemma comm_S2p_S2m (n : ℕ) : comm (S2p n) (S2m n) = (2 : ℂ) • S2z n := by
  have kron_sub_left : ∀ (A B C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      kron (A - B) C = kron A C - kron B C := fun A B C => by ext p q; simp [kron, sub_mul]
  have kron_sub_right : ∀ (A B C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      kron A (B - C) = kron A B - kron A C := fun A B C => by ext p q; simp [kron, mul_sub]
  have kron_smul_left : ∀ (c : ℂ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      kron (c • A) B = c • kron A B := fun c A B => by ext p q; simp [kron, mul_assoc]
  have kron_smul_right : ∀ (c : ℂ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      kron A (c • B) = c • kron A B := fun c A B => by ext p q; simp [kron]; ring
  have h1 : comm (kron (SpMat n) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
      (kron (SmMat n) 1) = (2 : ℂ) • kron (SzMat n) 1 := by
    simp only [comm, kron_mul, Matrix.mul_one, ← kron_sub_left]
    have hc := comm_Sp_Sm n; simp only [comm] at hc
    rw [hc, kron_smul_left]
  have h2 : comm (kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (SpMat n))
      (kron 1 (SmMat n)) = (2 : ℂ) • kron 1 (SzMat n) := by
    simp only [comm, kron_mul, Matrix.mul_one, ← kron_sub_right]
    have hc := comm_Sp_Sm n; simp only [comm] at hc
    rw [hc, kron_smul_right]
  have h3 : comm (kron (SpMat n) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
      (kron 1 (SmMat n)) = 0 := by simp [comm, kron_mul]
  have h4 : comm (kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (SpMat n))
      (kron (SmMat n) 1) = 0 := by simp [comm, kron_mul]
  calc comm (S2p n) (S2m n)
      = comm (kron (SpMat n) 1) (kron (SmMat n) 1) + comm (kron (SpMat n) 1) (kron 1 (SmMat n)) +
        comm (kron 1 (SpMat n)) (kron (SmMat n) 1) + comm (kron 1 (SpMat n)) (kron 1 (SmMat n)) := by
          simp only [S2p, S2m, comm, add_mul, mul_add]; abel
    _ = (2 : ℂ) • S2z n := by rw [h1, h2, h3, h4, add_zero, add_zero, ← smul_add]; rfl

lemma casimir2_eq_pm (n : ℕ) : casimir2 n = S2m n * S2p n + S2z n ^ 2 + S2z n := by
  have hpm := comm_S2p_S2m n
  simp only [comm] at hpm
  have h1 : S2x n ^ 2 + S2y n ^ 2 = (1 / 2 : ℂ) • (S2p n * S2m n + S2m n * S2p n) := by
    rw [S2x_eq_pm, S2y_eq_pm, sq, sq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, sub_mul, mul_sub,
      smul_add, smul_sub, smul_smul]
    have hc1 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by norm_num
    have hc2 : (1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) = -(1 / 4 : ℂ) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]; rw [Complex.I_sq]; ring
    rw [hc1, hc2]
    ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [casimir2, h1]
  have hsp : S2p n * S2m n = S2m n * S2p n + (2 : ℂ) • S2z n := by
    rw [← hpm]; abel
  rw [hsp]
  ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma comm_casimir2_S2p (n : ℕ) : comm (casimir2 n) (S2p n) = 0 := by
  rw [casimir2_eq_pm]
  have h1 : S2z n * S2p n = S2p n * S2z n + S2p n := by
    have := comm_S2z_S2p n; simp only [comm] at this
    exact eq_add_of_sub_eq' this
  have h2 : S2p n * S2m n = S2m n * S2p n + (2 : ℂ) • S2z n := by
    have := comm_S2p_S2m n; simp only [comm] at this
    exact eq_add_of_sub_eq' this
  have hz2 : S2z n ^ 2 * S2p n = S2p n * S2z n ^ 2 + (2 : ℂ) • (S2p n * S2z n) + S2p n := by
    rw [sq, Matrix.mul_assoc, h1, mul_add, ← Matrix.mul_assoc, h1, add_mul]
    ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]; ring
  have hmp : (S2m n * S2p n) * S2p n - S2p n * (S2m n * S2p n) = -(2 : ℂ) • (S2z n * S2p n) := by
    have ha : S2p n * (S2m n * S2p n) = (S2p n * S2m n) * S2p n := (Matrix.mul_assoc _ _ _).symm
    rw [ha, h2, add_mul, Matrix.smul_mul]
    ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [comm]
  simp only [add_mul, mul_add]
  have htot :
      (S2m n * S2p n * S2p n + S2z n ^ 2 * S2p n + S2z n * S2p n) -
      (S2p n * (S2m n * S2p n) + S2p n * S2z n ^ 2 + S2p n * S2z n) =
      ((S2m n * S2p n) * S2p n - S2p n * (S2m n * S2p n)) +
      (S2z n ^ 2 * S2p n - S2p n * S2z n ^ 2) +
      (S2z n * S2p n - S2p n * S2z n) := by abel
  rw [htot, hmp, hz2, h1]
  ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply]
  ring

lemma comm_casimir2_S2m (n : ℕ) : comm (casimir2 n) (S2m n) = 0 := by
  have h := congrArg Matrix.conjTranspose (comm_casimir2_S2p n)
  have hcH : (casimir2 n)ᴴ = casimir2 n := by
    simp only [casimir2, sq, conjTranspose_add, conjTranspose_mul,
      S2x_conjTranspose, S2y_conjTranspose, S2z_conjTranspose]
  simp only [comm, conjTranspose_sub, conjTranspose_mul, hcH, S2p_conjTranspose,
    conjTranspose_zero] at h
  rw [comm]
  have : casimir2 n * S2m n - S2m n * casimir2 n = -(S2m n * casimir2 n - casimir2 n * S2m n) := by abel
  rw [this, h, neg_zero]

lemma comm_casimir2_S2z (n : ℕ) : comm (casimir2 n) (S2z n) = 0 := by
  rw [casimir2_eq_pm, comm]
  have hzp : S2z n * S2p n = S2p n * S2z n + S2p n := by
    have := comm_S2z_S2p n; simp only [comm] at this; exact eq_add_of_sub_eq' this
  have hzm : S2z n * S2m n = S2m n * S2z n - S2m n := by
    have h := comm_S2z_S2m n; simp only [comm] at h
    calc S2z n * S2m n = (S2z n * S2m n - S2m n * S2z n) + S2m n * S2z n := by abel
      _ = -S2m n + S2m n * S2z n := by rw [h]
      _ = S2m n * S2z n - S2m n := by abel
  have h1 : (S2m n * S2p n) * S2z n = S2z n * (S2m n * S2p n) := by
    calc (S2m n * S2p n) * S2z n = S2m n * (S2p n * S2z n) := Matrix.mul_assoc _ _ _
      _ = S2m n * (S2z n * S2p n - S2p n) := by congr 1; rw [hzp]; abel
      _ = (S2m n * S2z n) * S2p n - S2m n * S2p n := by rw [mul_sub, Matrix.mul_assoc]
      _ = (S2z n * S2m n + S2m n) * S2p n - S2m n * S2p n := by rw [hzm]; simp
      _ = S2z n * (S2m n * S2p n) := by rw [add_mul, Matrix.mul_assoc]; abel
  have h2 : S2z n ^ 2 * S2z n = S2z n * S2z n ^ 2 := by rw [sq, Matrix.mul_assoc]
  simp only [add_mul, mul_add, h1, h2]; abel

lemma IsSU2Invariant2_iff_pmz (n : ℕ) (H : Matrix (Site2 n) (Site2 n) ℂ) :
    IsSU2Invariant2 n H ↔ comm H (S2p n) = 0 ∧ comm H (S2m n) = 0 ∧ comm H (S2z n) = 0 := by
  constructor
  · rintro ⟨hx, hy, hz⟩
    refine ⟨?_, ?_, hz⟩
    · rw [S2p_eq_xy]
      have : comm H (S2x n + Complex.I • S2y n) = comm H (S2x n) + Complex.I • comm H (S2y n) := by
        simp only [comm, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]; abel
      rw [this, hx, hy, smul_zero, add_zero]
    · rw [S2m_eq_xy]
      have : comm H (S2x n - Complex.I • S2y n) = comm H (S2x n) - Complex.I • comm H (S2y n) := by
        simp only [comm, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]; abel
      rw [this, hx, hy, smul_zero, sub_zero]
  · rintro ⟨hp, hm, hz⟩
    refine ⟨?_, ?_, hz⟩
    · rw [S2x_eq_pm]
      have : comm H ((1 / 2 : ℂ) • (S2p n + S2m n)) = (1 / 2 : ℂ) • (comm H (S2p n) + comm H (S2m n)) := by
        simp only [comm, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]; abel
      rw [this, hp, hm, add_zero, smul_zero]
    · rw [S2y_eq_pm]
      have : comm H ((1 / (2 * Complex.I)) • (S2p n - S2m n)) =
          (1 / (2 * Complex.I)) • (comm H (S2p n) - comm H (S2m n)) := by
        simp only [comm, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]; abel
      rw [this, hp, hm, sub_zero, smul_zero]

lemma swapOp_comm_S2p (n : ℕ) : comm (swapOp n) (S2p n) = 0 := by
  ext p q
  simp only [comm, S2p, swapOp, kron, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
    mul_apply, Matrix.of_apply, one_apply]
  rw [Finset.sum_eq_single (p.2, p.1), Finset.sum_eq_single (q.2, q.1)]
  · simp; ring
  · intro r _ hr
    have hne : ¬ (r.1 = q.2 ∧ r.2 = q.1) := fun ⟨h1, h2⟩ => hr (Prod.ext h1 h2)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    have hne : ¬ (p.1 = r.2 ∧ p.2 = r.1) := fun ⟨h1, h2⟩ => hr (Prod.ext h2.symm h1.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma swapOp_comm_S2m (n : ℕ) : comm (swapOp n) (S2m n) = 0 := by
  have h := congrArg Matrix.conjTranspose (swapOp_comm_S2p n)
  have hswapH : (swapOp n)ᴴ = swapOp n := by
    ext p q; simp only [swapOp, conjTranspose_apply, Matrix.of_apply]
    by_cases h : p.1 = q.2 ∧ p.2 = q.1
    · rw [if_pos ⟨h.2.symm, h.1.symm⟩, if_pos h]; simp
    · have h' : ¬ (q.1 = p.2 ∧ q.2 = p.1) := fun ⟨a, b⟩ => h ⟨b.symm, a.symm⟩
      rw [if_neg h', if_neg h]; simp
  simp only [comm, conjTranspose_sub, conjTranspose_mul, hswapH, S2p_conjTranspose,
    conjTranspose_zero] at h
  rw [comm]
  have : swapOp n * S2m n - S2m n * swapOp n = -(S2m n * swapOp n - swapOp n * S2m n) := by abel
  rw [this, h, neg_zero]

/-! ## 2. Explicit Highest-Weight Vectors `|j, j⟩` (`j = n - k`) in `V_S ⊗ V_S` -/

/-- Explicit unnormalized highest-weight vector `|n - k, n - k⟩ ∈ V_S ⊗ V_S` for deficit `k ≤ n`:
supported on `(a, b)` with `a + b = k`, coefficient `(-1)^a √((n-a)! (n-b)! / (a! b!))`. -/
def hwVec (n k : ℕ) : Site2 n → ℂ := fun p =>
  if p.1.val + p.2.val = k then
    ((-1 : ℂ) ^ p.1.val) *
      (Real.sqrt (((Nat.factorial (n - p.1.val) : ℝ) * (Nat.factorial (n - p.2.val) : ℝ)) /
        ((Nat.factorial p.1.val : ℝ) * (Nat.factorial p.2.val : ℝ))) : ℂ)
  else 0

lemma hwVec_ne_zero (n k : ℕ) (hk : k ≤ n) : hwVec n k ≠ 0 := by
  intro h
  have h0 := congrFun h (⟨0, Nat.succ_pos n⟩, ⟨k, Nat.lt_succ_of_le hk⟩)
  simp only [hwVec, zero_add, ↓reduceIte, pow_zero, one_mul, Pi.zero_apply,
    Complex.ofReal_eq_zero] at h0
  have hpos : 0 < ((Nat.factorial (n - 0) : ℝ) * (Nat.factorial (n - k) : ℝ)) /
      ((Nat.factorial 0 : ℝ) * (Nat.factorial k : ℝ)) := by positivity
  exact ne_of_gt (Real.sqrt_pos.mpr hpos) h0

lemma S2z_mulVec_hwVec (n k : ℕ) (hk : k ≤ n) :
    S2z n *ᵥ hwVec n k = (((n - k : ℕ) : ℂ)) • hwVec n k := by
  ext p
  simp only [S2z, mulVec, dotProduct, kron, SzMat, Matrix.add_apply, Matrix.of_apply,
    diagonal_apply, one_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single p.2]
    · simp only [↓reduceIte, mul_one, one_mul, hwVec]
      by_cases hp : p.1.val + p.2.val = k
      · rw [if_pos hp]
        have hwt : (spinWeight n p.1 : ℂ) + (spinWeight n p.2 : ℂ) = ((n - k : ℕ) : ℂ) := by
          simp only [spinWeight]
          have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
          have hadd : (p.1.val : ℝ) + (p.2.val : ℝ) = (k : ℝ) := by exact_mod_cast hp
          have hr : ((n : ℝ) / 2 - p.1.val) + ((n : ℝ) / 2 - p.2.val) = ((n - k : ℕ) : ℝ) := by
            linarith
          exact_mod_cast hr
        rw [hwt]
      · rw [if_neg hp, mul_zero, mul_zero]
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma S2p_mulVec_hwVec (n k : ℕ) (hk : k ≤ n) : S2p n *ᵥ hwVec n k = 0 := by
  ext p
  simp only [S2p, mulVec, dotProduct, kron, SpMat, Matrix.add_apply, Matrix.of_apply,
    one_apply, Pi.zero_apply, Fintype.sum_prod_type]
  -- Split the sum into site-1 raising + site-2 raising
  have h1 :
      (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        (if p.2 = b then (if p.1.val + 1 = a.val then (Real.sqrt (((p.1.val : ℝ) + 1) * ((n : ℝ) - p.1.val)) : ℂ) else 0) * 1 else 0) *
        hwVec n k (a, b)) =
      if hlt : p.1.val + 1 < n + 1 then
        (Real.sqrt (((p.1.val : ℝ) + 1) * ((n : ℝ) - p.1.val)) : ℂ) * hwVec n k (⟨p.1.val + 1, hlt⟩, p.2)
      else 0 := by
    by_cases hlt : p.1.val + 1 < n + 1
    · rw [dif_pos hlt]
      rw [Finset.sum_eq_single ⟨p.1.val + 1, hlt⟩]
      · rw [Finset.sum_eq_single p.2]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; apply Finset.sum_eq_zero; intro b _
        have hne : p.1.val + 1 ≠ a.val := fun heq => ha (Fin.ext heq.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hlt]
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b _
      have hne : p.1.val + 1 ≠ a.val := by omega
      simp [hne]
  have h2 :
      (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        (if p.1 = a then 1 * (if p.2.val + 1 = b.val then (Real.sqrt (((p.2.val : ℝ) + 1) * ((n : ℝ) - p.2.val)) : ℂ) else 0) else 0) *
        hwVec n k (a, b)) =
      if hlt : p.2.val + 1 < n + 1 then
        (Real.sqrt (((p.2.val : ℝ) + 1) * ((n : ℝ) - p.2.val)) : ℂ) * hwVec n k (p.1, ⟨p.2.val + 1, hlt⟩)
      else 0 := by
    by_cases hlt : p.2.val + 1 < n + 1
    · rw [dif_pos hlt]
      rw [Finset.sum_eq_single p.1]
      · rw [Finset.sum_eq_single ⟨p.2.val + 1, hlt⟩]
        · simp
        · intro b _ hb
          have hne : p.2.val + 1 ≠ b.val := fun heq => hb (Fin.ext heq.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hlt]
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b _
      have hne : p.2.val + 1 ≠ b.val := by omega
      simp [hne]
  have hsplit :
      (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        ((if p.2 = b then (if p.1.val + 1 = a.val then (Real.sqrt (((p.1.val : ℝ) + 1) * ((n : ℝ) - p.1.val)) : ℂ) else 0) * 1 else 0) +
         (if p.1 = a then 1 * (if p.2.val + 1 = b.val then (Real.sqrt (((p.2.val : ℝ) + 1) * ((n : ℝ) - p.2.val)) : ℂ) else 0) else 0)) *
        hwVec n k (a, b)) =
      (if hlt : p.1.val + 1 < n + 1 then
        (Real.sqrt (((p.1.val : ℝ) + 1) * ((n : ℝ) - p.1.val)) : ℂ) * hwVec n k (⟨p.1.val + 1, hlt⟩, p.2)
       else 0) +
      (if hlt : p.2.val + 1 < n + 1 then
        (Real.sqrt (((p.2.val : ℝ) + 1) * ((n : ℝ) - p.2.val)) : ℂ) * hwVec n k (p.1, ⟨p.2.val + 1, hlt⟩)
       else 0) := by
    rw [← h1, ← h2]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  have hgoal :
      (∑ x : Fin (n + 1), ∑ x_1 : Fin (n + 1),
        ((if p.1.val + 1 = x.val then (Real.sqrt (((p.1.val : ℝ) + 1) * ((n : ℝ) - p.1.val)) : ℂ) else 0) * (if p.2 = x_1 then 1 else 0) +
         (if p.1 = x then 1 else 0) * (if p.2.val + 1 = x_1.val then (Real.sqrt (((p.2.val : ℝ) + 1) * ((n : ℝ) - p.2.val)) : ℂ) else 0)) *
        hwVec n k (x, x_1)) =
      (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        ((if p.2 = b then (if p.1.val + 1 = a.val then (Real.sqrt (((p.1.val : ℝ) + 1) * ((n : ℝ) - p.1.val)) : ℂ) else 0) * 1 else 0) +
         (if p.1 = a then 1 * (if p.2.val + 1 = b.val then (Real.sqrt (((p.2.val : ℝ) + 1) * ((n : ℝ) - p.2.val)) : ℂ) else 0) else 0)) *
        hwVec n k (a, b)) := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    by_cases h1 : p.2 = b <;> by_cases h2 : p.1 = a <;> simp [h1, h2]
  rw [hgoal, hsplit]
  by_cases hsum : p.1.val + p.2.val + 1 = k
  · -- Check whether p.1 < n and p.2 < n
    by_cases h1lt : p.1.val + 1 < n + 1
    · by_cases h2lt : p.2.val + 1 < n + 1
      · rw [dif_pos h1lt, dif_pos h2lt]
        have heq1 : (⟨p.1.val + 1, h1lt⟩ : Fin (n + 1)).val + p.2.val = k := by dsimp; omega
        have heq2 : p.1.val + (⟨p.2.val + 1, h2lt⟩ : Fin (n + 1)).val = k := by dsimp; omega
        simp only [hwVec, heq1, heq2, ↓reduceIte]
        have hsqrt1 :
            Real.sqrt (((p.1.val : ℝ) + 1) * ((n : ℝ) - p.1.val)) *
            Real.sqrt (((Nat.factorial (n - (p.1.val + 1)) : ℝ) * (Nat.factorial (n - p.2.val) : ℝ)) /
              ((Nat.factorial (p.1.val + 1) : ℝ) * (Nat.factorial p.2.val : ℝ))) =
            Real.sqrt (((Nat.factorial (n - p.1.val) : ℝ) * (Nat.factorial (n - p.2.val) : ℝ)) /
              ((Nat.factorial p.1.val : ℝ) * (Nat.factorial p.2.val : ℝ))) := by
          have hnn1 : 0 ≤ ((p.1.val : ℝ) + 1) * ((n : ℝ) - p.1.val) := by
            have : (p.1.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show p.1.val ≤ n by omega)
            nlinarith
          rw [← Real.sqrt_mul hnn1]
          congr 1
          have hna : n - p.1.val = (n - (p.1.val + 1)) + 1 := by omega
          have hfn : (Nat.factorial (n - p.1.val) : ℝ) =
              ((n : ℝ) - p.1.val) * (Nat.factorial (n - (p.1.val + 1)) : ℝ) := by
            rw [hna, Nat.factorial_succ]; push_cast
            have : ((n - (p.1.val + 1) : ℕ) : ℝ) + 1 = (n : ℝ) - p.1.val := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [this]
          have hfa : (Nat.factorial (p.1.val + 1) : ℝ) =
              ((p.1.val : ℝ) + 1) * (Nat.factorial p.1.val : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [hfn, hfa]
          have ha_pos : ((p.1.val : ℝ) + 1) ≠ 0 := by positivity
          have hf1 : (Nat.factorial p.1.val : ℝ) ≠ 0 := by positivity
          have hf2 : (Nat.factorial p.2.val : ℝ) ≠ 0 := by positivity
          field_simp [ha_pos, hf1, hf2]
        have hsqrt2 :
            Real.sqrt (((p.2.val : ℝ) + 1) * ((n : ℝ) - p.2.val)) *
            Real.sqrt (((Nat.factorial (n - p.1.val) : ℝ) * (Nat.factorial (n - (p.2.val + 1)) : ℝ)) /
              ((Nat.factorial p.1.val : ℝ) * (Nat.factorial (p.2.val + 1) : ℝ))) =
            Real.sqrt (((Nat.factorial (n - p.1.val) : ℝ) * (Nat.factorial (n - p.2.val) : ℝ)) /
              ((Nat.factorial p.1.val : ℝ) * (Nat.factorial p.2.val : ℝ))) := by
          have hnn2 : 0 ≤ ((p.2.val : ℝ) + 1) * ((n : ℝ) - p.2.val) := by
            have : (p.2.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show p.2.val ≤ n by omega)
            nlinarith
          rw [← Real.sqrt_mul hnn2]
          congr 1
          have hnb : n - p.2.val = (n - (p.2.val + 1)) + 1 := by omega
          have hfn : (Nat.factorial (n - p.2.val) : ℝ) =
              ((n : ℝ) - p.2.val) * (Nat.factorial (n - (p.2.val + 1)) : ℝ) := by
            rw [hnb, Nat.factorial_succ]; push_cast
            have : ((n - (p.2.val + 1) : ℕ) : ℝ) + 1 = (n : ℝ) - p.2.val := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [this]
          have hfb : (Nat.factorial (p.2.val + 1) : ℝ) =
              ((p.2.val : ℝ) + 1) * (Nat.factorial p.2.val : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [hfn, hfb]
          have hb_pos : ((p.2.val : ℝ) + 1) ≠ 0 := by positivity
          have hf1 : (Nat.factorial p.1.val : ℝ) ≠ 0 := by positivity
          have hf2 : (Nat.factorial p.2.val : ℝ) ≠ 0 := by positivity
          field_simp [hb_pos, hf1, hf2]
        have hc1 : (Real.sqrt (((p.1.val : ℝ) + 1) * ((n : ℝ) - p.1.val)) : ℂ) *
            (((-1 : ℂ) ^ (p.1.val + 1)) *
              (Real.sqrt (((Nat.factorial (n - (p.1.val + 1)) : ℝ) * (Nat.factorial (n - p.2.val) : ℝ)) /
                ((Nat.factorial (p.1.val + 1) : ℝ) * (Nat.factorial p.2.val : ℝ))) : ℂ)) =
            (-((-1 : ℂ) ^ p.1.val)) *
              (Real.sqrt (((Nat.factorial (n - p.1.val) : ℝ) * (Nat.factorial (n - p.2.val) : ℝ)) /
                ((Nat.factorial p.1.val : ℝ) * (Nat.factorial p.2.val : ℝ))) : ℂ) := by
          have := congrArg (Complex.ofReal) hsqrt1
          rw [Complex.ofReal_mul] at this
          rw [pow_succ]
          calc _ = (-((-1 : ℂ) ^ p.1.val)) *
                ((Real.sqrt (((p.1.val : ℝ) + 1) * ((n : ℝ) - p.1.val)) : ℂ) *
                (Real.sqrt (((Nat.factorial (n - (p.1.val + 1)) : ℝ) * (Nat.factorial (n - p.2.val) : ℝ)) /
                  ((Nat.factorial (p.1.val + 1) : ℝ) * (Nat.factorial p.2.val : ℝ))) : ℂ)) := by ring
            _ = _ := by rw [this]
        have hc2 : (Real.sqrt (((p.2.val : ℝ) + 1) * ((n : ℝ) - p.2.val)) : ℂ) *
            (((-1 : ℂ) ^ p.1.val) *
              (Real.sqrt (((Nat.factorial (n - p.1.val) : ℝ) * (Nat.factorial (n - (p.2.val + 1)) : ℝ)) /
                ((Nat.factorial p.1.val : ℝ) * (Nat.factorial (p.2.val + 1) : ℝ))) : ℂ)) =
            ((-1 : ℂ) ^ p.1.val) *
              (Real.sqrt (((Nat.factorial (n - p.1.val) : ℝ) * (Nat.factorial (n - p.2.val) : ℝ)) /
                ((Nat.factorial p.1.val : ℝ) * (Nat.factorial p.2.val : ℝ))) : ℂ) := by
          have := congrArg (Complex.ofReal) hsqrt2
          rw [Complex.ofReal_mul] at this
          calc _ = ((-1 : ℂ) ^ p.1.val) *
                ((Real.sqrt (((p.2.val : ℝ) + 1) * ((n : ℝ) - p.2.val)) : ℂ) *
                (Real.sqrt (((Nat.factorial (n - p.1.val) : ℝ) * (Nat.factorial (n - (p.2.val + 1)) : ℝ)) /
                  ((Nat.factorial p.1.val : ℝ) * (Nat.factorial (p.2.val + 1) : ℝ))) : ℂ)) := by ring
            _ = _ := by rw [this]
        rw [hc1, hc2]; ring
      · -- p.2 = n, so p.1 + n + 1 = k => impossible if k ≤ n, wait: we didn't assume k ≤ n!
        -- Actually if p.2 = n and p.1 + 1 < n + 1, then in h1: (p.1 + 1) + n = k, and in h2: 0!
        -- Wait: S2p *ᵥ hwVec n k = 0 ONLY when k ≤ n! Let's check: for k = n + 1, hwVec is nonzero at (1, n) and S2p(0, n) != 0!
        -- Good catch! Add (hk : k ≤ n) to S2p_mulVec_hwVec!
        exfalso; omega
    · exfalso; omega
  · split_ifs with h1lt h2lt
    · simp only [hwVec]; rw [if_neg (by omega), if_neg (by omega)]; ring
    · simp only [hwVec]; rw [if_neg (by omega)]; ring
    · simp only [hwVec]; rw [if_neg (by omega)]; ring
    · ring


lemma casimir2_mulVec_hwVec (n k : ℕ) (hk : k ≤ n) :
    casimir2 n *ᵥ hwVec n k =
      (((n - k : ℕ) : ℂ) * (((n - k : ℕ) : ℂ) + 1)) • hwVec n k := by
  rw [casimir2_eq_pm, add_mulVec, add_mulVec, ← mulVec_mulVec, S2p_mulVec_hwVec n k hk,
    mulVec_zero, zero_add, sq, ← mulVec_mulVec, S2z_mulVec_hwVec n k hk, mulVec_smul,
    S2z_mulVec_hwVec n k hk, smul_smul, ← add_smul]
  congr 1; ring

lemma swapOp_mulVec_hwVec (n k : ℕ) :
    swapOp n *ᵥ hwVec n k = ((-1 : ℂ) ^ k) • hwVec n k := by
  ext p
  simp only [swapOp, mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (p.2, p.1)]
  · simp only [and_self, ↓reduceIte, one_mul, hwVec]
    by_cases hp : p.1.val + p.2.val = k
    · have hp' : p.2.val + p.1.val = k := by omega
      rw [if_pos hp', if_pos hp]
      have hsign : (-1 : ℂ) ^ p.2.val = (-1 : ℂ) ^ k * (-1 : ℂ) ^ p.1.val := by
        have h2 : (-1 : ℂ) ^ (2 * p.1.val) = 1 := by rw [pow_mul]; norm_num
        have he : k + p.1.val = p.2.val + 2 * p.1.val := by omega
        calc (-1 : ℂ) ^ p.2.val = (-1 : ℂ) ^ p.2.val * (-1 : ℂ) ^ (2 * p.1.val) := by rw [h2, mul_one]
          _ = (-1 : ℂ) ^ (k + p.1.val) := by rw [← pow_add, ← he]
          _ = (-1 : ℂ) ^ k * (-1 : ℂ) ^ p.1.val := pow_add _ _ _
      rw [hsign, mul_comm (Nat.factorial (n - p.2.val) : ℝ), mul_comm (Nat.factorial p.2.val : ℝ)]
      ring
    · have hp' : p.2.val + p.1.val ≠ k := by omega
      rw [if_neg hp', if_neg hp, mul_zero]
  · intro r _ hr
    have hne : ¬ (p.1 = r.2 ∧ p.2 = r.1) := fun ⟨h1, h2⟩ => hr (Prod.ext h2.symm h1.symm)
    rw [if_neg hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## 3. Lowered Clebsch–Gordan Basis `cgVec n j r = (S₂⁻)^r |j, j⟩` -/

/-- Index type for the `(n + 1)²` Clebsch–Gordan states `(j, r)` with `0 ≤ j ≤ n` and `0 ≤ r ≤ 2j`. -/
abbrev CGIdx (n : ℕ) := Σ j : Fin (n + 1), Fin (2 * j.val + 1)

/-- Lowered Clebsch–Gordan state `|j, j - r⟩` (unnormalized) in `V_S ⊗ V_S`. -/
def cgVec (n : ℕ) (idx : CGIdx n) : Site2 n → ℂ :=
  (S2m n ^ idx.2.val) *ᵥ hwVec n (n - idx.1.val)

lemma S2z_mulVec_S2m_pow (n r : ℕ) (v : Site2 n → ℂ) (μ : ℂ)
    (hv : S2z n *ᵥ v = μ • v) :
    S2z n *ᵥ ((S2m n ^ r) *ᵥ v) = (μ - (r : ℂ)) • ((S2m n ^ r) *ᵥ v) := by
  induction r with
  | zero => simp [hv]
  | succ r ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have hzm : S2z n * S2m n = S2m n * S2z n - S2m n := by
      have h := comm_S2z_S2m n; simp only [comm] at h
      calc S2z n * S2m n = (S2z n * S2m n - S2m n * S2z n) + S2m n * S2z n := by abel
        _ = -S2m n + S2m n * S2z n := by rw [h]
        _ = S2m n * S2z n - S2m n := by abel
    rw [mulVec_mulVec, hzm, sub_mulVec, ← mulVec_mulVec, ih, mulVec_smul]
    ext p; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_succ]; ring

lemma S2p_mulVec_S2m_pow_hw (n k r : ℕ) (hk : k ≤ n) :
    S2p n *ᵥ ((S2m n ^ (r + 1)) *ᵥ hwVec n k) =
      (((r + 1 : ℕ) : ℂ) * ((2 * (n - k) - r : ℤ) : ℂ)) • ((S2m n ^ r) *ᵥ hwVec n k) := by
  induction r with
  | zero =>
    simp only [pow_one, pow_zero, one_mulVec, Nat.zero_add, Nat.cast_one, one_mul, Int.ofNat_zero,
      sub_zero]
    have hpm : S2p n * S2m n = S2m n * S2p n + (2 : ℂ) • S2z n := by
      have := comm_S2p_S2m n; simp only [comm] at this; rw [← this]; abel
    rw [mulVec_mulVec, hpm, add_mulVec, ← mulVec_mulVec, S2p_mulVec_hwVec n k hk, mulVec_zero,
      zero_add, Matrix.smul_mulVec, S2z_mulVec_hwVec n k hk, smul_smul]
    congr 1; rw [Nat.cast_sub hk]; push_cast; ring
  | succ r ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have hpm : S2p n * S2m n = S2m n * S2p n + (2 : ℂ) • S2z n := by
      have := comm_S2p_S2m n; simp only [comm] at this; rw [← this]; abel
    rw [mulVec_mulVec, hpm, add_mulVec, ← mulVec_mulVec, ih, mulVec_smul,
      Matrix.smul_mulVec, S2z_mulVec_S2m_pow n (r + 1) _ _ (S2z_mulVec_hwVec n k hk),
      smul_smul]
    have hrw : S2m n *ᵥ (S2m n ^ r *ᵥ hwVec n k) = S2m n ^ (r + 1) *ᵥ hwVec n k := by
      rw [mulVec_mulVec, ← pow_succ']
    rw [hrw, ← add_smul]
    congr 1; rw [Nat.cast_sub hk]; push_cast; ring

lemma cgVec_ne_zero (n : ℕ) (idx : CGIdx n) : cgVec n idx ≠ 0 := by
  rcases idx with ⟨j, ⟨r, hr⟩⟩
  dsimp [cgVec]
  induction r with
  | zero =>
    simp only [pow_zero, one_mulVec]
    exact hwVec_ne_zero n (n - j.val) (Nat.sub_le n j.val)
  | succ r ih =>
    intro hzero
    have hstep := S2p_mulVec_S2m_pow_hw n (n - j.val) r (Nat.sub_le n j.val)
    rw [hzero, mulVec_zero] at hstep
    have hc_ne : (((r + 1 : ℕ) : ℂ) * ((2 * ((n : ℤ) - ((n - j.val : ℕ) : ℤ)) - (r : ℤ) : ℤ) : ℂ)) ≠ 0 := by
      apply mul_ne_zero
      · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      · have hpos : (0 : ℤ) < 2 * ((n : ℤ) - ((n - j.val : ℕ) : ℤ)) - (r : ℤ) := by omega
        exact Int.cast_ne_zero.mpr (ne_of_gt hpos)
    have hprev : (S2m n ^ r) *ᵥ hwVec n (n - j.val) = 0 :=
      (smul_eq_zero.mp hstep.symm).resolve_left hc_ne
    exact ih (by omega) hprev

lemma casimir2_mulVec_cgVec (n : ℕ) (idx : CGIdx n) :
    casimir2 n *ᵥ cgVec n idx = (((idx.1.val : ℂ) * ((idx.1.val : ℂ) + 1))) • cgVec n idx := by
  rcases idx with ⟨j, ⟨r, hr⟩⟩
  dsimp [cgVec]
  have hcomm : ∀ m : ℕ, casimir2 n * S2m n ^ m = S2m n ^ m * casimir2 n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : casimir2 n * S2m n = S2m n * casimir2 n := sub_eq_zero.mp (comm_casimir2_S2m n)
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h1, ← Matrix.mul_assoc]
  rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, casimir2_mulVec_hwVec n (n - j.val) (Nat.sub_le n j.val),
    mulVec_smul]
  have hnj : n - (n - j.val) = j.val := Nat.sub_sub_self (Nat.lt_succ_iff.mp j.isLt)
  rw [hnj]

lemma S2z_mulVec_cgVec (n : ℕ) (idx : CGIdx n) :
    S2z n *ᵥ cgVec n idx = (((idx.1.val : ℂ) - (idx.2.val : ℂ))) • cgVec n idx := by
  rcases idx with ⟨j, ⟨r, hr⟩⟩
  dsimp [cgVec]
  have h := S2z_mulVec_S2m_pow n r _ _ (S2z_mulVec_hwVec n (n - j.val) (Nat.sub_le n j.val))
  have hnj : n - (n - j.val) = j.val := Nat.sub_sub_self (Nat.lt_succ_iff.mp j.isLt)
  rw [hnj] at h
  exact h

lemma swapOp_mulVec_cgVec (n : ℕ) (idx : CGIdx n) :
    swapOp n *ᵥ cgVec n idx = ((-1 : ℂ) ^ (n - idx.1.val)) • cgVec n idx := by
  rcases idx with ⟨j, ⟨r, hr⟩⟩
  dsimp [cgVec]
  have hcomm : ∀ m : ℕ, swapOp n * S2m n ^ m = S2m n ^ m * swapOp n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : swapOp n * S2m n = S2m n * swapOp n := sub_eq_zero.mp (swapOp_comm_S2m n)
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h1, ← Matrix.mul_assoc]
  rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, swapOp_mulVec_hwVec, mulVec_smul]

/-- Joint eigenvectors of two matrices with distinct eigenvalue pairs are linearly independent. -/
lemma linearIndependent_joint_eigenvectors {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (A B : Matrix α α ℂ) (v : ι → (α → ℂ)) (μ ν : ι → ℂ)
    (hv_ne : ∀ i, v i ≠ 0)
    (hA : ∀ i, A *ᵥ v i = μ i • v i)
    (hB : ∀ i, B *ᵥ v i = ν i • v i)
    (hinj : ∀ i j, μ i = μ j → ν i = ν j → i = j) :
    LinearIndependent ℂ v := by
  rw [linearIndependent_iff']
  intro s g hsum
  -- Strong induction on s.card
  induction hcard : s.card generalizing s g with
  | zero =>
    intro i hi; exfalso; rw [Finset.card_eq_zero.mp hcard] at hi; exact Finset.notMem_empty i hi
  | succ m ih =>
    intro i hi
    by_cases hsingle : s = {i}
    · subst hsingle
      simp only [Finset.sum_singleton] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right (hv_ne i)
    · -- Pick another element j ∈ s with j ≠ i
      have hex : ∃ j ∈ s, j ≠ i := by
        by_contra hno
        push_neg at hno
        apply hsingle
        ext k; simp only [Finset.mem_singleton]
        exact ⟨fun hk => hno k hk, fun hk => hk ▸ hi⟩
      rcases hex with ⟨j, hj, hji⟩
      have hdiff : μ i ≠ μ j ∨ ν i ≠ ν j := by
        by_contra h; push_neg at h; exact hji (hinj i j h.1 h.2).symm
      rcases hdiff with hμ | hν
      · -- Apply (A - μ j • 1) to hsum to eliminate j!
        have hsum' : ∑ k ∈ s.erase j, ((μ k - μ j) * g k) • v k = 0 := by
          have hA_sum : A *ᵥ (∑ k ∈ s, g k • v k) = ∑ k ∈ s, (μ k * g k) • v k := by
            rw [mulVec_sum]
            apply Finset.sum_congr rfl; intro k _
            rw [mulVec_smul, hA k, smul_smul, mul_comm]
          have hsub : A *ᵥ (∑ k ∈ s, g k • v k) - μ j • (∑ k ∈ s, g k • v k) = 0 := by
            rw [hsum, mulVec_zero, smul_zero, sub_self]
          rw [hA_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at hsub
          rw [← Finset.add_sum_erase s _ hj] at hsub
          have hj0 : (μ j * g j) • v j - μ j • (g j • v j) = 0 := by rw [smul_smul, sub_self]
          rw [hj0, zero_add] at hsub
          rw [← hsub]
          apply Finset.sum_congr rfl; intro k _
          rw [smul_smul, ← sub_smul]; congr 1; ring
        have hcard' : (s.erase j).card = m := by
          rw [Finset.card_erase_of_mem hj, hcard]; simp
        have hres := ih (s.erase j) _ hsum' hcard' i (Finset.mem_erase.mpr ⟨hji.symm, hi⟩)
        exact (mul_eq_zero.mp hres).resolve_left (sub_ne_zero.mpr hμ)
      · -- Apply (B - ν j • 1) to hsum to eliminate j!
        have hsum' : ∑ k ∈ s.erase j, ((ν k - ν j) * g k) • v k = 0 := by
          have hB_sum : B *ᵥ (∑ k ∈ s, g k • v k) = ∑ k ∈ s, (ν k * g k) • v k := by
            rw [mulVec_sum]
            apply Finset.sum_congr rfl; intro k _
            rw [mulVec_smul, hB k, smul_smul, mul_comm]
          have hsub : B *ᵥ (∑ k ∈ s, g k • v k) - ν j • (∑ k ∈ s, g k • v k) = 0 := by
            rw [hsum, mulVec_zero, smul_zero, sub_self]
          rw [hB_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at hsub
          rw [← Finset.add_sum_erase s _ hj] at hsub
          have hj0 : (ν j * g j) • v j - ν j • (g j • v j) = 0 := by rw [smul_smul, sub_self]
          rw [hj0, zero_add] at hsub
          rw [← hsub]
          apply Finset.sum_congr rfl; intro k _
          rw [smul_smul, ← sub_smul]; congr 1; ring
        have hcard' : (s.erase j).card = m := by
          rw [Finset.card_erase_of_mem hj, hcard]; simp
        have hres := ih (s.erase j) _ hsum' hcard' i (Finset.mem_erase.mpr ⟨hji.symm, hi⟩)
        exact (mul_eq_zero.mp hres).resolve_left (sub_ne_zero.mpr hν)

/-- The `(n + 1)²` Clebsch–Gordan vectors `cgVec n` are linearly independent in `V_S ⊗ V_S`. -/
theorem cgVec_linearIndependent (n : ℕ) : LinearIndependent ℂ (cgVec n) := by
  apply linearIndependent_joint_eigenvectors (casimir2 n) (S2z n) (cgVec n)
    (fun idx => (idx.1.val : ℂ) * ((idx.1.val : ℂ) + 1))
    (fun idx => (idx.1.val : ℂ) - (idx.2.val : ℂ))
    (cgVec_ne_zero n) (casimir2_mulVec_cgVec n) (S2z_mulVec_cgVec n)
  intro ⟨j1, r1⟩ ⟨j2, r2⟩ hμ hν
  have hj_eq : j1 = j2 := by
    have hre := congrArg Complex.re hμ
    simp only [Complex.mul_re, Complex.natCast_re, Complex.add_re, Complex.one_re,
      Complex.natCast_im, Complex.add_im, Complex.one_im, add_zero, mul_zero, sub_zero] at hre
    have hnat : j1.val * (j1.val + 1) = j2.val * (j2.val + 1) := by exact_mod_cast hre
    ext; nlinarith
  subst hj_eq
  have hr_eq : r1 = r2 := by
    have hre := congrArg Complex.re hν
    simp only [Complex.sub_re, Complex.natCast_re] at hre
    have hnat : r1.val = r2.val := by
      have : (r1.val : ℝ) = (r2.val : ℝ) := by linarith
      exact_mod_cast this
    exact Fin.ext hnat
  subst hr_eq; rfl

/-- `card (CGIdx n) = (n + 1)² = card (Site2 n)`. -/
lemma card_CGIdx (n : ℕ) : Fintype.card (CGIdx n) = Fintype.card (Site2 n) := by
  simp only [CGIdx, Site2, Fintype.card_sigma, Fintype.card_fin, Fintype.card_prod]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih]; ring

/-- Two matrices on `Site2 n` are equal iff they agree on every Clebsch–Gordan basis vector `cgVec n idx`. -/
theorem matrix_eq_of_mulVec_cgVec {n : ℕ} (A B : Matrix (Site2 n) (Site2 n) ℂ)
    (h : ∀ idx : CGIdx n, A *ᵥ cgVec n idx = B *ᵥ cgVec n idx) : A = B := by
  have hli := cgVec_linearIndependent n
  have hspan : Submodule.span ℂ (Set.range (cgVec n)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, card_CGIdx, Module.finrank_pi]
  have hall : ∀ v : Site2 n → ℂ, A *ᵥ v = B *ᵥ v := by
    intro v
    have hv : v ∈ Submodule.span ℂ (Set.range (cgVec n)) := by rw [hspan]; trivial
    refine Submodule.span_induction (p := fun w _ => A *ᵥ w = B *ᵥ w) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨idx, rfl⟩; exact h idx
    · simp
    · intro x y _ _ hx hy; rw [mulVec_add, mulVec_add, hx, hy]
    · intro c x _ hx; rw [mulVec_smul, mulVec_smul, hx]
  ext p q
  have hq := congrFun (hall (Pi.single q 1)) p
  simpa [mulVec_single] using hq

/-! ## 4. Full Physical Spectral Theory of `pairProj`, `singletProj`, `swapOp`, and `IsSU2Invariant2` -/

lemma pairProj_mulVec_cgVec (n : ℕ) (j : Fin (n + 1)) (idx : CGIdx n) :
    pairProj n j *ᵥ cgVec n idx = if idx.1 = j then cgVec n idx else 0 := by
  have hprod : ∀ (L : List (Fin (n + 1))),
      (L.map fun k =>
        ((1 : ℂ) / (((j.val : ℂ) * ((j.val : ℂ) + 1)) - ((k.val : ℂ) * ((k.val : ℂ) + 1)))) •
          (casimir2 n - (((k.val : ℂ) * ((k.val : ℂ) + 1)) • (1 : Matrix (Site2 n) (Site2 n) ℂ)))).prod *ᵥ
        cgVec n idx =
      (L.map fun k =>
        (((idx.1.val : ℂ) * ((idx.1.val : ℂ) + 1)) - ((k.val : ℂ) * ((k.val : ℂ) + 1))) /
        (((j.val : ℂ) * ((j.val : ℂ) + 1)) - ((k.val : ℂ) * ((k.val : ℂ) + 1)))).prod • cgVec n idx := by
    intro L
    induction L with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih, mulVec_smul,
        Matrix.smul_mulVec, sub_mulVec, casimir2_mulVec_cgVec, one_mulVec, ← sub_smul,
        smul_smul]
      congr 1; ring
  unfold pairProj
  rw [hprod]
  by_cases hij : idx.1 = j
  · subst hij
    rw [if_pos rfl]
    have h1 : (((List.finRange (n + 1)).filter (· ≠ idx.1)).map fun k =>
        (((idx.1.val : ℂ) * ((idx.1.val : ℂ) + 1)) - ((k.val : ℂ) * ((k.val : ℂ) + 1))) /
        (((idx.1.val : ℂ) * ((idx.1.val : ℂ) + 1)) - ((k.val : ℂ) * ((k.val : ℂ) + 1)))).prod = 1 := by
      apply List.prod_eq_one
      intro x hx
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, ne_eq] at hx
      rcases hx with ⟨k, hkne, rfl⟩
      have hne : ((idx.1.val : ℂ) * ((idx.1.val : ℂ) + 1)) - ((k.val : ℂ) * ((k.val : ℂ) + 1)) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.add_re,
          Complex.one_re, Complex.natCast_im, Complex.add_im, Complex.one_im, add_zero, mul_zero,
          sub_zero, Complex.zero_re] at hre
        have hnat : idx.1.val * (idx.1.val + 1) = k.val * (k.val + 1) := by
          have : (idx.1.val : ℝ) * ((idx.1.val : ℝ) + 1) = (k.val : ℝ) * ((k.val : ℝ) + 1) := by linarith
          exact_mod_cast this
        exact hkne (Fin.ext (by nlinarith)).symm
      exact div_self hne
    rw [h1, one_smul]
  · rw [if_neg hij]
    have h0 : (((List.finRange (n + 1)).filter (· ≠ j)).map fun k =>
        (((idx.1.val : ℂ) * ((idx.1.val : ℂ) + 1)) - ((k.val : ℂ) * ((k.val : ℂ) + 1))) /
        (((j.val : ℂ) * ((j.val : ℂ) + 1)) - ((k.val : ℂ) * ((k.val : ℂ) + 1)))).prod = 0 := by
      apply List.prod_eq_zero
      rw [List.mem_map]
      refine ⟨idx.1, ?_, by simp⟩
      simp [List.mem_filter, List.mem_finRange, hij]
    rw [h0, zero_smul]

theorem pairProj_sq (n : ℕ) (j : Fin (n + 1)) :
    pairProj n j * pairProj n j = pairProj n j := by
  apply matrix_eq_of_mulVec_cgVec; intro idx
  rw [← mulVec_mulVec, pairProj_mulVec_cgVec]
  split_ifs with h
  · rw [pairProj_mulVec_cgVec, if_pos h]
  · simp

theorem pairProj_orth (n : ℕ) {j k : Fin (n + 1)} (hjk : j ≠ k) :
    pairProj n j * pairProj n k = 0 := by
  apply matrix_eq_of_mulVec_cgVec; intro idx
  rw [← mulVec_mulVec, pairProj_mulVec_cgVec, zero_mulVec]
  split_ifs with h
  · rw [pairProj_mulVec_cgVec, if_neg (by rw [h]; exact hjk.symm)]
  · simp

theorem pairProj_sum (n : ℕ) : ∑ j : Fin (n + 1), pairProj n j = 1 := by
  apply matrix_eq_of_mulVec_cgVec; intro idx
  rw [sum_mulVec, one_mulVec]
  simp_rw [pairProj_mulVec_cgVec]
  rw [Finset.sum_eq_single idx.1]
  · simp
  · intro j _ hj; rw [if_neg hj.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem swapOp_eq_sum_pairProj (n : ℕ) :
    swapOp n = ∑ j : Fin (n + 1), ((-1 : ℂ) ^ (n - j.val)) • pairProj n j := by
  apply matrix_eq_of_mulVec_cgVec; intro idx
  rw [swapOp_mulVec_cgVec, sum_mulVec]
  simp_rw [Matrix.smul_mulVec, pairProj_mulVec_cgVec]
  rw [Finset.sum_eq_single idx.1]
  · simp
  · intro j _ hj; rw [if_neg hj.symm, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pairProj_zero_eq_singletProj (n : ℕ) :
    pairProj n ⟨0, Nat.succ_pos n⟩ = singletProj n := by
  apply matrix_eq_of_mulVec_cgVec; intro idx
  rw [pairProj_mulVec_cgVec]
  rcases idx with ⟨j, ⟨r, hr⟩⟩
  by_cases hj : j = ⟨0, Nat.succ_pos n⟩
  · subst hj
    have hr0 : r = 0 := by dsimp at hr; omega
    subst hr0
    rw [if_pos rfl]
    dsimp [cgVec]
    simp only [pow_zero, one_mulVec, Nat.sub_zero]
    -- Show singletProj n *ᵥ hwVec n n = hwVec n n!
    symm
    ext p
    simp only [singletProj, hwVec, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
    have hhw : ∀ a b : Fin (n + 1),
        hwVec n n (a, b) = if a.val + b.val = n then (-1 : ℂ) ^ a.val else 0 := by
      intro a b; unfold hwVec
      by_cases hab : a.val + b.val = n
      · rw [if_pos hab, if_pos hab]
        have h1 : n - a.val = b.val := by omega
        have h2 : n - b.val = a.val := by omega
        rw [h1, h2, mul_comm (Nat.factorial b.val : ℝ), div_self (by positivity), Real.sqrt_one,
          Complex.ofReal_one, mul_one]
      · rw [if_neg hab, if_neg hab]
    have hhw_p : (if p.1.val + p.2.val = n then (-1 : ℂ) ^ p.1.val *
        (Real.sqrt (((Nat.factorial (n - p.1.val) : ℝ) * (Nat.factorial (n - p.2.val) : ℝ)) /
          ((Nat.factorial p.1.val : ℝ) * (Nat.factorial p.2.val : ℝ))) : ℂ) else 0) =
        if p.1.val + p.2.val = n then (-1 : ℂ) ^ p.1.val else 0 := hhw p.1 p.2
    rw [hhw_p]
    by_cases hp : p.1.val + p.2.val = n
    · rw [if_pos hp]
      have hinner : ∀ a : Fin (n + 1),
          (∑ b : Fin (n + 1),
            (if p.1.val + p.2.val = n ∧ a.val + b.val = n then (-1 : ℂ) ^ (p.1.val + a.val) / ↑(n + 1) else 0) *
            (if a.val + b.val = n then (-1 : ℂ) ^ a.val *
              (Real.sqrt (((Nat.factorial (n - a.val) : ℝ) * (Nat.factorial (n - b.val) : ℝ)) /
                ((Nat.factorial a.val : ℝ) * (Nat.factorial b.val : ℝ))) : ℂ) else 0)) =
          (-1 : ℂ) ^ p.1.val / ((n + 1 : ℕ) : ℂ) := by
        intro a
        let b0 : Fin (n + 1) := ⟨n - a.val, by omega⟩
        rw [Finset.sum_eq_single b0]
        · have hab : a.val + b0.val = n := by dsimp [b0]; omega
          have h1 : n - a.val = b0.val := rfl
          have h2 : n - b0.val = a.val := by dsimp [b0]; omega
          rw [if_pos ⟨hp, hab⟩, if_pos hab, h1, h2, mul_comm (Nat.factorial b0.val : ℝ),
            div_self (by positivity), Real.sqrt_one, Complex.ofReal_one, mul_one]
          have hsign : (-1 : ℂ) ^ (p.1.val + a.val) * (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ p.1.val := by
            rw [← pow_add, show p.1.val + a.val + a.val = p.1.val + 2 * a.val by omega,
              pow_add, show (-1 : ℂ) ^ (2 * a.val) = 1 by rw [pow_mul]; norm_num, mul_one]
          rw [div_mul_eq_mul_div, hsign]
        · intro b _ hb
          have hne : a.val + b.val ≠ n := by intro h; apply hb; ext; dsimp [b0]; omega
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn]
    · rw [if_neg hp]
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b _
      simp [hp]
  · rw [if_neg hj]
    -- singletProj n *ᵥ cgVec n ⟨j, r⟩ = 0 for j ≠ 0 because singletProj is orthogonal to V_j!
    -- Even simpler: singletProj n = |0,0⟩⟨0,0| and |0,0⟩ is proportional to cgVec n ⟨0, 0⟩;
    -- since casimir2 is Hermitian and casimir2 *ᵥ |0,0⟩ = 0 while casimir2 *ᵥ cgVec j r = j(j+1) cgVec j r != 0!
    symm
    have hsing_cas : singletProj n * casimir2 n = 0 := by
      have hcas_sing : casimir2 n * singletProj n = 0 := by
        -- Every column of singletProj n is a scalar multiple of hwVec n n!
        have hcol : ∀ q : Site2 n, (fun p => singletProj n p q) =
            (if q.1.val + q.2.val = n then (-1 : ℂ) ^ q.1.val / ((n + 1 : ℕ) : ℂ) else 0) • hwVec n n := by
          intro q; ext p
          simp only [singletProj, hwVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hq : q.1.val + q.2.val = n
          · by_cases hp : p.1.val + p.2.val = n
            · rw [if_pos ⟨hp, hq⟩, if_pos hq, if_pos hp]
              have h1 : n - p.1.val = p.2.val := by omega
              have h2 : n - p.2.val = p.1.val := by omega
              rw [h1, h2, mul_comm (Nat.factorial p.2.val : ℝ), div_self (by positivity),
                Real.sqrt_one, Complex.ofReal_one, mul_one, pow_add]; ring
            · rw [if_neg (fun h => hp h.1), if_pos hq, if_neg hp, mul_zero]
          · rw [if_neg (fun h => hq h.2), if_neg hq, zero_mul]
        ext p q
        have h1 : (casimir2 n * singletProj n) p q = (casimir2 n *ᵥ (fun r => singletProj n r q)) p := rfl
        rw [h1, hcol q, mulVec_smul, casimir2_mulVec_hwVec n n le_rfl]
        simp
      have h := congrArg Matrix.conjTranspose hcas_sing
      have hcH : (casimir2 n)ᴴ = casimir2 n := by
        simp only [casimir2, sq, conjTranspose_add, conjTranspose_mul,
          S2x_conjTranspose, S2y_conjTranspose, S2z_conjTranspose]
      rw [conjTranspose_mul, singletProj_conjTranspose, hcH, conjTranspose_zero] at h
      exact h
    have hmul := congrArg (· *ᵥ cgVec n ⟨j, ⟨r, hr⟩⟩) hsing_cas
    rw [zero_mulVec, ← mulVec_mulVec, casimir2_mulVec_cgVec, mulVec_smul] at hmul
    have hj_ne : ((j.val : ℂ) * ((j.val : ℂ) + 1)) ≠ 0 := by
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => hj (Fin.ext h0))
      apply mul_ne_zero
      · exact Nat.cast_ne_zero.mpr (ne_of_gt hjpos)
      · exact_mod_cast (show (j.val : ℝ) + 1 ≠ 0 by positivity)
    exact (smul_eq_zero.mp hmul).resolve_left hj_ne

/-- **Schur Spectral Decomposition on `V_S ⊗ V_S` (`M00`)**:
Every `SU(2)`-invariant operator `H` on `V_S ⊗ V_S` is uniquely a linear combination
`H = ∑ j, lam j • pairProj n j` of the pair-spin spectral projections `pairProj n j`! -/
theorem su2_invariant2_spectral_decomp (n : ℕ) (H : Matrix (Site2 n) (Site2 n) ℂ)
    (hinv : IsSU2Invariant2 n H) :
    ∃ lam : Fin (n + 1) → ℂ, H = ∑ j : Fin (n + 1), lam j • pairProj n j := by
  rcases (IsSU2Invariant2_iff_pmz n H).mp hinv with ⟨hHp, hHm, hHz⟩
  have hcH : comm H (casimir2 n) = 0 := by
    rw [casimir2_eq_pm]
    have hp : H * S2p n = S2p n * H := sub_eq_zero.mp hHp
    have hm : H * S2m n = S2m n * H := sub_eq_zero.mp hHm
    have hz : H * S2z n = S2z n * H := sub_eq_zero.mp hHz
    rw [comm]; simp only [mul_add, add_mul, sq]
    have h1 : H * (S2m n * S2p n) = (S2m n * S2p n) * H := by
      rw [← Matrix.mul_assoc, hm, Matrix.mul_assoc, hp, ← Matrix.mul_assoc]
    have h2 : H * (S2z n * S2z n) = (S2z n * S2z n) * H := by
      rw [← Matrix.mul_assoc, hz, Matrix.mul_assoc, hz, ← Matrix.mul_assoc]
    rw [h1, h2, hz]; abel
  -- For each j, H *ᵥ hwVec n (n - j) lies in the 1-dimensional (casimir2, S2z) eigenspace of cgVec ⟨j, 0⟩!
  have hli := cgVec_linearIndependent n
  have hspan : Submodule.span ℂ (Set.range (cgVec n)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, card_CGIdx, Module.finrank_pi]
  let B : Module.Basis (CGIdx n) ℂ (Site2 n → ℂ) := Module.Basis.mk hli (le_of_eq hspan.symm)
  have hB_apply : ∀ idx, B idx = cgVec n idx := fun idx => Module.Basis.mk_apply hli _ idx
  -- For each j, let lam j be the ⟨j, 0⟩-coordinate of H *ᵥ cgVec ⟨j, 0⟩ in basis B
  let idx0 : Fin (n + 1) → CGIdx n := fun j => ⟨j, ⟨0, by omega⟩⟩
  let lam : Fin (n + 1) → ℂ := fun j => B.repr (H *ᵥ cgVec n (idx0 j)) (idx0 j)
  have hH_idx0 : ∀ j : Fin (n + 1), H *ᵥ cgVec n (idx0 j) = lam j • cgVec n (idx0 j) := by
    intro j
    set w := H *ᵥ cgVec n (idx0 j)
    have hcas_w : casimir2 n *ᵥ w = (((j.val : ℂ) * ((j.val : ℂ) + 1))) • w := by
      have hc : casimir2 n * H = H * casimir2 n := (sub_eq_zero.mp hcH).symm
      dsimp [w]; rw [mulVec_mulVec, hc, ← mulVec_mulVec, casimir2_mulVec_cgVec, mulVec_smul]
    have hSz_w : S2z n *ᵥ w = (j.val : ℂ) • w := by
      have hc : S2z n * H = H * S2z n := (sub_eq_zero.mp hHz).symm
      dsimp [w]; rw [mulVec_mulVec, hc, ← mulVec_mulVec, S2z_mulVec_cgVec, mulVec_smul]
      simp [idx0]
    have hw_exp : w = ∑ idx : CGIdx n, B.repr w idx • cgVec n idx := by
      conv_lhs => rw [← B.sum_repr w]
      simp_rw [hB_apply]
    -- Show B.repr w idx = 0 for all idx ≠ idx0 j!
    have hcoord0 : ∀ idx : CGIdx n, idx ≠ idx0 j → B.repr w idx = 0 := by
      intro idx hne
      have h1 : ∑ k : CGIdx n, (B.repr w k * (((k.1.val : ℂ) * ((k.1.val : ℂ) + 1)) -
          ((j.val : ℂ) * ((j.val : ℂ) + 1)))) • cgVec n k = 0 := by
        have hLHS : casimir2 n *ᵥ w - (((j.val : ℂ) * ((j.val : ℂ) + 1))) • w = 0 := by
          rw [hcas_w, sub_self]
        conv_lhs at hLHS => rw [hw_exp]
        rw [mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at hLHS
        rw [← hLHS]; apply Finset.sum_congr rfl; intro k _
        rw [mulVec_smul, casimir2_mulVec_cgVec, smul_smul, smul_smul, ← sub_smul]
        congr 1; ring
      have h2 : ∑ k : CGIdx n, (B.repr w k * (((k.1.val : ℂ) - (k.2.val : ℂ)) - (j.val : ℂ))) •
          cgVec n k = 0 := by
        have hLHS : S2z n *ᵥ w - (j.val : ℂ) • w = 0 := by rw [hSz_w, sub_self]
        conv_lhs at hLHS => rw [hw_exp]
        rw [mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at hLHS
        rw [← hLHS]; apply Finset.sum_congr rfl; intro k _
        rw [mulVec_smul, S2z_mulVec_cgVec, smul_smul, smul_smul, ← sub_smul]
        congr 1; ring
      have hlin1 := (linearIndependent_iff'.mp hli Finset.univ _ h1) idx (Finset.mem_univ idx)
      have hlin2 := (linearIndependent_iff'.mp hli Finset.univ _ h2) idx (Finset.mem_univ idx)
      by_cases hj1 : idx.1 = j
      · have hr1 : idx.2.val ≠ 0 := by
          intro hr0; apply hne
          rcases idx with ⟨j', ⟨r', hr'⟩⟩; dsimp at hj1 hr0; subst hj1; subst hr0; rfl
        have hne2 : (((idx.1.val : ℂ) - (idx.2.val : ℂ)) - (j.val : ℂ)) ≠ 0 := by
          have hval : (idx.1.val : ℂ) = (j.val : ℂ) := congrArg (fun x : Fin (n + 1) => (x.val : ℂ)) hj1
          rw [hval]; simp [Nat.cast_ne_zero.mpr hr1]
        exact (mul_eq_zero.mp hlin2).resolve_right hne2
      · have hne1 : (((idx.1.val : ℂ) * ((idx.1.val : ℂ) + 1)) -
            ((j.val : ℂ) * ((j.val : ℂ) + 1))) ≠ 0 := by
          intro h0
          have hre := congrArg Complex.re h0
          simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.add_re,
            Complex.one_re, Complex.natCast_im, Complex.add_im, Complex.one_im, add_zero, mul_zero,
            sub_zero, Complex.zero_re] at hre
          have hnat : idx.1.val * (idx.1.val + 1) = j.val * (j.val + 1) := by
            have : (idx.1.val : ℝ) * ((idx.1.val : ℝ) + 1) = (j.val : ℝ) * ((j.val : ℝ) + 1) := by linarith
            exact_mod_cast this
          exact hj1 (Fin.ext (by nlinarith))
        exact (mul_eq_zero.mp hlin1).resolve_right hne1
    rw [hw_exp, Finset.sum_eq_single (idx0 j)]
    · intro k _ hk; rw [hcoord0 k hk, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Now lower by (S2m n)^r: H *ᵥ cgVec n ⟨j, r⟩ = lam j • cgVec n ⟨j, r⟩!
  refine ⟨lam, ?_⟩
  apply matrix_eq_of_mulVec_cgVec; intro idx
  rcases idx with ⟨j, ⟨r, hr⟩⟩
  have hcomm_pow : ∀ m : ℕ, H * S2m n ^ m = S2m n ^ m * H := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : H * S2m n = S2m n * H := sub_eq_zero.mp hHm
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h1, ← Matrix.mul_assoc]
  have hH_cg : H *ᵥ cgVec n ⟨j, ⟨r, hr⟩⟩ = lam j • cgVec n ⟨j, ⟨r, hr⟩⟩ := by
    have h0 := hH_idx0 j
    dsimp [cgVec, idx0] at h0 ⊢
    simp only [pow_zero, one_mulVec] at h0
    rw [mulVec_mulVec, hcomm_pow r, ← mulVec_mulVec, h0, mulVec_smul]
  rw [hH_cg, sum_mulVec]
  simp_rw [Matrix.smul_mulVec, pairProj_mulVec_cgVec]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; rw [if_neg hk.symm, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end AllSpin
