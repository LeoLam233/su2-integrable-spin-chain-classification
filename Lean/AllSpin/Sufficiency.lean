import AllSpin.Basic
import Mathlib.Tactic

/-!
# Section 6: Sufficiency via Regular Unitary Braided YBE and Direct Algebraic Families
(`AllSpin_Classification_Final.tex`, lines 459–465)

This module formalizes:
1. **Regular Unitary Braided YBE ⇒ RC (`ybe_s2z_implies_rc`, lines 459–464)**:
   For any associative `ℝ`-algebra `R`, expanding the braided Yang-Baxter equation
   `R_A(s) R_B(s + z) R_A(z) = R_B(z) R_A(s + z) R_B(s)` with
   `R_X(u) = 1 + u X + (u²/2) X² + (u³/6) r_X + O(u⁴)` yields at order `s² z` (multiplied by 2):
   `(r_B - r_A) + A³ - B³ + 2ABA - 2BAB - BA² - A²B + AB² + B²A = 0`,
   which is identically `reshetikhinD A B = (B³ - r_B) - (A³ - r_A)` (RC with `E = h³ - r₃`).
2. **Direct self-contained algebraic sufficiency for Families I, IV, and II**:
   - **Family I (Permutation)**: `P² = Q² = 1`, `PQP = QPQ` ⇒ `reshetikhinD P Q = (-2 Q) - (-2 P)`.
   - **Family IV (Singlet projector / Temperley-Lieb)**: `K₁² = K₁`, `K₂² = K₂`,
     `K₁ K₂ K₁ = c K₁`, `K₂ K₁ K₂ = c K₂` ⇒ `reshetikhinD K₁ K₂ = (-2c K₂) - (-2c K₁)`.
   - **Family II (Orthogonal/Symplectic / Brauer algebra)**: `h = P + x K` with
     `σ = (-1)^n`, `d = n + 1`, `x = -2 σ d / (d - 2 σ)` satisfies
     `reshetikhinD (P + x K₁) (Q + x K₂) = (-2 Q + η K₂) - (-2 P + η K₁)` explicitly!
-/

namespace AllSpin

/-! ### Part 1: Regular Unitary Braided YBE ⇒ Reshetikhin Condition (lines 459–464) -/

/-- Exact coefficient of `s² z` in `R_A(s) R_B(s + z) R_A(z) - R_B(z) R_A(s + z) R_B(s)`
for regular unitary expansions `R_X(u) = 1 + u X + (u²/2) X² + (u³/6) r_X + O(u⁴)`. -/
noncomputable def ybeS2ZCoeff {R : Type*} [Ring R] [Algebra ℝ R] (A B rA rB : R) : R :=
  ((1 / 2 : ℝ) • rB + (1 / 2 : ℝ) • (B ^ 2 * A) + A * B ^ 2 +
    A * B * A + (1 / 2 : ℝ) • (A ^ 2 * B) + (1 / 2 : ℝ) • (A ^ 3))
  - ((1 / 2 : ℝ) • rA + A ^ 2 * B + (1 / 2 : ℝ) • (A * B ^ 2) +
    (1 / 2 : ℝ) • (B * A ^ 2) + B * A * B + (1 / 2 : ℝ) • (B ^ 3))

/-- **Paper lines 460–464**:
`2 • ybeS2ZCoeff A B rA rB = reshetikhinD A B - ((B³ - rB) - (A³ - rA))`. -/
theorem two_smul_ybeS2ZCoeff {R : Type*} [Ring R] [Algebra ℝ R] (A B rA rB : R) :
    (2 : ℝ) • ybeS2ZCoeff A B rA rB =
      reshetikhinD A B - ((B ^ 3 - rB) - (A ^ 3 - rA)) := by
  rw [ybeS2ZCoeff, reshetikhinD_expand]
  simp only [smul_sub, smul_add, smul_smul]
  norm_num
  have h2 : ∀ x : R, (2 : ℝ) • x = 2 * x := fun x => by rw [two_smul, two_mul]
  rw [h2 (A * B ^ 2), h2 (A * B * A), h2 (A ^ 2 * B), h2 (B * A * B)]
  noncomm_ring

/-- **Sufficiency from regular unitary braided YBE (lines 459–464)**:
If the `s² z` coefficient of the braided Yang-Baxter difference vanishes,
then `A, B` satisfy the Reshetikhin condition with `E_A = A³ - r_A` and `E_B = B³ - r_B`. -/
theorem ybe_s2z_implies_rc {R : Type*} [Ring R] [Algebra ℝ R] (A B rA rB : R)
    (hYBE : ybeS2ZCoeff A B rA rB = 0) :
    reshetikhinD A B = (B ^ 3 - rB) - (A ^ 3 - rA) := by
  have h := two_smul_ybeS2ZCoeff A B rA rB
  rw [hYBE, smul_zero] at h
  exact sub_eq_zero.mp h.symm

/-! ### Part 2: Direct Algebraic Sufficiency for Families I, IV, and II -/

/-- **Family I (Permutation) sufficiency**:
Any involutive braid generators `P² = Q² = 1`, `P Q P = Q P Q` satisfy RC with `E_12 = -2 P`, `E_23 = -2 Q`. -/
theorem familyI_sufficiency {R : Type*} [Ring R] [Algebra ℝ R] (P Q : R)
    (hP2 : P * P = 1) (hQ2 : Q * Q = 1) (hbraid : P * Q * P = Q * P * Q) :
    reshetikhinD P Q = ((-2 : ℝ) • Q) - ((-2 : ℝ) • P) := by
  rw [reshetikhinD_expand, hbraid, sq, sq, hP2, hQ2, mul_one, one_mul, mul_one, one_mul]
  have hneg : ∀ x : R, (-2 : ℝ) • x = -(2 * x) := fun x => by
    rw [neg_smul, two_smul, two_mul]
  rw [hneg Q, hneg P]
  noncomm_ring

/-- **Family IV (Singlet projector / Temperley-Lieb) sufficiency**:
Any idempotent Temperley-Lieb generators `K₁² = K₁`, `K₂² = K₂`, `K₁ K₂ K₁ = c • K₁`, `K₂ K₁ K₂ = c • K₂`
(with `c = 1 / (n + 1)²` for spin `S = n/2`) satisfy RC with `E = (-2 c) • K`. -/
theorem familyIV_sufficiency {R : Type*} [Ring R] [Algebra ℝ R] (K₁ K₂ : R) (c : ℝ)
    (hK1 : K₁ * K₁ = K₁) (hK2 : K₂ * K₂ = K₂)
    (hTL1 : K₁ * K₂ * K₁ = c • K₁) (hTL2 : K₂ * K₁ * K₂ = c • K₂) :
    reshetikhinD K₁ K₂ = ((-2 * c) • K₂) - ((-2 * c) • K₁) := by
  rw [reshetikhinD_expand, hTL1, hTL2, sq, sq, hK1, hK2]
  have h1 : 2 * (c • K₁) - 2 * (c • K₂) - K₂ * K₁ - K₁ * K₂ + K₁ * K₂ + K₂ * K₁ =
      2 * (c • K₁) - 2 * (c • K₂) := by noncomm_ring
  rw [h1]
  have h2 : ∀ x : R, 2 * (c • x) = (2 * c) • x := fun x => by
    rw [two_mul, mul_smul, two_smul]
  rw [h2 K₁, h2 K₂, show (-2 * c : ℝ) = -(2 * c) by ring, neg_smul, neg_smul]
  abel

/-- **Family II (Orthogonal / Symplectic / Brauer algebra) sufficiency**:
In any `ℝ`-algebra carrying a representation of the Brauer algebra with loop parameter `d = n + 1`
and parity `σ = (-1)^n`, the operator `A = P + x • K₁`, `B = Q + x • K₂` with
`x (d - 2 σ) = -2 σ d` satisfies the Reshetikhin condition
`reshetikhinD A B = (-2 Q + η • K₂) - (-2 P + η • K₁)` explicitly! -/
theorem familyII_sufficiency {R : Type*} [Ring R] [Algebra ℝ R]
    (P Q K₁ K₂ : R) (d σ x : ℝ)
    (hd : d ≠ 0)
    (hx : x * (d - 2 * σ) = -2 * σ * d)
    -- Braid + involution relations
    (hP2 : P * P = 1) (hQ2 : Q * Q = 1) (hbraid : P * Q * P = Q * P * Q)
    -- Temperley-Lieb relations (c = 1/d²)
    (hK1 : K₁ * K₁ = K₁) (hK2 : K₂ * K₂ = K₂)
    (hTL1 : K₁ * K₂ * K₁ = (1 / d ^ 2) • K₁) (hTL2 : K₂ * K₁ * K₂ = (1 / d ^ 2) • K₂)
    -- Brauer mixed relations between P, Q and K₁, K₂
    (hPK1 : P * K₁ = σ • K₁) (hK1P : K₁ * P = σ • K₁)
    (hQK2 : Q * K₂ = σ • K₂) (hK2Q : K₂ * Q = σ • K₂)
    (hPK2P : P * K₂ * P = Q * K₁ * Q)
    (hPQK1 : P * Q * K₁ = K₂ * P * Q)
    (hK1QP : K₁ * Q * P = Q * P * K₂)
    (hPK2K1 : P * K₂ * K₁ = (σ / d) • (Q * K₁))
    (hK1K2P : K₁ * K₂ * P = (σ / d) • (K₁ * Q))
    (hQK1K2 : Q * K₁ * K₂ = (σ / d) • (P * K₂))
    (hK2K1Q : K₂ * K₁ * Q = (σ / d) • (K₂ * P))
    (hK1QK1 : K₁ * Q * K₁ = (1 / d) • K₁)
    (hK2PK2 : K₂ * P * K₂ = (1 / d) • K₂) :
    let η : ℝ := -2 * x * (x ^ 2 / d ^ 2 + x / d + 1)
    reshetikhinD (P + x • K₁) (Q + x • K₂) =
      ((-2 : ℝ) • Q + η • K₂) - ((-2 : ℝ) • P + η • K₁) := by
  intro η
  have hcancel : 2 * x ^ 2 * (σ / d) - x * (x + 2 * σ) = 0 := by
    apply mul_left_cancel₀ hd
    have h1 : d * (2 * x ^ 2 * (σ / d) - x * (x + 2 * σ)) = -x * (x * (d - 2 * σ) + 2 * σ * d) := by
      field_simp [hd]; ring
    rw [h1, hx]; ring
  have h2s : ∀ (c : ℝ) (y : R), 2 * (c • y) = (2 * c) • y := fun c y => by
    rw [two_mul, mul_smul, two_smul]
  have hA2 : (P + x • K₁) ^ 2 = 1 + (x * (x + 2 * σ)) • K₁ := by
    rw [sq, add_mul, mul_add, mul_add, hP2, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hPK1, hK1P, hK1, smul_smul, smul_smul]
    rw [add_assoc, ← add_smul, ← add_smul]
    congr 2; ring
  have hB2 : (Q + x • K₂) ^ 2 = 1 + (x * (x + 2 * σ)) • K₂ := by
    rw [sq, add_mul, mul_add, mul_add, hQ2, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hQK2, hK2Q, hK2, smul_smul, smul_smul]
    rw [add_assoc, ← add_smul, ← add_smul]
    congr 2; ring
  -- Expand ABA and BAB
  have hABA : (P + x • K₁) * (Q + x • K₂) * (P + x • K₁) =
      P * Q * P + x • (P * Q * K₁) + x • (P * K₂ * P) + (x ^ 2 * (σ / d)) • (Q * K₁) +
      x • (K₁ * Q * P) + (x ^ 2 * (1 / d)) • K₁ + (x ^ 2 * (σ / d)) • (K₁ * Q) +
      (x ^ 3 / d ^ 2) • K₁ := by
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul]
    rw [hPK2K1, hK1QK1, hK1K2P, hTL1]
    simp only [smul_smul]
    have h1 : x * x * (σ / d) = x ^ 2 * (σ / d) := by ring
    have h1' : x * x * (1 / d) = x ^ 2 * (1 / d) := by ring
    have h2 : x * (x * x) * (1 / d ^ 2) = x ^ 3 / d ^ 2 := by ring
    rw [h1, h1', h2]
    abel
  have hBAB : (Q + x • K₂) * (P + x • K₁) * (Q + x • K₂) =
      Q * P * Q + x • (Q * P * K₂) + x • (Q * K₁ * Q) + (x ^ 2 * (σ / d)) • (P * K₂) +
      x • (K₂ * P * Q) + (x ^ 2 * (1 / d)) • K₂ + (x ^ 2 * (σ / d)) • (K₂ * P) +
      (x ^ 3 / d ^ 2) • K₂ := by
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul]
    rw [hQK1K2, hK2PK2, hK2K1Q, hTL2]
    simp only [smul_smul]
    have h1 : x * x * (σ / d) = x ^ 2 * (σ / d) := by ring
    have h1' : x * x * (1 / d) = x ^ 2 * (1 / d) := by ring
    have h2 : x * (x * x) * (1 / d ^ 2) = x ^ 3 / d ^ 2 := by ring
    rw [h1, h1', h2]
    abel
  -- Expand BA², A²B, AB², B²A
  set c2 := x * (x + 2 * σ)
  have hBA2 : (Q + x • K₂) * (P + x • K₁) ^ 2 =
      Q + c2 • (Q * K₁) + x • K₂ + (x * c2) • (K₂ * K₁) := by
    rw [hA2]; simp only [add_mul, mul_add, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul, mul_comm c2 x]
    abel
  have hA2B : (P + x • K₁) ^ 2 * (Q + x • K₂) =
      Q + x • K₂ + c2 • (K₁ * Q) + (c2 * x) • (K₁ * K₂) := by
    rw [hA2]; simp only [add_mul, mul_add, one_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul, mul_comm c2 x]
    abel
  have hAB2 : (P + x • K₁) * (Q + x • K₂) ^ 2 =
      P + c2 • (P * K₂) + x • K₁ + (x * c2) • (K₁ * K₂) := by
    rw [hB2]; simp only [add_mul, mul_add, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul, mul_comm c2 x]
    abel
  have hB2A : (Q + x • K₂) ^ 2 * (P + x • K₁) =
      P + x • K₁ + c2 • (K₂ * P) + (c2 * x) • (K₂ * K₁) := by
    rw [hB2]; simp only [add_mul, mul_add, one_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul, mul_comm c2 x]
    abel
  rw [reshetikhinD_expand, hABA, hBAB, hBA2, hA2B, hAB2, hB2A, hbraid, hPK2P, hPQK1, hK1QP]
  simp only [mul_add, h2s, show c2 * x = x * c2 by ring]
  -- Group coefficients of Q*K₁, K₁*Q, P*K₂, K₂*P, P, Q, K₁, K₂
  have h2m : ∀ y : R, 2 * y = (2 : ℝ) • y := fun y => by rw [two_mul, two_smul]
  rw [h2m (Q * P * Q)]
  have hQK1_0 : (2 * (x ^ 2 * (σ / d))) • (Q * K₁) - c2 • (Q * K₁) = 0 := by
    rw [← sub_smul, show 2 * (x ^ 2 * (σ / d)) - c2 = 2 * x ^ 2 * (σ / d) - x * (x + 2 * σ) by ring,
      hcancel, zero_smul]
  have hK1Q_0 : (2 * (x ^ 2 * (σ / d))) • (K₁ * Q) - c2 • (K₁ * Q) = 0 := by
    rw [← sub_smul, show 2 * (x ^ 2 * (σ / d)) - c2 = 2 * x ^ 2 * (σ / d) - x * (x + 2 * σ) by ring,
      hcancel, zero_smul]
  have hPK2_0 : -((2 * (x ^ 2 * (σ / d))) • (P * K₂)) + c2 • (P * K₂) = 0 := by
    rw [← neg_smul, ← add_smul,
      show -(2 * (x ^ 2 * (σ / d))) + c2 = -(2 * x ^ 2 * (σ / d) - x * (x + 2 * σ)) by ring,
      hcancel, neg_zero, zero_smul]
  have hK2P_0 : -((2 * (x ^ 2 * (σ / d))) • (K₂ * P)) + c2 • (K₂ * P) = 0 := by
    rw [← neg_smul, ← add_smul,
      show -(2 * (x ^ 2 * (σ / d))) + c2 = -(2 * x ^ 2 * (σ / d) - x * (x + 2 * σ)) by ring,
      hcancel, neg_zero, zero_smul]
  have hK1_coeff : (2 * (x ^ 2 * (1 / d))) • K₁ + (2 * (x ^ 3 / d ^ 2)) • K₁ + x • K₁ + x • K₁ = (-η) • K₁ := by
    rw [← add_smul, ← add_smul, ← add_smul]; congr 1; simp only [η]; ring
  have hK2_coeff : -((2 * (x ^ 2 * (1 / d))) • K₂ + (2 * (x ^ 3 / d ^ 2)) • K₂ + x • K₂ + x • K₂) = η • K₂ := by
    rw [← add_smul, ← add_smul, ← add_smul, ← neg_smul]; congr 1; simp only [η]; ring
  have hP_coeff : P + P = -((-2 : ℝ) • P) := by
    rw [← two_smul ℝ P, neg_smul, neg_neg]
  have hQ_coeff : -(Q + Q) = (-2 : ℝ) • Q := by
    rw [← two_smul ℝ Q, neg_smul]
  -- Combine all terms via abel!
  have htotal :
      ((2 : ℝ) • (Q * P * Q) + (2 * x) • (K₂ * P * Q) + (2 * x) • (Q * K₁ * Q) +
        (2 * (x ^ 2 * (σ / d))) • (Q * K₁) + (2 * x) • (Q * P * K₂) +
        (2 * (x ^ 2 * (1 / d))) • K₁ + (2 * (x ^ 2 * (σ / d))) • (K₁ * Q) +
        (2 * (x ^ 3 / d ^ 2)) • K₁) -
      ((2 : ℝ) • (Q * P * Q) + (2 * x) • (Q * P * K₂) + (2 * x) • (Q * K₁ * Q) +
        (2 * (x ^ 2 * (σ / d))) • (P * K₂) + (2 * x) • (K₂ * P * Q) +
        (2 * (x ^ 2 * (1 / d))) • K₂ + (2 * (x ^ 2 * (σ / d))) • (K₂ * P) +
        (2 * (x ^ 3 / d ^ 2)) • K₂) -
      (Q + c2 • (Q * K₁) + x • K₂ + (x * c2) • (K₂ * K₁)) -
      (Q + x • K₂ + c2 • (K₁ * Q) + (x * c2) • (K₁ * K₂)) +
      (P + c2 • (P * K₂) + x • K₁ + (x * c2) • (K₁ * K₂)) +
      (P + x • K₁ + c2 • (K₂ * P) + (x * c2) • (K₂ * K₁)) =
      ((2 * (x ^ 2 * (σ / d))) • (Q * K₁) - c2 • (Q * K₁)) +
      ((2 * (x ^ 2 * (σ / d))) • (K₁ * Q) - c2 • (K₁ * Q)) +
      (-((2 * (x ^ 2 * (σ / d))) • (P * K₂)) + c2 • (P * K₂)) +
      (-((2 * (x ^ 2 * (σ / d))) • (K₂ * P)) + c2 • (K₂ * P)) +
      (P + P) + (-(Q + Q)) +
      ((2 * (x ^ 2 * (1 / d))) • K₁ + (2 * (x ^ 3 / d ^ 2)) • K₁ + x • K₁ + x • K₁) +
      (-((2 * (x ^ 2 * (1 / d))) • K₂ + (2 * (x ^ 3 / d ^ 2)) • K₂ + x • K₂ + x • K₂)) := by
    abel
  rw [htotal, hQK1_0, hK1Q_0, hPK2_0, hK2P_0, hP_coeff, hQ_coeff, hK1_coeff, hK2_coeff]
  simp only [neg_smul]
  abel

end AllSpin
