import AllSpin.BlockAlgebra
import Mathlib.Tactic

/-!
# Section 5: Rigidity of the Permutation Prefix (`AllSpin_Classification_Final.tex`, lines 231–438)

This module formalizes the entire permutation branch of Theorem 1:
- **Section 5.1 (P01)**: Six-vector orbit Gram matrix `orbitGram`, formal coefficient multiplication
  `(Φ M Φᵀ)(Φ N Φᵀ) = Φ (M G N) Φᵀ`, and the exact formal coefficient matrix `orbitD` of
  `D(A, B) - D(P, Q)` with entries `a_u`, `b_u`, `e_u` (eqs. (7)–(9)).
- **Section 5.2 (P02)**: First deviation `x = 2 / (σ (2t - 1))`, `η = -2 x (t² x² + t σ x + 1)`
  (eq. (10)), terminal `k = n` yielding Family II, and `k ≥ 4, m ≥ 1` six-vector independence
  contradiction (`y = 0` and `-q = t`, contradicting `q/t < -1`).
- **Section 5.3 (P03)**: Degenerate `k = 3` deviation (`u₀ + u₁ + u₂ = 0`, five-vector independence,
  `y = 0`, prefix `(0, 1, 0, d, 0)` with `d = n / (5n - 6)`, eq. (11)), and `n = 4` elimination via
  `n4_J1_reflection_contradiction`.
- **Section 5.4 (P04)**: Block-5 sign representation (`n ≥ 5`): `C = -I/2 + (3/2) s sᵀ`,
  `T H T = 0` and `T K T = 0`, Vandermonde `X ∈ {1, d}`, `Y = -X³/2`, and weighted-mean identity
  `3 μ = 2(1 + d)` forcing `n = 6, a₅ = 1, e₅ = -1/2`.
- **Section 5.5 (P05)**: Final singlet channel at `n = 6` via test vectors `f, z`, yielding
  `-(27/28)(3y + 7) = 0`, `y = -7/3`, `a₆ = 7/6`, and affine equivalence to Family V.
-/

namespace AllSpin

open Matrix BigOperators Finset

/-! ### Section 5.1: Six-Vector Orbit Coefficient Identity -/

/-- The 6×6 Gram matrix `G(α, β, c)` of the two cyclic orbits `(u₀, u₁, u₂, w₀, w₁, w₂)` (eq. (7)). -/
def orbitGram (α β c : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, α, α, 0, c, -c;
     α, 1, α, -c, 0, c;
     α, α, 1, c, -c, 0;
     0, -c, c, 1, β, β;
     c, 0, -c, β, 1, β;
     -c, c, 0, β, β, 1]

/-- Signed permutation matrix of `P` on the 6-vector orbit `(u₀, u₁, u₂, w₀, w₁, w₂)`. -/
def orbitP (σ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![σ, 0, 0, 0, 0, 0;
     0, 0, σ, 0, 0, 0;
     0, σ, 0, 0, 0, 0;
     0, 0, 0, -σ, 0, 0;
     0, 0, 0, 0, 0, -σ;
     0, 0, 0, 0, -σ, 0]

/-- Signed permutation matrix of `Q` on the 6-vector orbit `(u₀, u₁, u₂, w₀, w₁, w₂)`. -/
def orbitQ (σ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, σ, 0, 0, 0;
     0, σ, 0, 0, 0, 0;
     σ, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -σ;
     0, 0, 0, 0, -σ, 0;
     0, 0, 0, -σ, 0, 0]

/-- Coefficient matrix of `U = x |u₀⟩⟨u₀| + y |w₀⟩⟨w₀|`. -/
def orbitU (x y : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  diagonal ![x, 0, 0, y, 0, 0]

/-- Coefficient matrix of `V = x |u₁⟩⟨u₁| + y |w₁⟩⟨w₁|`. -/
def orbitV (x y : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  diagonal ![0, x, 0, 0, y, 0]

lemma orbitP_transpose (σ : ℝ) : (orbitP σ)ᵀ = orbitP σ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [orbitP]

lemma orbitQ_transpose (σ : ℝ) : (orbitQ σ)ᵀ = orbitQ σ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [orbitQ]

/-- Exact formal coefficient matrix `D` of `reshetikhinD (P + U) (Q + V) - reshetikhinD P Q`
using `(Φ M Φᵀ)(Φ N Φᵀ) = Φ (M G N) Φᵀ`. -/
def orbitD (σ α β c x y : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let G := orbitGram α β c
  let p := orbitP σ
  let q := orbitQ σ
  let u := orbitU x y
  let v := orbitV x y
  let du2 := p * u + u * p + u * G * u
  let dv2 := q * v + v * q + v * G * v
  (2 : ℝ) • (p * q * u + p * v * p + p * v * G * u + u * q * p + u * q * G * u +
      u * G * v * p + u * G * v * G * u)
  - (2 : ℝ) • (q * p * v + q * u * q + q * u * G * v + v * p * q + v * p * G * v +
      v * G * u * q + v * G * u * G * v)
  - (q * du2 + v + v * G * du2)
  - (du2 * q + v + du2 * G * v)
  + (p * dv2 + u + u * G * dv2)
  + (dv2 * p + u + dv2 * G * u)

/-- Paper eq. (8): `a_u`, `b_u`, `e_u`. -/
def coeffAu (σ α c x y : ℝ) : ℝ := 2 * x * (α ^ 2 * x ^ 2 + α * σ * x + c ^ 2 * x * y + 1)
def coeffBu (σ α x : ℝ) : ℝ := x * (σ * x * (2 * α - 1) - 2)
def coeffEu (σ c x y : ℝ) : ℝ := -2 * c * σ * x * y

-- Clean entrywise helpers for `orbitP`, `orbitQ`, `diagonal`
private lemma orbitP_mul_apply (σ : ℝ) (M : Matrix (Fin 6) (Fin 6) ℝ) (i j : Fin 6) :
    (orbitP σ * M) i j =
      ![σ * M 0 j, σ * M 2 j, σ * M 1 j, -σ * M 3 j, -σ * M 5 j, -σ * M 4 j] i := by
  fin_cases i <;> simp [orbitP, mul_apply, Fin.sum_univ_six]

private lemma orbitQ_mul_apply (σ : ℝ) (M : Matrix (Fin 6) (Fin 6) ℝ) (i j : Fin 6) :
    (orbitQ σ * M) i j =
      ![σ * M 2 j, σ * M 1 j, σ * M 0 j, -σ * M 5 j, -σ * M 4 j, -σ * M 3 j] i := by
  fin_cases i <;> simp [orbitQ, mul_apply, Fin.sum_univ_six]

private lemma orbit_du2_eq (σ α β c x y : ℝ) :
    orbitP σ * orbitU x y + orbitU x y * orbitP σ + orbitU x y * orbitGram α β c * orbitU x y =
      diagonal ![x * (x + 2 * σ), 0, 0, y * (y - 2 * σ), 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orbitP, orbitU, orbitGram, mul_apply, vecMul, dotProduct, Fin.sum_univ_six] <;> ring

private lemma orbit_dv2_eq (σ α β c x y : ℝ) :
    orbitQ σ * orbitV x y + orbitV x y * orbitQ σ + orbitV x y * orbitGram α β c * orbitV x y =
      diagonal ![0, x * (x + 2 * σ), 0, 0, y * (y - 2 * σ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orbitQ, orbitV, orbitGram, mul_apply, vecMul, dotProduct, Fin.sum_univ_six] <;> ring

private lemma mul_diag_mul_apply (v : Fin 6 → ℝ) (M N : Matrix (Fin 6) (Fin 6) ℝ) (i j : Fin 6) :
    (M * (diagonal v * N)) i j = ∑ k : Fin 6, M i k * (v k * N k j) := by
  rw [mul_apply]; simp [Matrix.diagonal_mul]

private lemma orbitD_simplified (σ α β c x y : ℝ) :
    let G := orbitGram α β c
    let p := orbitP σ
    let q := orbitQ σ
    let u := orbitU x y
    let v := orbitV x y
    let du2 := diagonal ![x * (x + 2 * σ), 0, 0, y * (y - 2 * σ), 0, 0]
    let dv2 := diagonal ![0, x * (x + 2 * σ), 0, 0, y * (y - 2 * σ), 0]
    orbitD σ α β c x y =
      (2 : ℝ) • (p * (q * u) + p * (v * p) + p * (v * (G * u)) + u * (q * p) + u * (q * (G * u)) +
          u * (G * (v * p)) + u * (G * (v * (G * u))))
      - (2 : ℝ) • (q * (p * v) + q * (u * q) + q * (u * (G * v)) + v * (p * q) + v * (p * (G * v)) +
          v * (G * (u * q)) + v * (G * (u * (G * v))))
      - (q * du2 + v + v * (G * du2))
      - (du2 * q + v + du2 * (G * v))
      + (p * dv2 + u + u * (G * dv2))
      + (dv2 * p + u + dv2 * (G * u)) := by
  dsimp only [orbitD]
  rw [orbit_du2_eq, orbit_dv2_eq]
  simp only [Matrix.mul_assoc]

/-- Exact entries of `D_uu` and `(D_uw)_{•, 2}` in eq. (9). -/
theorem orbitD_entries (σ α β c x y : ℝ) (hσ : σ ^ 2 = 1) :
    orbitD σ α β c x y 0 0 = coeffAu σ α c x y ∧
    orbitD σ α β c x y 0 1 = 0 ∧
    orbitD σ α β c x y 0 2 = coeffBu σ α x ∧
    orbitD σ α β c x y 1 0 = 0 ∧
    orbitD σ α β c x y 1 1 = -coeffAu σ α c x y ∧
    orbitD σ α β c x y 1 2 = -coeffBu σ α x ∧
    orbitD σ α β c x y 2 0 = coeffBu σ α x ∧
    orbitD σ α β c x y 2 1 = -coeffBu σ α x ∧
    orbitD σ α β c x y 2 2 = 0 ∧
    orbitD σ α β c x y 0 5 = coeffEu σ c x y ∧
    orbitD σ α β c x y 1 5 = coeffEu σ c x y ∧
    orbitD σ α β c x y 2 5 = 0 := by
  rw [orbitD_simplified]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [orbitU, orbitV, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      orbitP_mul_apply, orbitQ_mul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      mul_diag_mul_apply, Fin.sum_univ_six,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [orbitP, orbitQ, orbitGram, coeffAu, coeffBu, coeffEu, diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
    try (rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> ring)

/-- When `y = 0`, `orbitD` is supported purely on the `u`-orbit (`0, 1, 2`). -/
theorem orbitD_y_zero_support (σ α β c x : ℝ) (i j : Fin 6) (h : 3 ≤ i.val ∨ 3 ≤ j.val) :
    orbitD σ α β c x 0 i j = 0 := by
  rw [orbitD_simplified]
  fin_cases i <;> fin_cases j <;> simp at h <;>
  · simp only [orbitU, orbitV, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      orbitP_mul_apply, orbitQ_mul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      mul_diag_mul_apply, Fin.sum_univ_six,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [orbitP, orbitQ, orbitGram, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

/-- Any quadratic form `Φ * M * Φᵀ` expands as a sum of outer products of the columns of `Φ`. -/
lemma mul_outer_sum {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    Φ * M * Φᵀ = ∑ i : Fin m, ∑ j : Fin m, M i j • outer (fun r => Φ r i) (fun r => Φ r j) := by
  ext r s
  simp only [mul_apply, transpose_apply, Matrix.sum_apply, Matrix.smul_apply, outer,
    Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- A six-vector orbit configuration in `ℝ^d` with signed permutation actions of `P, Q`. -/
structure OrbitConfig (d : ℕ) (σ α β c : ℝ) where
  P : Matrix (Fin d) (Fin d) ℝ
  Q : Matrix (Fin d) (Fin d) ℝ
  Φ : Matrix (Fin d) (Fin 6) ℝ
  hσ : σ ^ 2 = 1
  hP_sq : P * P = 1
  hQ_sq : Q * Q = 1
  hP_symm : Pᵀ = P
  hQ_symm : Qᵀ = Q
  hgram : Φᵀ * Φ = orbitGram α β c
  hPΦ : P * Φ = Φ * orbitP σ
  hQΦ : Q * Φ = Φ * orbitQ σ

lemma OrbitConfig.ΦP {d : ℕ} {σ α β c : ℝ} (cfg : OrbitConfig d σ α β c) :
    cfg.Φᵀ * cfg.P = orbitP σ * cfg.Φᵀ := by
  have h := congrArg Matrix.transpose cfg.hPΦ
  rw [transpose_mul, transpose_mul, cfg.hP_symm, orbitP_transpose] at h
  exact h

lemma OrbitConfig.ΦQ {d : ℕ} {σ α β c : ℝ} (cfg : OrbitConfig d σ α β c) :
    cfg.Φᵀ * cfg.Q = orbitQ σ * cfg.Φᵀ := by
  have h := congrArg Matrix.transpose cfg.hQΦ
  rw [transpose_mul, transpose_mul, cfg.hQ_symm, orbitQ_transpose] at h
  exact h

/-- **Orbit coefficient identity (eq. (7))**:
For `A = P + Φ U Φᵀ` and `B = Q + Φ V Φᵀ`,
`reshetikhinD A B - reshetikhinD P Q = Φ * orbitD σ α β c x y * Φᵀ`. -/
theorem OrbitConfig.reshetikhinD_sub {d : ℕ} {σ α β c : ℝ} (cfg : OrbitConfig d σ α β c) (x y : ℝ) :
    let U := cfg.Φ * orbitU x y * cfg.Φᵀ
    let V := cfg.Φ * orbitV x y * cfg.Φᵀ
    reshetikhinD (cfg.P + U) (cfg.Q + V) - reshetikhinD cfg.P cfg.Q =
      cfg.Φ * orbitD σ α β c x y * cfg.Φᵀ := by
  intro U V
  set P := cfg.P
  set Q := cfg.Q
  set Φ := cfg.Φ
  set G := orbitGram α β c
  set p := orbitP σ
  set q := orbitQ σ
  set u := orbitU x y
  set v := orbitV x y
  have hΦG : Φᵀ * Φ = G := cfg.hgram
  have hPΦ : P * Φ = Φ * p := cfg.hPΦ
  have hQΦ : Q * Φ = Φ * q := cfg.hQΦ
  have hΦP : Φᵀ * P = p * Φᵀ := cfg.ΦP
  have hΦQ : Φᵀ * Q = q * Φᵀ := cfg.ΦQ
  have hP2 : P * P = 1 := cfg.hP_sq
  have hQ2 : Q * Q = 1 := cfg.hQ_sq
  have hmul : ∀ M N : Matrix (Fin 6) (Fin 6) ℝ,
      (Φ * M * Φᵀ) * (Φ * N * Φᵀ) = Φ * (M * G * N) * Φᵀ := fun M N => by
    calc (Φ * M * Φᵀ) * (Φ * N * Φᵀ)
        = Φ * M * (Φᵀ * Φ) * N * Φᵀ := by simp only [Matrix.mul_assoc]
      _ = Φ * (M * G * N) * Φᵀ := by rw [hΦG]; simp only [Matrix.mul_assoc]
  have hPl : ∀ M : Matrix (Fin 6) (Fin 6) ℝ, P * (Φ * M * Φᵀ) = Φ * (p * M) * Φᵀ := fun M => by
    calc P * (Φ * M * Φᵀ) = (P * Φ) * M * Φᵀ := by simp only [Matrix.mul_assoc]
      _ = Φ * (p * M) * Φᵀ := by rw [hPΦ]; simp only [Matrix.mul_assoc]
  have hPr : ∀ M : Matrix (Fin 6) (Fin 6) ℝ, (Φ * M * Φᵀ) * P = Φ * (M * p) * Φᵀ := fun M => by
    calc (Φ * M * Φᵀ) * P = Φ * M * (Φᵀ * P) := by simp only [Matrix.mul_assoc]
      _ = Φ * (M * p) * Φᵀ := by rw [hΦP]; simp only [Matrix.mul_assoc]
  have hQl : ∀ M : Matrix (Fin 6) (Fin 6) ℝ, Q * (Φ * M * Φᵀ) = Φ * (q * M) * Φᵀ := fun M => by
    calc Q * (Φ * M * Φᵀ) = (Q * Φ) * M * Φᵀ := by simp only [Matrix.mul_assoc]
      _ = Φ * (q * M) * Φᵀ := by rw [hQΦ]; simp only [Matrix.mul_assoc]
  have hQr : ∀ M : Matrix (Fin 6) (Fin 6) ℝ, (Φ * M * Φᵀ) * Q = Φ * (M * q) * Φᵀ := fun M => by
    calc (Φ * M * Φᵀ) * Q = Φ * M * (Φᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = Φ * (M * q) * Φᵀ := by rw [hΦQ]; simp only [Matrix.mul_assoc]
  have hadd : ∀ M N : Matrix (Fin 6) (Fin 6) ℝ,
      Φ * M * Φᵀ + Φ * N * Φᵀ = Φ * (M + N) * Φᵀ := fun M N => by
    exact (by rw [Matrix.mul_add, Matrix.add_mul] : Φ * (M + N) * Φᵀ = _).symm
  have hsub : ∀ M N : Matrix (Fin 6) (Fin 6) ℝ,
      Φ * M * Φᵀ - Φ * N * Φᵀ = Φ * (M - N) * Φᵀ := fun M N => by
    exact (by rw [Matrix.mul_sub, Matrix.sub_mul] : Φ * (M - N) * Φᵀ = _).symm
  have hsmul : ∀ (r : ℝ) (M : Matrix (Fin 6) (Fin 6) ℝ),
      r • (Φ * M * Φᵀ) = Φ * (r • M) * Φᵀ := fun r M => by
    exact (by rw [Matrix.mul_smul, Matrix.smul_mul] : Φ * (r • M) * Φᵀ = _).symm
  have hPU2 : (P + U) ^ 2 = 1 + Φ * (p * u + u * p + u * G * u) * Φᵀ := by
    rw [sq, add_mul, mul_add, mul_add, hP2]
    change 1 + P * (Φ * u * Φᵀ) + ((Φ * u * Φᵀ) * P + (Φ * u * Φᵀ) * (Φ * u * Φᵀ)) = _
    rw [hPl, hPr, hmul, add_assoc 1, hadd, hadd, add_assoc]
  have hQV2 : (Q + V) ^ 2 = 1 + Φ * (q * v + v * q + v * G * v) * Φᵀ := by
    rw [sq, add_mul, mul_add, mul_add, hQ2]
    change 1 + Q * (Φ * v * Φᵀ) + ((Φ * v * Φᵀ) * Q + (Φ * v * Φᵀ) * (Φ * v * Φᵀ)) = _
    rw [hQl, hQr, hmul, add_assoc 1, hadd, hadd, add_assoc]
  set du2 := p * u + u * p + u * G * u
  set dv2 := q * v + v * q + v * G * v
  have ht1 : (P + U) * (Q + V) * (P + U) - P * Q * P =
      Φ * (p * q * u + p * v * p + p * v * G * u + u * q * p + u * q * G * u +
        u * G * v * p + u * G * v * G * u) * Φᵀ := by
    have hexp : (P + U) * (Q + V) * (P + U) - P * Q * P =
        P * (Q * U) + P * (V * P) + P * (V * U) + (U * Q) * P + (U * Q) * U +
        (U * V) * P + (U * V) * U := by noncomm_ring
    rw [hexp]
    have e1 : P * (Q * U) = Φ * (p * q * u) * Φᵀ := by
      change P * (Q * (Φ * u * Φᵀ)) = _; rw [hQl, hPl]; simp only [Matrix.mul_assoc]
    have e2 : P * (V * P) = Φ * (p * v * p) * Φᵀ := by
      change P * ((Φ * v * Φᵀ) * P) = _; rw [hPr, hPl]; simp only [Matrix.mul_assoc]
    have e3 : P * (V * U) = Φ * (p * v * G * u) * Φᵀ := by
      change P * ((Φ * v * Φᵀ) * (Φ * u * Φᵀ)) = _; rw [hmul, hPl]; simp only [Matrix.mul_assoc]
    have e4 : (U * Q) * P = Φ * (u * q * p) * Φᵀ := by
      change ((Φ * u * Φᵀ) * Q) * P = _; rw [hQr, hPr, Matrix.mul_assoc]
    have e5 : (U * Q) * U = Φ * (u * q * G * u) * Φᵀ := by
      change ((Φ * u * Φᵀ) * Q) * (Φ * u * Φᵀ) = _; rw [hQr, hmul, Matrix.mul_assoc]
    have e6 : (U * V) * P = Φ * (u * G * v * p) * Φᵀ := by
      change ((Φ * u * Φᵀ) * (Φ * v * Φᵀ)) * P = _; rw [hmul, hPr, Matrix.mul_assoc]
    have e7 : (U * V) * U = Φ * (u * G * v * G * u) * Φᵀ := by
      change ((Φ * u * Φᵀ) * (Φ * v * Φᵀ)) * (Φ * u * Φᵀ) = _; rw [hmul, hmul, Matrix.mul_assoc]
    rw [e1, e2, e3, e4, e5, e6, e7, hadd, hadd, hadd, hadd, hadd, hadd]
  have ht2 : (Q + V) * (P + U) * (Q + V) - Q * P * Q =
      Φ * (q * p * v + q * u * q + q * u * G * v + v * p * q + v * p * G * v +
        v * G * u * q + v * G * u * G * v) * Φᵀ := by
    have hexp : (Q + V) * (P + U) * (Q + V) - Q * P * Q =
        Q * (P * V) + Q * (U * Q) + Q * (U * V) + (V * P) * Q + (V * P) * V +
        (V * U) * Q + (V * U) * V := by noncomm_ring
    rw [hexp]
    have e1 : Q * (P * V) = Φ * (q * p * v) * Φᵀ := by
      change Q * (P * (Φ * v * Φᵀ)) = _; rw [hPl, hQl]; simp only [Matrix.mul_assoc]
    have e2 : Q * (U * Q) = Φ * (q * u * q) * Φᵀ := by
      change Q * ((Φ * u * Φᵀ) * Q) = _; rw [hQr, hQl]; simp only [Matrix.mul_assoc]
    have e3 : Q * (U * V) = Φ * (q * u * G * v) * Φᵀ := by
      change Q * ((Φ * u * Φᵀ) * (Φ * v * Φᵀ)) = _; rw [hmul, hQl]; simp only [Matrix.mul_assoc]
    have e4 : (V * P) * Q = Φ * (v * p * q) * Φᵀ := by
      change ((Φ * v * Φᵀ) * P) * Q = _; rw [hPr, hQr, Matrix.mul_assoc]
    have e5 : (V * P) * V = Φ * (v * p * G * v) * Φᵀ := by
      change ((Φ * v * Φᵀ) * P) * (Φ * v * Φᵀ) = _; rw [hPr, hmul, Matrix.mul_assoc]
    have e6 : (V * U) * Q = Φ * (v * G * u * q) * Φᵀ := by
      change ((Φ * v * Φᵀ) * (Φ * u * Φᵀ)) * Q = _; rw [hmul, hQr, Matrix.mul_assoc]
    have e7 : (V * U) * V = Φ * (v * G * u * G * v) * Φᵀ := by
      change ((Φ * v * Φᵀ) * (Φ * u * Φᵀ)) * (Φ * v * Φᵀ) = _; rw [hmul, hmul, Matrix.mul_assoc]
    rw [e1, e2, e3, e4, e5, e6, e7, hadd, hadd, hadd, hadd, hadd, hadd]
  have ht3 : (Q + V) * (P + U) ^ 2 - Q * P ^ 2 = Φ * (q * du2 + v + v * G * du2) * Φᵀ := by
    rw [hPU2, sq, hP2, mul_one]
    have hexp : (Q + V) * (1 + Φ * du2 * Φᵀ) - Q =
        Q * (Φ * du2 * Φᵀ) + V + V * (Φ * du2 * Φᵀ) := by noncomm_ring
    rw [hexp]
    change Q * (Φ * du2 * Φᵀ) + Φ * v * Φᵀ + (Φ * v * Φᵀ) * (Φ * du2 * Φᵀ) = _
    rw [hQl, hmul, hadd, hadd]
  have ht4 : (P + U) ^ 2 * (Q + V) - P ^ 2 * Q = Φ * (du2 * q + v + du2 * G * v) * Φᵀ := by
    rw [hPU2, sq, hP2, one_mul]
    have hexp : (1 + Φ * du2 * Φᵀ) * (Q + V) - Q =
        (Φ * du2 * Φᵀ) * Q + V + (Φ * du2 * Φᵀ) * V := by noncomm_ring
    rw [hexp]
    change (Φ * du2 * Φᵀ) * Q + Φ * v * Φᵀ + (Φ * du2 * Φᵀ) * (Φ * v * Φᵀ) = _
    rw [hQr, hmul, hadd, hadd]
  have ht5 : (P + U) * (Q + V) ^ 2 - P * Q ^ 2 = Φ * (p * dv2 + u + u * G * dv2) * Φᵀ := by
    rw [hQV2, sq, hQ2, mul_one]
    have hexp : (P + U) * (1 + Φ * dv2 * Φᵀ) - P =
        P * (Φ * dv2 * Φᵀ) + U + U * (Φ * dv2 * Φᵀ) := by noncomm_ring
    rw [hexp]
    change P * (Φ * dv2 * Φᵀ) + Φ * u * Φᵀ + (Φ * u * Φᵀ) * (Φ * dv2 * Φᵀ) = _
    rw [hPl, hmul, hadd, hadd]
  have ht6 : (Q + V) ^ 2 * (P + U) - Q ^ 2 * P = Φ * (dv2 * p + u + dv2 * G * u) * Φᵀ := by
    rw [hQV2, sq, hQ2, one_mul]
    have hexp : (1 + Φ * dv2 * Φᵀ) * (P + U) - P =
        (Φ * dv2 * Φᵀ) * P + U + (Φ * dv2 * Φᵀ) * U := by noncomm_ring
    rw [hexp]
    change (Φ * dv2 * Φᵀ) * P + Φ * u * Φᵀ + (Φ * dv2 * Φᵀ) * (Φ * u * Φᵀ) = _
    rw [hPr, hmul, hadd, hadd]
  have hcomb : reshetikhinD (P + U) (Q + V) - reshetikhinD P Q =
      (2 : ℝ) • ((P + U) * (Q + V) * (P + U) - P * Q * P)
      - (2 : ℝ) • ((Q + V) * (P + U) * (Q + V) - Q * P * Q)
      - ((Q + V) * (P + U) ^ 2 - Q * P ^ 2)
      - ((P + U) ^ 2 * (Q + V) - P ^ 2 * Q)
      + ((P + U) * (Q + V) ^ 2 - P * Q ^ 2)
      + ((Q + V) ^ 2 * (P + U) - Q ^ 2 * P) := by
    rw [reshetikhinD_expand, reshetikhinD_expand]
    ext i j
    simp only [two_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hcomb, ht1, ht2, ht3, ht4, ht5, ht6, hsmul, hsmul, hsub, hsub, hsub, hadd, hadd]
  rfl

/-- Base permutation identity: if `P² = Q² = 1` and `PQP = QPQ`, then `reshetikhinD P Q = 2(P - Q)`. -/
lemma reshetikhinD_braid {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℝ)
    (hP2 : P * P = 1) (hQ2 : Q * Q = 1) (hbraid : P * Q * P = Q * P * Q) :
    reshetikhinD P Q = (2 : ℝ) • (P - Q) := by
  rw [reshetikhinD_expand, hbraid, sq, sq, hP2, hQ2, mul_one, one_mul, mul_one, one_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ### Section 5.2: First Deviation and Next-Block Contradiction -/

/-- Linear independence of a 3-vector equicorrelated orbit when `-1/2 < α < 1`. -/
lemma orbit3_linearIndependent {d : ℕ} (u : Fin 3 → (Fin d → ℝ)) (α : ℝ)
    (hα1 : -1 / 2 < α) (hα2 : α < 1)
    (hgram : ∀ i j : Fin 3, u i ⬝ᵥ u j = if i = j then 1 else α) :
    LinearIndependent ℝ u := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hdot : ∀ i : Fin 3, ∑ j : Fin 3, c j * (u i ⬝ᵥ u j) = 0 := by
    intro i
    have h1 : u i ⬝ᵥ (∑ j : Fin 3, c j • u j) = 0 := by rw [hc, dotProduct_zero]
    rw [dotProduct_sum] at h1
    simpa [dotProduct_smul, smul_eq_mul, mul_comm] using h1
  have h0 := hdot 0
  have h1 := hdot 1
  have h2 := hdot 2
  simp only [Fin.sum_univ_three, hgram] at h0 h1 h2
  norm_num at h0 h1 h2
  have hsum : (1 + 2 * α) * (c 0 + c 1 + c 2) = 0 := by linarith
  have hcsum : c 0 + c 1 + c 2 = 0 := (mul_eq_zero.mp hsum).resolve_left (by linarith)
  have hc0 : (1 - α) * c 0 = 0 := by nlinarith
  have hc1 : (1 - α) * c 1 = 0 := by nlinarith
  have hc2 : (1 - α) * c 2 = 0 := by nlinarith
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp hc0).resolve_left (by linarith)
  · exact (mul_eq_zero.mp hc1).resolve_left (by linarith)
  · exact (mul_eq_zero.mp hc2).resolve_left (by linarith)

/-- **First deviation formula (eq. (10))**:
In block `k ≥ 3` with `α = t`, `|t| < 1/2`, and `x ≠ 0`, the residual RC equation
`reshetikhinD (P + U) (Q + V) - reshetikhinD P Q = η • (|u₁⟩⟨u₁| - |u₀⟩⟨u₀|)`
forces `x = 2 / (σ (2t - 1))` and `η = -2 x (t² x² + t σ x + 1)`. -/
theorem first_deviation_formula {d : ℕ} {σ t β c : ℝ} (cfg : OrbitConfig d σ t β c)
    (ht1 : -1 / 2 < t) (ht2 : t < 1 / 2) (x η : ℝ) (hx : x ≠ 0)
    (hres : reshetikhinD (cfg.P + cfg.Φ * orbitU x 0 * cfg.Φᵀ)
                         (cfg.Q + cfg.Φ * orbitV x 0 * cfg.Φᵀ) -
            reshetikhinD cfg.P cfg.Q =
            η • (outer (fun r => cfg.Φ r 1) (fun r => cfg.Φ r 1) -
                 outer (fun r => cfg.Φ r 0) (fun r => cfg.Φ r 0))) :
    x = 2 / (σ * (2 * t - 1)) ∧ η = -2 * x * (t ^ 2 * x ^ 2 + t * σ * x + 1) := by
  have hD := cfg.reshetikhinD_sub x 0
  dsimp only at hD
  rw [hD] at hres
  let u : Fin 3 → (Fin d → ℝ) := fun i r => cfg.Φ r ⟨i.val, by omega⟩
  have hu_gram : ∀ i j : Fin 3, u i ⬝ᵥ u j = if i = j then 1 else t := by
    intro i j
    have hg := congrFun (congrFun cfg.hgram ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
    simp only [mul_apply, transpose_apply, orbitGram, Matrix.of_apply] at hg
    change ∑ r : Fin d, cfg.Φ r ⟨i.val, _⟩ * cfg.Φ r ⟨j.val, _⟩ = _
    rw [hg]
    fin_cases i <;> fin_cases j <;> simp
  have hu_indep : LinearIndependent ℝ u := orbit3_linearIndependent u t ht1 (by linarith) hu_gram
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => orbitD σ t β c x 0 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  let R : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => if i = 1 ∧ j = 1 then η else if i = 0 ∧ j = 0 then -η else 0
  have hMR : ∑ i : Fin 3, ∑ j : Fin 3, (M i j - R i j) • outer (u i) (u j) = 0 := by
    have hLHS : cfg.Φ * orbitD σ t β c x 0 * cfg.Φᵀ =
        ∑ i : Fin 3, ∑ j : Fin 3, M i j • outer (u i) (u j) := by
      rw [mul_outer_sum]
      have hz := orbitD_y_zero_support σ t β c x
      simp only [Fin.sum_univ_six, Fin.sum_univ_three,
        hz 0 3 (by decide), hz 0 4 (by decide), hz 0 5 (by decide),
        hz 1 3 (by decide), hz 1 4 (by decide), hz 1 5 (by decide),
        hz 2 3 (by decide), hz 2 4 (by decide), hz 2 5 (by decide),
        hz 3 0 (by decide), hz 3 1 (by decide), hz 3 2 (by decide),
        hz 3 3 (by decide), hz 3 4 (by decide), hz 3 5 (by decide),
        hz 4 0 (by decide), hz 4 1 (by decide), hz 4 2 (by decide),
        hz 4 3 (by decide), hz 4 4 (by decide), hz 4 5 (by decide),
        hz 5 0 (by decide), hz 5 1 (by decide), hz 5 2 (by decide),
        hz 5 3 (by decide), hz 5 4 (by decide), hz 5 5 (by decide),
        zero_smul, add_zero]
      rfl
    have hRHS : η • (outer (u 1) (u 1) - outer (u 0) (u 0)) =
        ∑ i : Fin 3, ∑ j : Fin 3, R i j • outer (u i) (u j) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, outer, Matrix.of_apply,
        smul_eq_mul, R, Fin.sum_univ_three]
      norm_num; ring
    have heq : ∑ i : Fin 3, ∑ j : Fin 3, M i j • outer (u i) (u j) =
        ∑ i : Fin 3, ∑ j : Fin 3, R i j • outer (u i) (u j) := by
      rw [← hLHS, ← hRHS]; exact hres
    simp only [sub_smul, sum_sub_distrib, heq, sub_self]
  have hcoeff := outer_linear_indep u hu_indep (fun i j => M i j - R i j) hMR
  have h02 : M 0 2 = R 0 2 := sub_eq_zero.mp (hcoeff 0 2)
  have h00 : M 0 0 = R 0 0 := sub_eq_zero.mp (hcoeff 0 0)
  have hent := orbitD_entries σ t β c x 0 cfg.hσ
  have hbu : coeffBu σ t x = 0 := by
    have : M 0 2 = coeffBu σ t x := hent.2.2.1
    rw [this] at h02; simpa [R] using h02
  have hau : coeffAu σ t c x 0 = -η := by
    have : M 0 0 = coeffAu σ t c x 0 := hent.1
    rw [this] at h00; simpa [R] using h00
  have hσ_ne : σ ≠ 0 := by intro h; have hσ := cfg.hσ; rw [h] at hσ; norm_num at hσ
  have h2t_ne : 2 * t - 1 ≠ 0 := by linarith
  have hden_ne : σ * (2 * t - 1) ≠ 0 := mul_ne_zero hσ_ne h2t_ne
  constructor
  · simp only [coeffBu] at hbu
    have hfac : σ * x * (2 * t - 1) - 2 = 0 := (mul_eq_zero.mp hbu).resolve_left hx
    rw [eq_div_iff hden_ne]; linarith
  · simp only [coeffAu] at hau
    linarith

/-- **Terminal `k = n` yields Family II (line 300)**:
When the first deviation occurs at `k = n`, the deficit spectrum with `a_i = (1 - (-1)^i)/2`
for `i < n` and `a_n = (1 - (-1)^n)/2 - x/2` (with `x = 2 / (σ (2t - 1))`, `σ = (-1)^n`,
`t = (-1)^n / (n + 1)`) is affine-equivalent to Family II (`familyII`). -/
theorem terminal_deviation_familyII (n : ℕ) (hn : 3 ≤ n) (a : Fin (n + 1) → ℝ)
    (hprev : ∀ i : Fin (n + 1), i.val < n → a i = (1 - (-1 : ℝ) ^ i.val) / 2)
    (han : a ⟨n, by omega⟩ = (1 - (-1 : ℝ) ^ n) / 2 -
      (2 / ((-1 : ℝ) ^ n * (2 * ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) - 1))) / 2) :
    AffineEquivSpec (fromDeficit a) (familyII n) := by
  set α : ℝ := ((n + 1 : ℕ) : ℝ) / 2 - (-1 : ℝ) ^ n
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα_ne : α ≠ 0 := by
    rcases neg_one_pow_eq_or ℝ n with h | h <;> simp only [α, h, Nat.cast_add, Nat.cast_one] <;> linarith
  have hden_ne : (-1 : ℝ) ^ n * (2 * ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) - 1) ≠ 0 := by
    have hn1 : (n : ℝ) + 1 ≠ 0 := by linarith
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h]
    · intro hz; field_simp [hn1] at hz; linarith
    · intro hz; field_simp [hn1] at hz; linarith
  refine ⟨-1 / (2 * α), 1 / 2, by
    exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hα_ne), ?_⟩
  intro j
  simp only [fromDeficit, familyII]
  by_cases hj : j.val = 0
  · have hidx : (⟨n - j.val, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [hidx, han]; simp only [hj, ↓reduceIte]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by linarith
    have hmul : (2 / ((-1 : ℝ) ^ n * (2 * ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) - 1))) * α =
        -((-1 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ)) := by
      simp only [α, Nat.cast_add, Nat.cast_one]
      rw [div_mul_eq_mul_div, div_eq_iff hden_ne]
      rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> field_simp [hn1] <;> ring
    rw [Nat.sub_zero]
    have hkey : (-1 / (2 * α)) * (α * (-1 : ℝ) ^ n - (-1 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ)) + 1 / 2 =
        (1 - (-1 : ℝ) ^ n) / 2 -
        2 / ((-1 : ℝ) ^ n * (2 * ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) - 1)) / 2 := by
      have h2α : 2 * α ≠ 0 := mul_ne_zero (by norm_num) hα_ne
      apply mul_left_cancel₀ h2α
      calc 2 * α * ((-1 / (2 * α)) * (α * (-1 : ℝ) ^ n - (-1 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ)) + 1 / 2)
          = -(α * (-1 : ℝ) ^ n - (-1 : ℝ) ^ n * ((n + 1 : ℕ) : ℝ)) + α := by
            field_simp [h2α]
        _ = 2 * α * ((1 - (-1 : ℝ) ^ n) / 2 -
            2 / ((-1 : ℝ) ^ n * (2 * ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) - 1)) / 2) := by
            linarith [hmul]
    exact hkey.symm
  · rw [hprev ⟨n - j.val, by omega⟩ (by dsimp; omega)]; simp only [hj, ↓reduceIte]
    have h2α : 2 * α ≠ 0 := mul_ne_zero (by norm_num) hα_ne
    field_simp [h2α]
    ring

/-! ### Section 5.2 (cont.): Next-Block Six-Vector Contradiction (`k ≥ 4, m ≥ 1`) -/

/-- **Next-block contradiction for `k ≥ 4, m ≥ 1` (lines 302–312)**:
When the 6 orbit vectors are linearly independent, `c ≠ 0`, `x ≠ 0`, and the residual RC equation
in block `k + 1` has only diagonal orbit terms on the right-hand side, we get `y = 0` and
`2 α - 1 = 2 t - 1`, i.e., `α = t`. Since `α = -q` and `q / t < -1`, this is impossible. -/
theorem next_block_six_indep_contradiction {d : ℕ} {σ α β c t : ℝ}
    (cfg : OrbitConfig d σ α β c)
    (hindep : LinearIndependent ℝ (fun i : Fin 6 => fun r : Fin d => cfg.Φ r i))
    (_hc : c ≠ 0) (hx : x ≠ 0)
    (hx_eq : x = 2 / (σ * (2 * t - 1)))
    (hα_ne_t : α ≠ t) (y ηu ηw : ℝ)
    (hres : reshetikhinD (cfg.P + cfg.Φ * orbitU x y * cfg.Φᵀ)
                         (cfg.Q + cfg.Φ * orbitV x y * cfg.Φᵀ) -
            reshetikhinD cfg.P cfg.Q =
            ηu • (outer (fun r => cfg.Φ r 1) (fun r => cfg.Φ r 1) -
                  outer (fun r => cfg.Φ r 0) (fun r => cfg.Φ r 0)) +
            ηw • (outer (fun r => cfg.Φ r 4) (fun r => cfg.Φ r 4) -
                  outer (fun r => cfg.Φ r 3) (fun r => cfg.Φ r 3))) :
    False := by
  have hD := cfg.reshetikhinD_sub x y
  dsimp only at hD
  rw [hD] at hres
  let v : Fin 6 → (Fin d → ℝ) := fun i r => cfg.Φ r i
  let R : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun i j =>
      if i = 1 ∧ j = 1 then ηu else if i = 0 ∧ j = 0 then -ηu
      else if i = 4 ∧ j = 4 then ηw else if i = 3 ∧ j = 3 then -ηw else 0
  have hMR : ∑ i : Fin 6, ∑ j : Fin 6, (orbitD σ α β c x y i j - R i j) • outer (v i) (v j) = 0 := by
    have hLHS : cfg.Φ * orbitD σ α β c x y * cfg.Φᵀ =
        ∑ i : Fin 6, ∑ j : Fin 6, orbitD σ α β c x y i j • outer (v i) (v j) :=
      mul_outer_sum cfg.Φ (orbitD σ α β c x y)
    have hRHS : ηu • (outer (v 1) (v 1) - outer (v 0) (v 0)) +
        ηw • (outer (v 4) (v 4) - outer (v 3) (v 3)) =
        ∑ i : Fin 6, ∑ j : Fin 6, R i j • outer (v i) (v j) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, outer,
        Matrix.of_apply, smul_eq_mul, R, Fin.sum_univ_six]
      norm_num; ring
    have heq : ∑ i : Fin 6, ∑ j : Fin 6, orbitD σ α β c x y i j • outer (v i) (v j) =
        ∑ i : Fin 6, ∑ j : Fin 6, R i j • outer (v i) (v j) := by
      rw [← hLHS, ← hRHS]; exact hres
    simp only [sub_smul, sum_sub_distrib, heq, sub_self]
  have hcoeff := outer_linear_indep v hindep (fun i j => orbitD σ α β c x y i j - R i j) hMR
  have h02 : orbitD σ α β c x y 0 2 = R 0 2 := sub_eq_zero.mp (hcoeff 0 2)
  have hent := orbitD_entries σ α β c x y cfg.hσ
  have hbu : coeffBu σ α x = 0 := by
    rw [hent.2.2.1] at h02; simpa [R] using h02
  have hσ_ne : σ ≠ 0 := by intro h; have hσ := cfg.hσ; rw [h] at hσ; norm_num at hσ
  simp only [coeffBu] at hbu
  have hfac : σ * x * (2 * α - 1) - 2 = 0 := (mul_eq_zero.mp hbu).resolve_left hx
  have h2t_ne : 2 * t - 1 ≠ 0 := by
    intro h
    rw [h, mul_zero, div_zero] at hx_eq
    exact hx hx_eq
  have hmul : σ * x * (2 * t - 1) = 2 := by
    rw [hx_eq]
    have hden : σ * (2 * t - 1) ≠ 0 := mul_ne_zero hσ_ne h2t_ne
    field_simp [hden]
  have hdiff : σ * x * (2 * (α - t)) = 0 := by linarith
  have hσx_ne : σ * x ≠ 0 := mul_ne_zero hσ_ne hx
  have : α - t = 0 := by
    have := (mul_eq_zero.mp hdiff).resolve_left hσx_ne
    linarith
  exact hα_ne_t (sub_eq_zero.mp this)

/-! ### Section 5.3: Degenerate Deviation at `k = 3` -/

/-- When `α = -1/2`, the three `u`-orbit vectors satisfy `u₀ + u₁ + u₂ = 0`. -/
lemma orbit3_sum_zero {d : ℕ} {σ β c : ℝ} (cfg : OrbitConfig d σ (-1 / 2) β c) :
    (fun r => cfg.Φ r 0 + cfg.Φ r 1 + cfg.Φ r 2) = 0 := by
  let s : Fin d → ℝ := fun r => cfg.Φ r 0 + cfg.Φ r 1 + cfg.Φ r 2
  have hnorm : s ⬝ᵥ s = 0 := by
    have hdot : ∀ i j : Fin 6, (fun r => cfg.Φ r i) ⬝ᵥ (fun r => cfg.Φ r j) =
        orbitGram (-1 / 2) β c i j := fun i j => by
      have hg := congrFun (congrFun cfg.hgram i) j
      simpa [mul_apply, transpose_apply, dotProduct] using hg
    have hexp : s ⬝ᵥ s =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (fun r => cfg.Φ r ⟨i.val, by omega⟩) ⬝ᵥ (fun r => cfg.Φ r ⟨j.val, by omega⟩) := by
      simp only [s, dotProduct, Fin.sum_univ_three, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      change (cfg.Φ r 0 + cfg.Φ r 1 + cfg.Φ r 2) * (cfg.Φ r 0 + cfg.Φ r 1 + cfg.Φ r 2) =
        cfg.Φ r 0 * cfg.Φ r 0 + cfg.Φ r 0 * cfg.Φ r 1 + cfg.Φ r 0 * cfg.Φ r 2 +
        (cfg.Φ r 1 * cfg.Φ r 0 + cfg.Φ r 1 * cfg.Φ r 1 + cfg.Φ r 1 * cfg.Φ r 2) +
        (cfg.Φ r 2 * cfg.Φ r 0 + cfg.Φ r 2 * cfg.Φ r 1 + cfg.Φ r 2 * cfg.Φ r 2)
      ring
    rw [hexp]
    simp only [hdot, Fin.sum_univ_three, orbitGram, Matrix.of_apply]
    norm_num
  funext r
  have hsq : ∑ i : Fin d, (s i) ^ 2 = 0 := by simpa [dotProduct, sq] using hnorm
  have hle : (s r) ^ 2 ≤ 0 := by
    rw [← hsq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (s i)) (Finset.mem_univ r)
  have hzero : (s r) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  exact sq_eq_zero_iff.mp hzero

/-- **Degenerate `k = 3` next-block (block 4) theorem (lines 315–325)**:
When `α = -1/2` (so `u₂ = -(u₀ + u₁)`), the five vectors `(u₀, u₁, w₀, w₁, w₂)` are linearly
independent, `c ≠ 0`, and `x ≠ 0`, the residual RC equation forces `y = 0` and `η_w = 0`. -/
theorem degenerate_k3_block4 {d : ℕ} {σ β c : ℝ} (cfg : OrbitConfig d σ (-1 / 2) β c)
    (h5indep : LinearIndependent ℝ
      (fun i : Fin 5 => fun r : Fin d => cfg.Φ r (if i.val < 2 then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)))
    (hc : c ≠ 0) (x y ηu ηw : ℝ) (hx : x ≠ 0)
    (hres : reshetikhinD (cfg.P + cfg.Φ * orbitU x y * cfg.Φᵀ)
                         (cfg.Q + cfg.Φ * orbitV x y * cfg.Φᵀ) -
            reshetikhinD cfg.P cfg.Q =
            ηu • (outer (fun r => cfg.Φ r 1) (fun r => cfg.Φ r 1) -
                  outer (fun r => cfg.Φ r 0) (fun r => cfg.Φ r 0)) +
            ηw • (outer (fun r => cfg.Φ r 4) (fun r => cfg.Φ r 4) -
                  outer (fun r => cfg.Φ r 3) (fun r => cfg.Φ r 3))) :
    y = 0 ∧ ηw = 0 := by
  have hD := cfg.reshetikhinD_sub x y
  dsimp only at hD
  rw [hD] at hres
  have hu2 : ∀ r, cfg.Φ r 2 = -(cfg.Φ r 0 + cfg.Φ r 1) := by
    intro r
    have h0 := congrFun (orbit3_sum_zero cfg) r
    simp only [Pi.zero_apply] at h0
    linarith
  let v5 : Fin 5 → (Fin d → ℝ) :=
    fun i r => cfg.Φ r (if i.val < 2 then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)
  let E : Matrix (Fin 5) (Fin 6) ℝ :=
    Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 0 => 1 | 1, 1 => 1 | 0, 2 => -1 | 1, 2 => -1
      | 2, 3 => 1 | 3, 4 => 1 | 4, 5 => 1
      | _, _ => 0
  let D5 : Matrix (Fin 5) (Fin 5) ℝ := E * orbitD σ (-1 / 2) β c x y * Eᵀ
  let R5 : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun i j =>
      if i = 1 ∧ j = 1 then ηu else if i = 0 ∧ j = 0 then -ηu
      else if i = 3 ∧ j = 3 then ηw else if i = 2 ∧ j = 2 then -ηw else 0
  have hΦ_eq : ∀ r (j : Fin 6), cfg.Φ r j = ∑ i : Fin 5, v5 i r * E i j := by
    intro r j
    fin_cases j <;> simp [Fin.sum_univ_five, v5, E, hu2] <;> ring
  have hLHS : cfg.Φ * orbitD σ (-1 / 2) β c x y * cfg.Φᵀ =
      ∑ a : Fin 5, ∑ b : Fin 5, D5 a b • outer (v5 a) (v5 b) := by
    ext r s
    simp only [mul_apply, transpose_apply, Matrix.sum_apply, Matrix.smul_apply, outer,
      Matrix.of_apply, smul_eq_mul, D5]
    simp_rw [hΦ_eq r, hΦ_eq s]
    simp only [Fin.sum_univ_six, Fin.sum_univ_five]
    ring
  have hRHS : ηu • (outer (fun r => cfg.Φ r 1) (fun r => cfg.Φ r 1) -
                    outer (fun r => cfg.Φ r 0) (fun r => cfg.Φ r 0)) +
              ηw • (outer (fun r => cfg.Φ r 4) (fun r => cfg.Φ r 4) -
                    outer (fun r => cfg.Φ r 3) (fun r => cfg.Φ r 3)) =
      ∑ a : Fin 5, ∑ b : Fin 5, R5 a b • outer (v5 a) (v5 b) := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, outer,
      Matrix.of_apply, smul_eq_mul, R5, v5, Fin.sum_univ_five]
    norm_num; ring
  have hMR : ∑ a : Fin 5, ∑ b : Fin 5, (D5 a b - R5 a b) • outer (v5 a) (v5 b) = 0 := by
    have heq : ∑ a : Fin 5, ∑ b : Fin 5, D5 a b • outer (v5 a) (v5 b) =
        ∑ a : Fin 5, ∑ b : Fin 5, R5 a b • outer (v5 a) (v5 b) := by
      rw [← hLHS, ← hRHS]; exact hres
    simp only [sub_smul, sum_sub_distrib, heq, sub_self]
  have hcoeff := outer_linear_indep v5 h5indep (fun a b => D5 a b - R5 a b) hMR
  have h04 : D5 0 4 = R5 0 4 := sub_eq_zero.mp (hcoeff 0 4)
  have hD5_04 : D5 0 4 = orbitD σ (-1 / 2) β c x y 0 5 - orbitD σ (-1 / 2) β c x y 2 5 := by
    simp only [D5, mul_apply, transpose_apply, E, Matrix.of_apply, Fin.sum_univ_six]
    norm_num; ring
  have hent := orbitD_entries σ (-1 / 2) β c x y cfg.hσ
  rw [hD5_04, hent.2.2.2.2.2.2.2.2.2.1, hent.2.2.2.2.2.2.2.2.2.2.2, sub_zero] at h04
  have heu : coeffEu σ c x y = 0 := by simpa [R5] using h04
  have hσ_ne : σ ≠ 0 := by intro h; have hσ := cfg.hσ; rw [h] at hσ; norm_num at hσ
  have hy : y = 0 := by
    simp only [coeffEu] at heu
    have h1 : -2 * c * σ * x ≠ 0 := by
      apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero
      · norm_num
      · exact hc
      · exact hσ_ne
      · exact hx
    exact (mul_eq_zero.mp (by linarith : (-2 * c * σ * x) * y = 0)).resolve_left h1
  have h22 : D5 2 2 = R5 2 2 := sub_eq_zero.mp (hcoeff 2 2)
  have hD5_22 : D5 2 2 = orbitD σ (-1 / 2) β c x y 3 3 := by
    simp only [D5, mul_apply, transpose_apply, E, Matrix.of_apply, Fin.sum_univ_six]
    norm_num
  rw [hD5_22, hy, orbitD_y_zero_support σ (-1 / 2) β c x 3 3 (by decide)] at h22
  have hηw : ηw = 0 := by
    have : (0 : ℝ) = -ηw := by simpa [R5] using h22
    linarith
  exact ⟨hy, hηw⟩

/-- Exact `k = 3` prefix algebra (eq. (11)):
For `n ≥ 4`, `t = -n / (4(2n - 3))`, `σ = -1`, `x = 2 / (σ (2t - 1))`, `η = -2x(t²x² + tσx + 1)`,
restoring `a_3 = 1 - x/2` and `e_3 = -1/2 - η/8` yields `a_3 = d = n / (5n - 6)` and `e_3 = -d³ / 2`. -/
theorem k3_prefix_values (n : ℕ) (hn : 4 ≤ n) :
    let t := tVal n 3
    let σ : ℝ := -1
    let x := 2 / (σ * (2 * t - 1))
    let η := -2 * x * (t ^ 2 * x ^ 2 + t * σ * x + 1)
    let d := (n : ℝ) / (5 * (n : ℝ) - 6)
    1 - x / 2 = d ∧ -1 / 2 - η / 8 = -(d ^ 3) / 2 := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n3 : 2 * (n : ℝ) - 3 ≠ 0 := by linarith
  have h5n6 : 5 * (n : ℝ) - 6 ≠ 0 := by linarith
  have ht : tVal n 3 = -(n : ℝ) / (4 * (2 * (n : ℝ) - 3)) := tVal_3 n hn
  dsimp only
  rw [ht]
  have h46 : 4 * (n : ℝ) - 6 ≠ 0 := by linarith
  have h423 : 4 * (2 * (n : ℝ) - 3) ≠ 0 := by linarith
  have hx_eq : 2 / (-1 * (2 * (-(n : ℝ) / (4 * (2 * (n : ℝ) - 3))) - 1)) =
      2 * (4 * (n : ℝ) - 6) / (5 * (n : ℝ) - 6) := by
    have hden : -1 * (2 * (-(n : ℝ) / (4 * (2 * (n : ℝ) - 3))) - 1) =
        (5 * (n : ℝ) - 6) / (4 * (n : ℝ) - 6) := by
      rw [eq_div_iff h46]
      field_simp [h423]; ring
    rw [hden]
    rw [div_div_eq_mul_div]
  rw [hx_eq]
  constructor
  · rw [show 2 * (4 * (n : ℝ) - 6) / (5 * (n : ℝ) - 6) / 2 = (4 * (n : ℝ) - 6) / (5 * (n : ℝ) - 6) by ring]
    rw [sub_eq_iff_eq_add, ← add_div, eq_comm, div_eq_one_iff_eq h5n6]; ring
  · set d := (n : ℝ) / (5 * (n : ℝ) - 6)
    have hx_d : 2 * (4 * (n : ℝ) - 6) / (5 * (n : ℝ) - 6) = 2 * (1 - d) := by
      simp only [d]
      apply mul_right_cancel₀ h5n6
      rw [div_mul_cancel₀ _ h5n6, mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ h5n6]
      ring
    have htx_base : -(n : ℝ) / (4 * (2 * (n : ℝ) - 3)) * (2 * (4 * (n : ℝ) - 6) / (5 * (n : ℝ) - 6)) = -d := by
      simp only [d]; rw [div_mul_div_comm, ← neg_div, div_eq_div_iff (mul_ne_zero h423 h5n6) h5n6]; ring
    have htx_d : (-(n : ℝ) / (4 * (2 * (n : ℝ) - 3))) ^ 2 * (2 * (4 * (n : ℝ) - 6) / (5 * (n : ℝ) - 6)) ^ 2 = d ^ 2 := by
      rw [← mul_pow, htx_base]; ring
    have htx2 : -(n : ℝ) / (4 * (2 * (n : ℝ) - 3)) * -1 * (2 * (4 * (n : ℝ) - 6) / (5 * (n : ℝ) - 6)) = d := by
      rw [mul_neg_one, neg_mul, htx_base, neg_neg]
    rw [htx_d, htx2, hx_d]; ring

/-! ### Section 5.4: Sign Representation in Block 5 (`n ≥ 5`) -/

/-- Exact weights `p₁, p₃, p₅` in block 5 from Appendix A (eq. (12)). -/
noncomputable def block5P1 (n : ℕ) : ℝ :=
  (3 * (n : ℝ) - 8) * (3 * (n : ℝ) - 5) / (4 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3))
noncomputable def block5P3 (n : ℕ) : ℝ :=
  (n : ℝ) * (3 * (n : ℝ) - 8) / (6 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 3))
noncomputable def block5P5 (n : ℕ) : ℝ :=
  5 * ((n : ℝ) - 4) * (3 * (n : ℝ) - 7) / (12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5))

/-- Bridge to Appendix A (`Racah.lean`): `p_i = (1 + 2 F^{(5)}_{ii}) / 3`. -/
lemma block5_weights_from_racah (n : ℕ) (hn : 5 ≤ n) :
    (1 + 2 * recouplingF n 5 ⟨1, by omega⟩ ⟨1, by omega⟩) / 3 = block5P1 n ∧
    (1 + 2 * recouplingF n 5 ⟨3, by omega⟩ ⟨3, by omega⟩) / 3 = block5P3 n ∧
    (1 + 2 * recouplingF n 5 ⟨5, by omega⟩ ⟨5, by omega⟩) / 3 = block5P5 n := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 2 * (n : ℝ) - 3 ≠ 0 := by linarith
  have h2 : 2 * (n : ℝ) - 5 ≠ 0 := by linarith
  have h3 : 2 * (n : ℝ) - 7 ≠ 0 := by linarith
  rw [recouplingF_5_1 n hn, recouplingF_5_3 n hn, recouplingF_5_5 n hn]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [block5P1, block5P3, block5P5] <;>
    field_simp [h1, h2, h3] <;> ring

lemma block5_weights_pos_and_sum (n : ℕ) (hn : 5 ≤ n) :
    0 < block5P1 n ∧ 0 < block5P3 n ∧ 0 < block5P5 n ∧
    block5P1 n + block5P3 n + block5P5 n = 1 := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 2 * (n : ℝ) - 3 ≠ 0 := by linarith
  have h2 : 2 * (n : ℝ) - 5 ≠ 0 := by linarith
  have h3 : 2 * (n : ℝ) - 7 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [block5P1]; exact div_pos (by nlinarith) (by nlinarith)
  · simp only [block5P3]; exact div_pos (by nlinarith) (by nlinarith)
  · simp only [block5P5]; exact div_pos (by nlinarith) (by nlinarith)
  · simp only [block5P1, block5P3, block5P5]
    have ha : 4 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) ≠ 0 := by nlinarith
    have hb : 6 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 3) ≠ 0 := by nlinarith
    have hc : 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) ≠ 0 := by nlinarith
    rw [div_add_div _ _ ha hb, div_add_div _ _ (mul_ne_zero ha hb) hc,
      div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero ha hb) hc)]
    ring

/-- **Odd-space cubic expansion & compression (`T H T = 0, T K T = 0`, lines 356–364)**:
Given isometric embeddings `U, V : Matrix (Fin d) (Fin 3) ℝ` with `Uᵀ U = 1`, `Vᵀ V = 1`,
`C = Uᵀ V = -(1/2) I + (3/2) s sᵀ` (for unit vector `s`), `A = U diag(a) Uᵀ`, `B = V diag(a) Vᵀ`,
and `reshetikhinD A B = V diag(e) Vᵀ - U diag(e) Uᵀ`, we obtain `T H T = 0` and `T K T = 0`
where `T = 1 - outer s s`, `H = 2 da C da C da + de`, and `K = da C da² - da² C da`. -/
theorem block5_compressed_equations {d : ℕ} (U V : Matrix (Fin d) (Fin 3) ℝ)
    (s a e : Fin 3 → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hs : s ⬝ᵥ s = 1)
    (hC : Uᵀ * V = -(1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (3 / 2 : ℝ) • outer s s)
    (hrc : reshetikhinD (U * diagonal a * Uᵀ) (V * diagonal a * Vᵀ) =
      V * diagonal e * Vᵀ - U * diagonal e * Uᵀ) :
    let C := -(1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (3 / 2 : ℝ) • outer s s
    let T := (1 : Matrix (Fin 3) (Fin 3) ℝ) - outer s s
    let da := diagonal a
    let de := diagonal e
    T * ((2 : ℝ) • (da * C * da * C * da) + de) * T = 0 ∧
    T * (da * C * da ^ 2 - da ^ 2 * C * da) * T = 0 := by
  intro C T da de
  change Uᵀ * V = C at hC
  have hC_symm : Cᵀ = C := by
    simp only [C, transpose_add, transpose_smul, transpose_one, outer_transpose]
  have hVU : Vᵀ * U = C := by
    have h := congrArg Matrix.transpose hC
    rw [transpose_mul, transpose_transpose, hC_symm] at h
    exact h
  have hss : outer s s * outer s s = outer s s := by
    rw [outer_mul_outer, hs, one_smul]
  have hTC : T * C = -(1 / 2 : ℝ) • T := by
    simp only [T, C, sub_mul, mul_add, one_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hss]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply, outer,
      Matrix.of_apply, smul_eq_mul]
    ring
  have hCT : C * T = -(1 / 2 : ℝ) • T := by
    simp only [T, C, mul_sub, add_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, one_mul, hss]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply, outer,
      Matrix.of_apply, smul_eq_mul]
    ring
  set H := (2 : ℝ) • (da * C * da * C * da) + de
  set K := da * C * da ^ 2 - da ^ 2 * C * da
  have hM : U * H * Uᵀ - V * H * Vᵀ + U * K * Vᵀ - V * K * Uᵀ = 0 := by
    have hA2 : (U * da * Uᵀ) ^ 2 = U * da ^ 2 * Uᵀ := by
      rw [sq, sq]
      calc (U * da * Uᵀ) * (U * da * Uᵀ) = U * da * (Uᵀ * U) * da * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (da * da) * Uᵀ := by rw [hU]; simp only [Matrix.mul_assoc, mul_one]
    have hB2 : (V * da * Vᵀ) ^ 2 = V * da ^ 2 * Vᵀ := by
      rw [sq, sq]
      calc (V * da * Vᵀ) * (V * da * Vᵀ) = V * da * (Vᵀ * V) * da * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = V * (da * da) * Vᵀ := by rw [hV]; simp only [Matrix.mul_assoc, mul_one]
    have hABA : (U * da * Uᵀ) * (V * da * Vᵀ) * (U * da * Uᵀ) = U * (da * C * da * C * da) * Uᵀ := by
      calc (U * da * Uᵀ) * (V * da * Vᵀ) * (U * da * Uᵀ)
          = U * da * (Uᵀ * V) * da * (Vᵀ * U) * da * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (da * C * da * C * da) * Uᵀ := by rw [hC, hVU]; simp only [Matrix.mul_assoc]
    have hBAB : (V * da * Vᵀ) * (U * da * Uᵀ) * (V * da * Vᵀ) = V * (da * C * da * C * da) * Vᵀ := by
      calc (V * da * Vᵀ) * (U * da * Uᵀ) * (V * da * Vᵀ)
          = V * da * (Vᵀ * U) * da * (Uᵀ * V) * da * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = V * (da * C * da * C * da) * Vᵀ := by rw [hVU, hC]; simp only [Matrix.mul_assoc]
    have hBA2 : (V * da * Vᵀ) * (U * da * Uᵀ) ^ 2 = V * (da * C * da ^ 2) * Uᵀ := by
      rw [hA2]
      calc (V * da * Vᵀ) * (U * da ^ 2 * Uᵀ)
          = V * da * (Vᵀ * U) * da ^ 2 * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = V * (da * C * da ^ 2) * Uᵀ := by rw [hVU]; simp only [Matrix.mul_assoc]
    have hA2B : (U * da * Uᵀ) ^ 2 * (V * da * Vᵀ) = U * (da ^ 2 * C * da) * Vᵀ := by
      rw [hA2]
      calc (U * da ^ 2 * Uᵀ) * (V * da * Vᵀ)
          = U * da ^ 2 * (Uᵀ * V) * da * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (da ^ 2 * C * da) * Vᵀ := by rw [hC]; simp only [Matrix.mul_assoc]
    have hAB2 : (U * da * Uᵀ) * (V * da * Vᵀ) ^ 2 = U * (da * C * da ^ 2) * Vᵀ := by
      rw [hB2]
      calc (U * da * Uᵀ) * (V * da ^ 2 * Vᵀ)
          = U * da * (Uᵀ * V) * da ^ 2 * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (da * C * da ^ 2) * Vᵀ := by rw [hC]; simp only [Matrix.mul_assoc]
    have hB2A : (V * da * Vᵀ) ^ 2 * (U * da * Uᵀ) = V * (da ^ 2 * C * da) * Uᵀ := by
      rw [hB2]
      calc (V * da ^ 2 * Vᵀ) * (U * da * Uᵀ)
          = V * da ^ 2 * (Vᵀ * U) * da * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = V * (da ^ 2 * C * da) * Uᵀ := by rw [hVU]; simp only [Matrix.mul_assoc]
    have hsub : reshetikhinD (U * da * Uᵀ) (V * da * Vᵀ) - (V * de * Vᵀ - U * de * Uᵀ) = 0 :=
      sub_eq_zero.mpr hrc
    rw [reshetikhinD_expand, hABA, hBAB, hBA2, hA2B, hAB2, hB2A] at hsub
    rw [← hsub]
    ext i j
    simp only [H, K, two_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hTU_U : T * (Uᵀ * U) = T := by rw [hU, mul_one]
  have hTU_V : T * (Uᵀ * V) = -(1 / 2 : ℝ) • T := by rw [hC]; exact hTC
  have hVU_T : (Vᵀ * U) * T = -(1 / 2 : ℝ) • T := by rw [hVU]; exact hCT
  have hUV_T : (Uᵀ * V) * T = -(1 / 2 : ℝ) • T := by rw [hC]; exact hCT
  have hVV_T : (Vᵀ * V) * T = T := by rw [hV, one_mul]
  have h1 : (3 / 4 : ℝ) • (T * H * T) = 0 := by
    have h0 : (T * Uᵀ) * (U * H * Uᵀ - V * H * Vᵀ + U * K * Vᵀ - V * K * Uᵀ) * (U * T) = 0 := by
      rw [hM, Matrix.mul_zero, Matrix.zero_mul]
    have hexp : (T * Uᵀ) * (U * H * Uᵀ - V * H * Vᵀ + U * K * Vᵀ - V * K * Uᵀ) * (U * T) =
        (T * (Uᵀ * U)) * H * ((Uᵀ * U) * T) -
        (T * (Uᵀ * V)) * H * ((Vᵀ * U) * T) +
        (T * (Uᵀ * U)) * K * ((Vᵀ * U) * T) -
        (T * (Uᵀ * V)) * K * ((Uᵀ * U) * T) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [hexp, hTU_U, hU, one_mul, hTU_V, hVU_T] at h0
    have hsimp : T * H * T - (-(1 / 2 : ℝ) • T) * H * (-(1 / 2 : ℝ) • T) +
        T * K * (-(1 / 2 : ℝ) • T) - (-(1 / 2 : ℝ) • T) * K * T = (3 / 4 : ℝ) • (T * H * T) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [← hsimp]; exact h0
  have h2 : (3 / 4 : ℝ) • (T * K * T) = 0 := by
    have h0 : (T * Uᵀ) * (U * H * Uᵀ - V * H * Vᵀ + U * K * Vᵀ - V * K * Uᵀ) * (V * T) = 0 := by
      rw [hM, Matrix.mul_zero, Matrix.zero_mul]
    have hexp : (T * Uᵀ) * (U * H * Uᵀ - V * H * Vᵀ + U * K * Vᵀ - V * K * Uᵀ) * (V * T) =
        (T * (Uᵀ * U)) * H * ((Uᵀ * V) * T) -
        (T * (Uᵀ * V)) * H * ((Vᵀ * V) * T) +
        (T * (Uᵀ * U)) * K * ((Vᵀ * V) * T) -
        (T * (Uᵀ * V)) * K * ((Uᵀ * V) * T) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [hexp, hTU_U, hUV_T, hTU_V, hVV_T] at h0
    have hsimp : T * H * (-(1 / 2 : ℝ) • T) - (-(1 / 2 : ℝ) • T) * H * T +
        T * K * T - (-(1 / 2 : ℝ) • T) * K * (-(1 / 2 : ℝ) • T) = (3 / 4 : ℝ) • (T * K * T) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [← hsimp]; exact h0
  exact ⟨(smul_eq_zero.mp h1).resolve_left (by norm_num),
         (smul_eq_zero.mp h2).resolve_left (by norm_num)⟩

private lemma block5_weighted_mean_X1 (n : ℕ) (hn : 5 ≤ n) :
    let d := (n : ℝ) / (5 * (n : ℝ) - 6)
    3 * (block5P1 n + d * block5P3 n + 1 * block5P5 n) - 2 * (1 + d) =
      ((n : ℝ) - 6) * (3 * (n : ℝ) - 7) / ((2 * (n : ℝ) - 7) * (5 * (n : ℝ) - 6)) := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 2 * (n : ℝ) - 3 ≠ 0 := by linarith
  have h2 : 2 * (n : ℝ) - 5 ≠ 0 := by linarith
  have h3 : 2 * (n : ℝ) - 7 ≠ 0 := by linarith
  have h4 : 5 * (n : ℝ) - 6 ≠ 0 := by linarith
  have ha : 4 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) ≠ 0 := by nlinarith
  have hb : 6 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 3) ≠ 0 := by nlinarith
  have hc : 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) ≠ 0 := by nlinarith
  have hD : 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) * (5 * (n : ℝ) - 6) ≠ 0 := by
    apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero
    · norm_num
    · exact h3
    · exact h2
    · exact h1
    · exact h4
  dsimp only [block5P1, block5P3, block5P5]
  apply mul_left_cancel₀ hD
  have e1 : 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) * (5 * (n : ℝ) - 6) *
      ((3 * (n : ℝ) - 8) * (3 * (n : ℝ) - 5) / (4 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3))) =
      3 * (2 * (n : ℝ) - 7) * (5 * (n : ℝ) - 6) * (3 * (n : ℝ) - 8) * (3 * (n : ℝ) - 5) := by
    rw [mul_div_assoc', div_eq_iff ha]; ring
  have e2 : 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) * (5 * (n : ℝ) - 6) *
      ((n : ℝ) / (5 * (n : ℝ) - 6) * ((n : ℝ) * (3 * (n : ℝ) - 8) / (6 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 3)))) =
      2 * (2 * (n : ℝ) - 5) * (n : ℝ) * (n : ℝ) * (3 * (n : ℝ) - 8) := by
    rw [div_mul_div_comm, mul_div_assoc', div_eq_iff (mul_ne_zero h4 hb)]; ring
  have e3 : 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) * (5 * (n : ℝ) - 6) *
      (5 * ((n : ℝ) - 4) * (3 * (n : ℝ) - 7) / (12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5))) =
      (2 * (n : ℝ) - 3) * (5 * (n : ℝ) - 6) * 5 * ((n : ℝ) - 4) * (3 * (n : ℝ) - 7) := by
    rw [mul_div_assoc', div_eq_iff hc]; ring
  have e4 : 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) * (5 * (n : ℝ) - 6) *
      ((n : ℝ) / (5 * (n : ℝ) - 6)) =
      12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) * (n : ℝ) := by
    rw [mul_div_assoc', div_eq_iff h4]; ring
  have e5 : 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) * (5 * (n : ℝ) - 6) *
      (((n : ℝ) - 6) * (3 * (n : ℝ) - 7) / ((2 * (n : ℝ) - 7) * (5 * (n : ℝ) - 6))) =
      12 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) * ((n : ℝ) - 6) * (3 * (n : ℝ) - 7) := by
    rw [mul_div_assoc', div_eq_iff (mul_ne_zero h3 h4)]; ring
  rw [one_mul]
  linarith [e1, e2, e3, e4, e5]

private lemma block5_weighted_mean_Xd (n : ℕ) (hn : 5 ≤ n) :
    let d := (n : ℝ) / (5 * (n : ℝ) - 6)
    3 * (block5P1 n + d * block5P3 n + d * block5P5 n) - 2 * (1 + d) =
      -(3 * (n : ℝ) * (3 * (n : ℝ) - 7)) / (2 * (2 * (n : ℝ) - 5) * (5 * (n : ℝ) - 6)) := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 2 * (n : ℝ) - 3 ≠ 0 := by linarith
  have h2 : 2 * (n : ℝ) - 5 ≠ 0 := by linarith
  have h3 : 2 * (n : ℝ) - 7 ≠ 0 := by linarith
  have h4 : 5 * (n : ℝ) - 6 ≠ 0 := by linarith
  have ha : 4 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) ≠ 0 := by nlinarith
  have hb : 6 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 3) ≠ 0 := by nlinarith
  have hc : 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) ≠ 0 := by nlinarith
  have h24 : 2 * (2 * (n : ℝ) - 5) * (5 * (n : ℝ) - 6) ≠ 0 := by nlinarith
  have hD : 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) * (5 * (n : ℝ) - 6) ≠ 0 := by
    apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero
    · norm_num
    · exact h3
    · exact h2
    · exact h1
    · exact h4
  dsimp only [block5P1, block5P3, block5P5]
  apply mul_left_cancel₀ hD
  have e1 : 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) * (5 * (n : ℝ) - 6) *
      ((3 * (n : ℝ) - 8) * (3 * (n : ℝ) - 5) / (4 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3))) =
      3 * (2 * (n : ℝ) - 7) * (5 * (n : ℝ) - 6) * (3 * (n : ℝ) - 8) * (3 * (n : ℝ) - 5) := by
    rw [mul_div_assoc', div_eq_iff ha]; ring
  have e2 : 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) * (5 * (n : ℝ) - 6) *
      ((n : ℝ) / (5 * (n : ℝ) - 6) * ((n : ℝ) * (3 * (n : ℝ) - 8) / (6 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 3)))) =
      2 * (2 * (n : ℝ) - 5) * (n : ℝ) * (n : ℝ) * (3 * (n : ℝ) - 8) := by
    rw [div_mul_div_comm, mul_div_assoc', div_eq_iff (mul_ne_zero h4 hb)]; ring
  have e3 : 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) * (5 * (n : ℝ) - 6) *
      ((n : ℝ) / (5 * (n : ℝ) - 6) * (5 * ((n : ℝ) - 4) * (3 * (n : ℝ) - 7) / (12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5)))) =
      (2 * (n : ℝ) - 3) * (n : ℝ) * 5 * ((n : ℝ) - 4) * (3 * (n : ℝ) - 7) := by
    rw [div_mul_div_comm, mul_div_assoc', div_eq_iff (mul_ne_zero h4 hc)]; ring
  have e4 : 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) * (5 * (n : ℝ) - 6) *
      ((n : ℝ) / (5 * (n : ℝ) - 6)) =
      12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) * (n : ℝ) := by
    rw [mul_div_assoc', div_eq_iff h4]; ring
  have e5 : 12 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) * (5 * (n : ℝ) - 6) *
      (-(3 * (n : ℝ) * (3 * (n : ℝ) - 7)) / (2 * (2 * (n : ℝ) - 5) * (5 * (n : ℝ) - 6))) =
      -6 * (2 * (n : ℝ) - 7) * (2 * (n : ℝ) - 3) * (3 * (n : ℝ) * (3 * (n : ℝ) - 7)) := by
    rw [mul_div_assoc', div_eq_iff h24]; ring
  linarith [e1, e2, e3, e4, e5]

/-- **Sign representation in block 5 forces `n = 6, X = 1, Y = -1/2` (lines 365–402)**:
From `T H T = 0` and `T K T = 0` with `s_i² = p_i > 0` (from Appendix A) and `d = n / (5n - 6)`,
we prove:
1. Vandermonde argument: `X = 1 ∨ X = d` (eq. (14)).
2. Supporting vector in `W`: `Y = -X³ / 2`.
3. Weighted-mean identity `3 μ = 2(1 + d)` forces `n = 6`, `X = 1`, `Y = -1/2`. -/
theorem block5_sign_rep_forces_n6 (n : ℕ) (hn : 5 ≤ n) (s : Fin 3 → ℝ)
    (hs0 : s 0 ^ 2 = block5P1 n) (hs1 : s 1 ^ 2 = block5P3 n) (hs2 : s 2 ^ 2 = block5P5 n)
    (X Y : ℝ)
    (hTHT : let d := (n : ℝ) / (5 * (n : ℝ) - 6)
            let C := -(1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (3 / 2 : ℝ) • outer s s
            let T := (1 : Matrix (Fin 3) (Fin 3) ℝ) - outer s s
            let da := diagonal ![1, d, X]
            let de := diagonal ![-1 / 2, -(d ^ 3) / 2, Y]
            T * ((2 : ℝ) • (da * C * da * C * da) + de) * T = 0)
    (hTKT : let d := (n : ℝ) / (5 * (n : ℝ) - 6)
            let C := -(1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (3 / 2 : ℝ) • outer s s
            let T := (1 : Matrix (Fin 3) (Fin 3) ℝ) - outer s s
            let da := diagonal ![1, d, X]
            T * (da * C * da ^ 2 - da ^ 2 * C * da) * T = 0) :
    n = 6 ∧ X = 1 ∧ Y = -1 / 2 := by
  have ⟨hp1, hp3, hp5, hpsum⟩ := block5_weights_pos_and_sum n hn
  have hs_unit : s ⬝ᵥ s = 1 := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [hs0, hs1, hs2, hpsum]
  have hs_nz : ∀ i : Fin 3, s i ≠ 0 := by
    intro i hi
    fin_cases i <;> dsimp at hi
    · rw [hi] at hs0; norm_num at hs0; linarith
    · rw [hi] at hs1; norm_num at hs1; linarith
    · rw [hi] at hs2; norm_num at hs2; linarith
  set d := (n : ℝ) / (5 * (n : ℝ) - 6)
  set C := -(1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (3 / 2 : ℝ) • outer s s
  set T := (1 : Matrix (Fin 3) (Fin 3) ℝ) - outer s s
  set da := diagonal ![1, d, X]
  set de := diagonal ![-1 / 2, -(d ^ 3) / 2, Y]
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h5n6 : 5 * (n : ℝ) - 6 > 0 := by linarith
  have hd_lt1 : d < 1 := by
    simp only [d]; rw [div_lt_one h5n6]; linarith
  have hd_ne1 : d - 1 ≠ 0 := by linarith
  have hT_symm : Tᵀ = T := by simp only [T, transpose_sub, transpose_one, outer_transpose]
  have hT_outer : ∀ u v : Fin 3 → ℝ, T * outer u v * T = outer (T *ᵥ u) (T *ᵥ v) := by
    intro u v
    ext i j
    simp only [mul_apply, outer, Matrix.of_apply, mulVec, dotProduct, Fin.sum_univ_three]
    have hTsym : ∀ a b, T a b = T b a := fun a b => by
      have := congrFun (congrFun hT_symm a) b; simpa [transpose_apply] using this.symm
    simp only [hTsym j]
    ring
  have ho1 : da * outer s s * da = outer (da *ᵥ s) (da *ᵥ s) := by
    ext i j; simp [da, outer, mul_apply, mulVec, dotProduct, diagonal_apply, Fin.sum_univ_three]; ring
  have ho2 : da * outer s s * da ^ 2 = outer (da *ᵥ s) ((da ^ 2) *ᵥ s) := by
    ext i j; simp [da, outer, sq, mul_apply, mulVec, dotProduct, diagonal_apply, Fin.sum_univ_three]; ring
  have ho3 : da ^ 2 * outer s s * da = outer ((da ^ 2) *ᵥ s) (da *ᵥ s) := by
    ext i j; simp [da, outer, sq, mul_apply, mulVec, dotProduct, diagonal_apply, Fin.sum_univ_three]; ring
  -- Step 1: TKT = (3/2) (outer z z2 - outer z2 z) = 0 forces X = 1 ∨ X = d
  let z : Fin 3 → ℝ := T *ᵥ (da *ᵥ s)
  let z2 : Fin 3 → ℝ := T *ᵥ ((da ^ 2) *ᵥ s)
  have hK_eq : da * C * da ^ 2 - da ^ 2 * C * da =
      (3 / 2 : ℝ) • (da * outer s s * da ^ 2 - da ^ 2 * outer s s * da) := by
    have hcomm : da * da ^ 2 = da ^ 2 * da := by rw [sq, Matrix.mul_assoc]
    simp only [C, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, hcomm]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hTKT_eq : T * (da * C * da ^ 2 - da ^ 2 * C * da) * T =
      (3 / 2 : ℝ) • (outer z z2 - outer z2 z) := by
    rw [hK_eq, ho2, ho3]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, hT_outer]
    rfl
  change T * (da * C * da ^ 2 - da ^ 2 * C * da) * T = 0 at hTKT
  rw [hTKT_eq] at hTKT
  have hskew : outer z z2 = outer z2 z :=
    sub_eq_zero.mp ((smul_eq_zero.mp hTKT).resolve_left (by norm_num))
  have hvand : s 0 * s 1 * s 2 * (d - 1) * (X - 1) * (X - d) = 0 := by
    have h01 : z 0 * z2 1 - z2 0 * z 1 = 0 := by
      have := congrFun (congrFun hskew 0) 1
      simp only [outer, Matrix.of_apply] at this; linarith
    have h02 : z 0 * z2 2 - z2 0 * z 2 = 0 := by
      have := congrFun (congrFun hskew 0) 2
      simp only [outer, Matrix.of_apply] at this; linarith
    have h12 : z 1 * z2 2 - z2 1 * z 2 = 0 := by
      have := congrFun (congrFun hskew 1) 2
      simp only [outer, Matrix.of_apply] at this; linarith
    have hdet_eq :
        s 0 * (z 1 * z2 2 - z2 1 * z 2) - s 1 * (z 0 * z2 2 - z2 0 * z 2) +
        s 2 * (z 0 * z2 1 - z2 0 * z 1) =
        s 0 * s 1 * s 2 * (d - 1) * (X - 1) * (X - d) := by
      simp only [z, z2, T, da, mulVec, dotProduct, outer, diagonal_apply, Matrix.sub_apply,
        one_apply, Matrix.of_apply, sq, mul_apply, Fin.sum_univ_three]
      norm_num
      ring
    rw [← hdet_eq, h01, h02, h12]; ring
  have hX_cases : X = 1 ∨ X = d := by
    have h1 : s 0 * s 1 * s 2 * (d - 1) ≠ 0 := by
      apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero
      · exact hs_nz 0
      · exact hs_nz 1
      · exact hs_nz 2
      · exact hd_ne1
    have h2 : (X - 1) * (X - d) = 0 := by
      have : (s 0 * s 1 * s 2 * (d - 1)) * ((X - 1) * (X - d)) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left h1
    rcases mul_eq_zero.mp h2 with h | h
    · left; linarith
    · right; linarith
  -- Step 2: Y = -X³ / 2 by evaluating wᵀ (T H T) w = 0 on a vector w ∈ W supported on the X-eigenspace
  have hY : Y = -(X ^ 3) / 2 := by
    have hEval : ∀ w : Fin 3 → ℝ, s ⬝ᵥ w = 0 → da *ᵥ w = X • w →
        w ⬝ᵥ (((2 : ℝ) • (da * C * da * C * da) + de) *ᵥ w) =
          (X ^ 3 / 2) * (w ⬝ᵥ w) + w ⬝ᵥ (de *ᵥ w) := by
      intro w hsw hdaw
      have hCw : C *ᵥ w = -(1 / 2 : ℝ) • w := by
        simp only [C, add_mulVec, smul_mulVec, one_mulVec, outer_mulVec, hsw, zero_smul,
          smul_zero, add_zero]
      have hterm : (da * C * da * C * da) *ᵥ w = (X ^ 3 / 4) • w := by
        simp only [← mulVec_mulVec, hdaw, mulVec_smul, hCw, smul_smul]
        congr 1; ring
      rw [add_mulVec, smul_mulVec, hterm, smul_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rcases hX_cases with hX1 | hXd
    · let w : Fin 3 → ℝ := ![s 2, 0, -s 0]
      have hsw : s ⬝ᵥ w = 0 := by simp [w, dotProduct, Fin.sum_univ_three]; ring
      have hTw : T *ᵥ w = w := by
        simp only [T, sub_mulVec, one_mulVec, outer_mulVec, hsw, zero_smul, sub_zero]
      have hdaw : da *ᵥ w = X • w := by
        ext i; fin_cases i <;> simp [da, w, hX1, mulVec, dotProduct, diagonal_apply, Fin.sum_univ_three]
      have h0 : w ⬝ᵥ ((T * ((2 : ℝ) • (da * C * da * C * da) + de) * T) *ᵥ w) = 0 := by
        rw [hTHT, zero_mulVec, dotProduct_zero]
      have h1 : w ⬝ᵥ ((T * ((2 : ℝ) • (da * C * da * C * da) + de) * T) *ᵥ w) =
          w ⬝ᵥ (((2 : ℝ) • (da * C * da * C * da) + de) *ᵥ w) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, hTw, dotProduct_mulVec, ← mulVec_transpose, hT_symm, hTw]
      rw [h1, hEval w hsw hdaw] at h0
      have hcalc : (X ^ 3 / 2) * (w ⬝ᵥ w) + w ⬝ᵥ (de *ᵥ w) = (Y + 1 / 2) * (s 0) ^ 2 := by
        simp only [w, de, hX1, dotProduct, mulVec, diagonal_apply, Fin.sum_univ_three]
        norm_num; ring
      rw [hcalc] at h0
      have : Y + 1 / 2 = 0 := (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 (hs_nz 0))
      rw [hX1]; linarith
    · let w : Fin 3 → ℝ := ![0, s 2, -s 1]
      have hsw : s ⬝ᵥ w = 0 := by simp [w, dotProduct, Fin.sum_univ_three]; ring
      have hTw : T *ᵥ w = w := by
        simp only [T, sub_mulVec, one_mulVec, outer_mulVec, hsw, zero_smul, sub_zero]
      have hdaw : da *ᵥ w = X • w := by
        ext i; fin_cases i <;> simp [da, w, hXd, mulVec, dotProduct, diagonal_apply, Fin.sum_univ_three]
      have h0 : w ⬝ᵥ ((T * ((2 : ℝ) • (da * C * da * C * da) + de) * T) *ᵥ w) = 0 := by
        rw [hTHT, zero_mulVec, dotProduct_zero]
      have h1 : w ⬝ᵥ ((T * ((2 : ℝ) • (da * C * da * C * da) + de) * T) *ᵥ w) =
          w ⬝ᵥ (((2 : ℝ) • (da * C * da * C * da) + de) *ᵥ w) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, hTw, dotProduct_mulVec, ← mulVec_transpose, hT_symm, hTw]
      rw [h1, hEval w hsw hdaw] at h0
      have hcalc : (X ^ 3 / 2) * (w ⬝ᵥ w) + w ⬝ᵥ (de *ᵥ w) = (Y + d ^ 3 / 2) * (s 1) ^ 2 := by
        simp only [w, de, hXd, dotProduct, mulVec, diagonal_apply, Fin.sum_univ_three]
        norm_num; ring
      rw [hcalc] at h0
      have : Y + d ^ 3 / 2 = 0 := (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 (hs_nz 1))
      rw [hXd]; linarith
  -- Step 3: Weighted-mean identity 3 μ = 2 (1 + d) from T H T = 0
  set μ := (s 0) ^ 2 + d * (s 1) ^ 2 + X * (s 2) ^ 2
  have hmean : 3 * μ = 2 * (1 + d) := by
    have hda_poly : da ^ 2 = (1 + d) • da - d • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rcases hX_cases with hX1 | hXd
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp only [da, hX1, sq, mul_apply, diagonal_apply, Matrix.sub_apply,
            Matrix.smul_apply, one_apply, smul_eq_mul, Fin.sum_univ_three] <;> norm_num <;> ring
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp only [da, hXd, sq, mul_apply, diagonal_apply, Matrix.sub_apply,
            Matrix.smul_apply, one_apply, smul_eq_mul, Fin.sum_univ_three] <;> norm_num <;> ring
    have hde_eq : de = -(1 / 2 : ℝ) • (da ^ 3) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [da, de, pow_succ, pow_zero, one_mul, mul_apply, diagonal_apply,
          Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, hY] <;> norm_num <;> ring
    have hTs : T *ᵥ s = 0 := by
      simp only [T, sub_mulVec, one_mulVec, outer_mulVec, hs_unit, one_smul, sub_self]
    have hz2_eq : z2 = (1 + d) • z := by
      simp only [z2, z, hda_poly, sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul,
        hTs, smul_zero, sub_zero]
    have h1 : da * outer s s * da * outer s s * da = μ • (da * outer s s * da) := by
      ext i j
      simp only [da, outer, mul_apply, diagonal_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, Fin.sum_univ_three, μ]
      fin_cases i <;> fin_cases j <;> norm_num <;> ring
    have hH_exp : (2 : ℝ) • (da * C * da * C * da) + de =
        -(3 / 2 : ℝ) • (da * outer s s * da ^ 2 + da ^ 2 * outer s s * da) +
        (9 / 2 * μ : ℝ) • (da * outer s s * da) := by
      rw [hde_eq]
      simp only [C, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
        Matrix.mul_assoc]
      have hda2 : da * da = da ^ 2 := (sq da).symm
      have hda3 : da * (da * da) = da ^ 3 := by
        rw [pow_succ, pow_succ, pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
      have hda_o : da * (outer s s * (da * (outer s s * da))) = μ • (da * (outer s s * da)) := by
        simpa only [Matrix.mul_assoc] using h1
      rw [hda_o]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        ← hda2, ← hda3, Matrix.mul_assoc]
      ring
    have hTHT_eq : T * ((2 : ℝ) • (da * C * da * C * da) + de) * T =
        (3 / 2 * (3 * μ - 2 * (1 + d))) • outer z z := by
      rw [hH_exp, ho1, ho2, ho3]
      simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hT_outer]
      change -(3 / 2 : ℝ) • (outer z z2 + outer z2 z) + (9 / 2 * μ : ℝ) • outer z z = _
      rw [hz2_eq]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, outer, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    change T * ((2 : ℝ) • (da * C * da * C * da) + de) * T = 0 at hTHT
    rw [hTHT_eq] at hTHT
    have hz_ne : outer z z ≠ 0 := by
      intro hzz
      have hz0 : z 0 = 0 := by
        have := congrFun (congrFun hzz 0) 0
        simp only [outer, Matrix.of_apply, Matrix.zero_apply] at this
        exact mul_self_eq_zero.mp this
      have hz1 : z 1 = 0 := by
        have := congrFun (congrFun hzz 1) 1
        simp only [outer, Matrix.of_apply, Matrix.zero_apply] at this
        exact mul_self_eq_zero.mp this
      have hz0_val : z 0 = s 0 * (1 - μ) := by
        simp only [z, T, da, μ, mulVec, dotProduct, Matrix.sub_apply, one_apply, outer,
          diagonal_apply, Matrix.of_apply, Fin.sum_univ_three]
        norm_num; ring
      have hz1_val : z 1 = s 1 * (d - μ) := by
        simp only [z, T, da, μ, mulVec, dotProduct, Matrix.sub_apply, one_apply, outer,
          diagonal_apply, Matrix.of_apply, Fin.sum_univ_three]
        norm_num; ring
      rw [hz0_val] at hz0; rw [hz1_val] at hz1
      have h1μ : 1 - μ = 0 := (mul_eq_zero.mp hz0).resolve_left (hs_nz 0)
      have hdμ : d - μ = 0 := (mul_eq_zero.mp hz1).resolve_left (hs_nz 1)
      linarith
    have hcoeff : 3 / 2 * (3 * μ - 2 * (1 + d)) = 0 := (smul_eq_zero.mp hTHT).resolve_right hz_ne
    linarith
  -- Step 4: Substitute p1, p3, p5 and d = n/(5n-6) into 3μ - 2(1+d) = 0
  have h3 : 2 * (n : ℝ) - 7 ≠ 0 := by linarith
  have h4 : 5 * (n : ℝ) - 6 ≠ 0 := by linarith
  rcases hX_cases with hX1 | hXd
  · have hdiff : 3 * μ - 2 * (1 + d) =
        ((n : ℝ) - 6) * (3 * (n : ℝ) - 7) / ((2 * (n : ℝ) - 7) * (5 * (n : ℝ) - 6)) := by
      simpa only [μ, d, hs0, hs1, hs2, hX1] using block5_weighted_mean_X1 n hn
    have hzero : ((n : ℝ) - 6) * (3 * (n : ℝ) - 7) = 0 := by
      have : 3 * μ - 2 * (1 + d) = 0 := by linarith
      rw [hdiff] at this
      exact (div_eq_zero_iff.mp this).resolve_right (mul_ne_zero h3 h4)
    have hn6_r : (n : ℝ) = 6 := by
      have : (n : ℝ) - 6 = 0 := (mul_eq_zero.mp hzero).resolve_right (by linarith)
      linarith
    have hn6 : n = 6 := by exact_mod_cast hn6_r
    exact ⟨hn6, hX1, by rw [hY, hX1]; norm_num⟩
  · have hdiff : 3 * μ - 2 * (1 + d) =
        -(3 * (n : ℝ) * (3 * (n : ℝ) - 7)) / (2 * (2 * (n : ℝ) - 5) * (5 * (n : ℝ) - 6)) := by
      simpa only [μ, d, hs0, hs1, hs2, hXd] using block5_weighted_mean_Xd n hn
    have hneg : 3 * μ - 2 * (1 + d) < 0 := by
      rw [hdiff]
      exact div_neg_of_neg_of_pos (by nlinarith) (by nlinarith)
    linarith

/-! ### Section 5.5: The Final Singlet Channel at Spin Three (`n = 6`) -/

/-- **Final singlet channel at `n = 6` (lines 404–438)**:
In block 6 with `σ = -1`, `α = 1/2`, `β = 1/7`, `c² = 1/7`, `x = 3/2`, `η = -63/16`,
evaluating the residual RC equation on the test vectors `f = u₀ + u₁ + u₂` and
`z = u₀ - u₁ - (c / (1 + β))(w₀ + w₁)` eliminates the unknown singlet auxiliary eigenvalue `η_w`
and yields `-(27/28)(3y + 7) = 0`, forcing `y = -7/3` (hence `a₆ = -y/2 = 7/6`). -/
theorem n6_final_singlet_channel {d : ℕ} {c : ℝ}
    (cfg : OrbitConfig d (-1) (1 / 2) (1 / 7) c)
    (hc2 : c ^ 2 = 1 / 7) (y ηw : ℝ)
    (hres : reshetikhinD (cfg.P + cfg.Φ * orbitU (3 / 2) y * cfg.Φᵀ)
                         (cfg.Q + cfg.Φ * orbitV (3 / 2) y * cfg.Φᵀ) -
            reshetikhinD cfg.P cfg.Q =
            (-63 / 16 : ℝ) • (outer (fun r => cfg.Φ r 1) (fun r => cfg.Φ r 1) -
                              outer (fun r => cfg.Φ r 0) (fun r => cfg.Φ r 0)) +
            ηw • (outer (fun r => cfg.Φ r 4) (fun r => cfg.Φ r 4) -
                  outer (fun r => cfg.Φ r 3) (fun r => cfg.Φ r 3))) :
    y = -7 / 3 := by
  have hD := cfg.reshetikhinD_sub (3 / 2) y
  dsimp only at hD
  rw [hD] at hres
  let f_c : Fin 6 → ℝ := ![1, 1, 1, 0, 0, 0]
  let z_c : Fin 6 → ℝ := ![1, -1, 0, -(7 / 8) * c, -(7 / 8) * c, 0]
  let f : Fin d → ℝ := cfg.Φ *ᵥ f_c
  let z : Fin d → ℝ := cfg.Φ *ᵥ z_c
  have h0 : f ⬝ᵥ ((cfg.Φ * orbitD (-1) (1 / 2) (1 / 7) c (3 / 2) y * cfg.Φᵀ) *ᵥ z) =
      f ⬝ᵥ (((-63 / 16 : ℝ) • (outer (fun r => cfg.Φ r 1) (fun r => cfg.Φ r 1) -
                                outer (fun r => cfg.Φ r 0) (fun r => cfg.Φ r 0)) +
              ηw • (outer (fun r => cfg.Φ r 4) (fun r => cfg.Φ r 4) -
                    outer (fun r => cfg.Φ r 3) (fun r => cfg.Φ r 3))) *ᵥ z) := by
    rw [hres]
  set G := orbitGram (1 / 2) (1 / 7) c
  have hGf : cfg.Φᵀ *ᵥ f = G *ᵥ f_c := by
    simp only [f, mulVec_mulVec, cfg.hgram, G]
  have hGz : cfg.Φᵀ *ᵥ z = G *ᵥ z_c := by
    simp only [z, mulVec_mulVec, cfg.hgram, G]
  have hLHS : f ⬝ᵥ ((cfg.Φ * orbitD (-1) (1 / 2) (1 / 7) c (3 / 2) y * cfg.Φᵀ) *ᵥ z) =
      (G *ᵥ f_c) ⬝ᵥ (orbitD (-1) (1 / 2) (1 / 7) c (3 / 2) y *ᵥ (G *ᵥ z_c)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hGz, dotProduct_mulVec, ← mulVec_transpose, hGf]
  have hGf_val : G *ᵥ f_c = ![2, 2, 2, 0, 0, 0] := by
    ext i; fin_cases i <;> simp [G, orbitGram, f_c, mulVec, dotProduct, Fin.sum_univ_six] <;> ring
  have hGz_val : G *ᵥ z_c = ![3 / 8, -3 / 8, 0, 0, 0, -(9 / 4) * c] := by
    ext i; fin_cases i <;> simp [G, orbitGram, z_c, mulVec, dotProduct, Fin.sum_univ_six] <;>
      nlinarith [hc2]
  have hent := orbitD_entries (-1) (1 / 2) (1 / 7) c (3 / 2) y (by norm_num)
  set Dmat := orbitD (-1) (1 / 2) (1 / 7) c (3 / 2) y
  have hLHS_val : (G *ᵥ f_c) ⬝ᵥ (Dmat *ᵥ (G *ᵥ z_c)) =
      (3 / 2) * (coeffAu (-1) (1 / 2) c (3 / 2) y + coeffBu (-1) (1 / 2) (3 / 2)) -
      9 * c * coeffEu (-1) c (3 / 2) y := by
    rw [hGf_val, hGz_val]
    simp only [dotProduct, mulVec, Fin.sum_univ_six]
    change 2 * (Dmat 0 0 * (3 / 8) + Dmat 0 1 * (-3 / 8) + Dmat 0 2 * 0 + Dmat 0 3 * 0 + Dmat 0 4 * 0 + Dmat 0 5 * (-(9 / 4) * c)) +
      2 * (Dmat 1 0 * (3 / 8) + Dmat 1 1 * (-3 / 8) + Dmat 1 2 * 0 + Dmat 1 3 * 0 + Dmat 1 4 * 0 + Dmat 1 5 * (-(9 / 4) * c)) +
      2 * (Dmat 2 0 * (3 / 8) + Dmat 2 1 * (-3 / 8) + Dmat 2 2 * 0 + Dmat 2 3 * 0 + Dmat 2 4 * 0 + Dmat 2 5 * (-(9 / 4) * c)) +
      0 * _ + 0 * _ + 0 * _ = _
    rw [hent.1, hent.2.1, hent.2.2.1, hent.2.2.2.1, hent.2.2.2.2.1, hent.2.2.2.2.2.1,
      hent.2.2.2.2.2.2.1, hent.2.2.2.2.2.2.2.1, hent.2.2.2.2.2.2.2.2.1,
      hent.2.2.2.2.2.2.2.2.2.1, hent.2.2.2.2.2.2.2.2.2.2.1, hent.2.2.2.2.2.2.2.2.2.2.2]
    ring
  have hdot_f : ∀ i : Fin 6, f ⬝ᵥ (fun r => cfg.Φ r i) = (G *ᵥ f_c) i := fun i => by
    have : (cfg.Φᵀ *ᵥ f) i = (G *ᵥ f_c) i := congrFun hGf i
    simpa [mulVec, dotProduct, transpose_apply, mul_comm] using this
  have hdot_z : ∀ i : Fin 6, (fun r => cfg.Φ r i) ⬝ᵥ z = (G *ᵥ z_c) i := fun i => by
    have : (cfg.Φᵀ *ᵥ z) i = (G *ᵥ z_c) i := congrFun hGz i
    simpa [mulVec, dotProduct, transpose_apply] using this
  have houter_eval : ∀ i : Fin 6,
      f ⬝ᵥ (outer (fun r => cfg.Φ r i) (fun r => cfg.Φ r i) *ᵥ z) =
        (G *ᵥ f_c) i * (G *ᵥ z_c) i := fun i => by
    rw [outer_mulVec, dotProduct_smul, smul_eq_mul, hdot_f i, hdot_z i, mul_comm]
  have hRHS_val :
      f ⬝ᵥ (((-63 / 16 : ℝ) • (outer (fun r => cfg.Φ r 1) (fun r => cfg.Φ r 1) -
                                outer (fun r => cfg.Φ r 0) (fun r => cfg.Φ r 0)) +
              ηw • (outer (fun r => cfg.Φ r 4) (fun r => cfg.Φ r 4) -
                    outer (fun r => cfg.Φ r 3) (fun r => cfg.Φ r 3))) *ᵥ z) =
      (-63 / 16 : ℝ) * (-3 / 2) := by
    simp only [add_mulVec, smul_mulVec, sub_mulVec, dotProduct_add, dotProduct_smul, dotProduct_sub,
      smul_eq_mul, houter_eval, hGf_val, hGz_val]
    norm_num
  rw [hLHS, hLHS_val, hRHS_val] at h0
  simp only [coeffAu, coeffBu, coeffEu] at h0
  nlinarith [hc2]

end AllSpin
