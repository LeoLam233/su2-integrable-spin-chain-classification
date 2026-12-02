import AllSpin.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Physical `SU(2)` Spin-`S` Representation, Two-Site & Three-Site Operators (`M00`, `R01`)
(`AllSpin_Classification_Final.tex`, Section 2.1, lines 50–80)

This module constructs the concrete physical spin-`S` (`n = 2S ∈ ℕ`) Hilbert space
`V_S = Fin (n + 1) → ℂ`, explicit spin matrices `S^x, S^y, S^z`, proves the exact `su(2)`
commutation relations, Casimir `S² = S(S+1) I`, Hermiticity, standard-basis transpose rules
(`(S^x)ᵀ = S^x`, `(S^y)ᵀ = -S^y`, `(S^z)ᵀ = S^z`), Schur's lemma (scalar commutant),
two-site and three-site tensor-product spaces, the physical permutation operator `ℙ`,
the two-site Casimir and spectral projections `P_j`, and the full physical three-site
Reshetikhin condition `PhysicalRC` with proved Hermitianization and symmetrization of `E`.
-/

namespace AllSpin

open Matrix BigOperators Finset

/-! ### Part 1: Concrete Spin-`S` (`n = 2S`) Matrices on `Fin (n + 1) → ℂ` -/

/-- Magnetic quantum number `m = S - k = n/2 - k` for `k ∈ {0, …, n}`. -/
noncomputable def spinWeight (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  (n : ℝ) / 2 - (k.val : ℝ)

/-- Diagonal `S^z` matrix in the standard `|S, m⟩` basis (`m = n/2, n/2 - 1, …, -n/2`). -/
noncomputable def SzMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  diagonal (fun k => (spinWeight n k : ℂ))

/-- Raising operator `S^+`: `(S^+)_{k, k+1} = √((k + 1)(n - k))`. -/
noncomputable def SpMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun k l =>
    if k.val + 1 = l.val then
      (Real.sqrt (((k.val : ℝ) + 1) * ((n : ℝ) - (k.val : ℝ))) : ℂ)
    else 0

/-- Lowering operator `S^- = (S^+)ᵀ = (S^+)ᴴ`. -/
noncomputable def SmMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (SpMat n)ᵀ

/-- Spin-`x` matrix `S^x = (S^+ + S^-) / 2`. -/
noncomputable def SxMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (1 / 2 : ℂ) • (SpMat n + SmMat n)

/-- Spin-`y` matrix `S^y = (S^+ - S^-) / (2i)`. -/
noncomputable def SyMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (1 / (2 * Complex.I)) • (SpMat n - SmMat n)

lemma SpMat_conjTranspose (n : ℕ) : (SpMat n)ᴴ = SmMat n := by
  ext i j
  simp only [conjTranspose_apply, SmMat, transpose_apply, SpMat, Matrix.of_apply]
  split_ifs <;> simp

lemma SmMat_conjTranspose (n : ℕ) : (SmMat n)ᴴ = SpMat n := by
  rw [← SpMat_conjTranspose, conjTranspose_conjTranspose]

lemma SzMat_conjTranspose (n : ℕ) : (SzMat n)ᴴ = SzMat n := by
  ext i j
  simp only [conjTranspose_apply, SzMat, diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

lemma SzMat_transpose (n : ℕ) : (SzMat n)ᵀ = SzMat n := diagonal_transpose _

lemma SxMat_conjTranspose (n : ℕ) : (SxMat n)ᴴ = SxMat n := by
  simp only [SxMat, conjTranspose_smul, conjTranspose_add, SpMat_conjTranspose, SmMat_conjTranspose]
  simp [add_comm]

lemma SyMat_conjTranspose (n : ℕ) : (SyMat n)ᴴ = SyMat n := by
  simp only [SyMat, conjTranspose_smul, conjTranspose_sub, SpMat_conjTranspose, SmMat_conjTranspose]
  have hc : star (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
    simp [div_eq_mul_inv]
  rw [hc, neg_smul, ← smul_neg, neg_sub]

lemma SxMat_transpose (n : ℕ) : (SxMat n)ᵀ = SxMat n := by
  simp only [SxMat, transpose_smul, transpose_add, SmMat, transpose_transpose, add_comm]

lemma SyMat_transpose (n : ℕ) : (SyMat n)ᵀ = -SyMat n := by
  simp only [SyMat, transpose_smul, transpose_sub, SmMat, transpose_transpose]
  rw [← smul_neg, neg_sub]

/-- Exact `[S^z, S^+] = S^+`. -/
theorem comm_Sz_Sp (n : ℕ) : comm (SzMat n) (SpMat n) = SpMat n := by
  ext i j
  simp only [comm, Matrix.sub_apply, SzMat, Matrix.diagonal_mul, Matrix.mul_diagonal,
    SpMat, Matrix.of_apply, spinWeight]
  split_ifs with h
  · have hcast : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast h.symm
    rw [hcast]; push_cast; ring
  · ring

/-- Exact `[S^z, S^-] = -S^-`. -/
theorem comm_Sz_Sm (n : ℕ) : comm (SzMat n) (SmMat n) = -SmMat n := by
  ext i j
  simp only [comm, Matrix.sub_apply, Matrix.neg_apply, SzMat, Matrix.diagonal_mul,
    Matrix.mul_diagonal, SmMat, transpose_apply, SpMat, Matrix.of_apply, spinWeight]
  split_ifs with h
  · have hcast : (i.val : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast h.symm
    rw [hcast]; push_cast; ring
  · ring

/-- Helper: `(S^+ S^-)_{i,j} = (i + 1)(n - i) δ_{ij}` for `i < n`, `0` for `i = n`. -/
lemma Sp_mul_Sm_apply (n : ℕ) (i j : Fin (n + 1)) :
    (SpMat n * SmMat n) i j =
      if i = j then (((i.val : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) : ℂ) else 0 := by
  simp only [mul_apply, SmMat, transpose_apply, SpMat, Matrix.of_apply]
  by_cases hi : i.val < n
  · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
    · simp only [↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hnn : 0 ≤ ((i.val : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) := by
          have : (i.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show i.val ≤ n by omega)
          nlinarith
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
        push_cast; ring
      · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
        simp [hij, hne]
    · intro k _ hk
      have hne : ¬ i.val + 1 = k.val := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hin : i.val = n := by omega
    have hzero : ∀ k : Fin (n + 1), ¬ i.val + 1 = k.val := fun k => by omega
    simp only [hzero, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    split_ifs
    · rw [hin]; push_cast; ring
    · rfl

/-- Helper: `(S^- S^+)_{i,j} = i (n + 1 - i) δ_{ij}`. -/
lemma Sm_mul_Sp_apply (n : ℕ) (i j : Fin (n + 1)) :
    (SmMat n * SpMat n) i j =
      if i = j then ((i.val : ℝ) * ((n : ℝ) + 1 - (i.val : ℝ)) : ℂ) else 0 := by
  simp only [mul_apply, SmMat, transpose_apply, SpMat, Matrix.of_apply]
  by_cases hi : 0 < i.val
  · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
    · have hstep : i.val - 1 + 1 = i.val := by omega
      simp only [hstep, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hcast : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast]
        have hnn : 0 ≤ ((i.val : ℝ) - 1 + 1) * ((n : ℝ) - ((i.val : ℝ) - 1)) := by
          have h1 : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hi
          have h2 : (i.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show i.val ≤ n by omega)
          nlinarith
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
        push_cast; ring
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [hij, hne]
    · intro k _ hk
      have hne : ¬ k.val + 1 = i.val := fun h => hk (Fin.ext (by dsimp; omega))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hi0 : i.val = 0 := by omega
    have hzero : ∀ k : Fin (n + 1), ¬ k.val + 1 = i.val := fun k => by omega
    simp only [hzero, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    split_ifs
    · rw [hi0]; push_cast; ring
    · rfl

/-- Exact `[S^+, S^-] = 2 S^z`. -/
theorem comm_Sp_Sm (n : ℕ) : comm (SpMat n) (SmMat n) = (2 : ℂ) • SzMat n := by
  ext i j
  simp only [comm, Matrix.sub_apply, Matrix.smul_apply, SzMat, diagonal_apply, spinWeight,
    Sp_mul_Sm_apply, Sm_mul_Sp_apply, smul_eq_mul]
  split_ifs
  · push_cast; ring
  · ring

/-- Exact `su(2)` Lie algebra commutation relations `[S^x, S^y] = i S^z`, etc. -/
theorem comm_Sx_Sy (n : ℕ) : comm (SxMat n) (SyMat n) = Complex.I • SzMat n := by
  have h1 : comm (SxMat n) (SyMat n) =
      ((1 / 2 : ℂ) * (1 / (2 * Complex.I))) • ((-2 : ℂ) • comm (SpMat n) (SmMat n)) := by
    simp only [comm, SxMat, SyMat, Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, mul_sub,
      sub_mul, smul_sub, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1, comm_Sp_Sm, smul_smul, smul_smul]
  congr 1
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]; rw [Complex.I_sq]; try ring

theorem comm_Sy_Sz (n : ℕ) : comm (SyMat n) (SzMat n) = Complex.I • SxMat n := by
  have h1 : comm (SyMat n) (SzMat n) =
      (1 / (2 * Complex.I)) • (-comm (SzMat n) (SpMat n) + comm (SzMat n) (SmMat n)) := by
    simp only [comm, SyMat, Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul, smul_add, smul_neg]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1, comm_Sz_Sp, comm_Sz_Sm]
  simp only [SxMat, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]; rw [Complex.I_sq]; try ring

theorem comm_Sz_Sx (n : ℕ) : comm (SzMat n) (SxMat n) = Complex.I • SyMat n := by
  have h1 : comm (SzMat n) (SxMat n) =
      (1 / 2 : ℂ) • (comm (SzMat n) (SpMat n) + comm (SzMat n) (SmMat n)) := by
    simp only [comm, SxMat, Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, smul_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1, comm_Sz_Sp, comm_Sz_Sm]
  simp only [SyMat, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- **Quadratic Casimir on `V_S`**: `(S^x)² + (S^y)² + (S^z)² = S(S + 1) I` with `S = n/2`. -/
theorem casimir_eq (n : ℕ) :
    SxMat n ^ 2 + SyMat n ^ 2 + SzMat n ^ 2 =
      (((n : ℂ) / 2) * ((n : ℂ) / 2 + 1)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  have hxy : SxMat n ^ 2 + SyMat n ^ 2 = (1 / 2 : ℂ) • (SpMat n * SmMat n + SmMat n * SpMat n) := by
    simp only [sq, SxMat, SyMat, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, sub_mul,
      mul_sub, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    rw [Complex.I_sq]; ring
  rw [hxy]
  have hSz2 : ∀ i j, (SzMat n ^ 2) i j = if i = j then ((spinWeight n i : ℂ) ^ 2) else 0 := by
    intro i j; rw [sq]; by_cases hij : i = j <;> simp [hij, SzMat, diagonal_apply, sq]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Sp_mul_Sm_apply, Sm_mul_Sp_apply, hSz2,
    one_apply, spinWeight, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; push_cast; ring
  · simp [hij]

/-- **Schur's lemma (scalar commutant of irreducible spin-`S`)**:
Any matrix on `V_S = Fin (n + 1) → ℂ` commuting with `S^z` and `S^+` is a scalar multiple of `1`. -/
theorem schur_scalar_commutant (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hAz : comm A (SzMat n) = 0) (hAp : comm A (SpMat n) = 0) :
    ∃ c : ℂ, A = c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  -- Step 1: commuting with SzMat forces A diagonal
  have hdiag : ∀ i j : Fin (n + 1), i ≠ j → A i j = 0 := by
    intro i j hij
    have h0 := congrFun (congrFun hAz i) j
    simp only [comm, Matrix.sub_apply, SzMat, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.zero_apply, spinWeight] at h0
    have hdiff : ((n : ℂ) / 2 - (j.val : ℂ)) - ((n : ℂ) / 2 - (i.val : ℂ)) ≠ 0 := by
      intro heq
      have : (i.val : ℂ) = (j.val : ℂ) := by linear_combination heq
      exact hij (Fin.ext (Nat.cast_injective this))
    push_cast at h0
    have hfac : A i j * (((n : ℂ) / 2 - (j.val : ℂ)) - ((n : ℂ) / 2 - (i.val : ℂ))) = 0 := by
      linear_combination h0
    exact (mul_eq_zero.mp hfac).resolve_right hdiff
  -- Step 2: commuting with SpMat forces A k k = A (k + 1) (k + 1) for all k < n
  have hstep : ∀ k : ℕ, (hk : k < n) → A ⟨k, by omega⟩ ⟨k, by omega⟩ = A ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ := by
    intro k hk
    have h0 := congrFun (congrFun hAp ⟨k, by omega⟩) ⟨k + 1, by omega⟩
    simp only [comm, Matrix.sub_apply, mul_apply, SpMat, Matrix.of_apply, Matrix.zero_apply] at h0
    have hlhs : ∑ r : Fin (n + 1), A ⟨k, by omega⟩ r *
        (if r.val + 1 = k + 1 then (Real.sqrt (((r.val : ℝ) + 1) * ((n : ℝ) - (r.val : ℝ))) : ℂ) else 0) =
        A ⟨k, by omega⟩ ⟨k, by omega⟩ * (Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) : ℂ) := by
      rw [Finset.sum_eq_single ⟨k, by omega⟩]
      · simp
      · intro r _ hr; have hne : r.val ≠ k := fun h => hr (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs : ∑ r : Fin (n + 1),
        (if k + 1 = r.val then (Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) : ℂ) else 0) *
        A r ⟨k + 1, by omega⟩ =
        (Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) : ℂ) * A ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨k + 1, by omega⟩]
      · simp
      · intro r _ hr; have : ¬ k + 1 = r.val := fun h => hr (Fin.ext h.symm); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs, hrhs] at h0
    have hpos : 0 < ((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) := by
      have hkn : (k : ℝ) < (n : ℝ) := by exact_mod_cast hk
      nlinarith
    have hsqrt_ne : (Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
    have hfac : (A ⟨k, by omega⟩ ⟨k, by omega⟩ - A ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩) *
        (Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) : ℂ) = 0 := by linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsqrt_ne)
  -- Step 3: induction gives A i i = A 0 0 for all i
  have hconst : ∀ m : ℕ, (hm : m ≤ n) → A ⟨m, by omega⟩ ⟨m, by omega⟩ = A ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [← hstep m (by omega), ih (by omega)]
  refine ⟨A ⟨0, by omega⟩ ⟨0, by omega⟩, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, mul_one]
    exact hconst i.val (by omega)
  · simp only [hij, ↓reduceIte, mul_zero]
    exact hdiag i j hij

/-! ### Part 2: Two-Site & Three-Site Tensor Products, Physical `ℙ`, and `PhysicalRC` -/

abbrev Site2 (n : ℕ) := Fin (n + 1) × Fin (n + 1)
abbrev Site3 (n : ℕ) := Fin (n + 1) × Fin (n + 1) × Fin (n + 1)

/-- Kronecker product of two complex matrices. -/
def kron {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

lemma kron_mul {α β : Type*} [Fintype α] [Fintype β]
    (A C : Matrix α α ℂ) (B D : Matrix β β ℂ) :
    kron A B * kron C D = kron (A * C) (B * D) := by
  ext p q
  simp only [kron, mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- Embedding of a two-site operator `H` onto sites `(1, 2)` of `V_S^{\otimes 3}`. -/
def embed12 (n : ℕ) (H : Matrix (Site2 n) (Site2 n) ℂ) : Matrix (Site3 n) (Site3 n) ℂ :=
  Matrix.of fun p q => if p.2.2 = q.2.2 then H (p.1, p.2.1) (q.1, q.2.1) else 0

/-- Embedding of a two-site operator `H` onto sites `(2, 3)` of `V_S^{\otimes 3}`. -/
def embed23 (n : ℕ) (H : Matrix (Site2 n) (Site2 n) ℂ) : Matrix (Site3 n) (Site3 n) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then H (p.2.1, p.2.2) (q.2.1, q.2.2) else 0

lemma embed12_conjTranspose (n : ℕ) (H : Matrix (Site2 n) (Site2 n) ℂ) :
    (embed12 n H)ᴴ = embed12 n Hᴴ := by
  ext p q
  simp only [conjTranspose_apply, embed12, Matrix.of_apply]
  split_ifs <;> first | rfl | exact star_zero _ | exact absurd (Eq.symm ‹_›) ‹_›

lemma embed23_conjTranspose (n : ℕ) (H : Matrix (Site2 n) (Site2 n) ℂ) :
    (embed23 n H)ᴴ = embed23 n Hᴴ := by
  ext p q
  simp only [conjTranspose_apply, embed23, Matrix.of_apply]
  split_ifs <;> first | rfl | exact star_zero _ | exact absurd (Eq.symm ‹_›) ‹_›

lemma embed12_transpose (n : ℕ) (H : Matrix (Site2 n) (Site2 n) ℂ) :
    (embed12 n H)ᵀ = embed12 n Hᵀ := by
  ext p q
  simp only [transpose_apply, embed12, Matrix.of_apply]
  split_ifs <;> first | rfl | exact star_zero _ | exact absurd (Eq.symm ‹_›) ‹_›

lemma embed23_transpose (n : ℕ) (H : Matrix (Site2 n) (Site2 n) ℂ) :
    (embed23 n H)ᵀ = embed23 n Hᵀ := by
  ext p q
  simp only [transpose_apply, embed23, Matrix.of_apply]
  split_ifs <;> first | rfl | exact star_zero _ | exact absurd (Eq.symm ‹_›) ‹_›

lemma embed12_add (n : ℕ) (A B : Matrix (Site2 n) (Site2 n) ℂ) :
    embed12 n (A + B) = embed12 n A + embed12 n B := by
  ext p q; simp only [embed12, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp

lemma embed23_add (n : ℕ) (A B : Matrix (Site2 n) (Site2 n) ℂ) :
    embed23 n (A + B) = embed23 n A + embed23 n B := by
  ext p q; simp only [embed23, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp

lemma embed12_smul (n : ℕ) (c : ℂ) (A : Matrix (Site2 n) (Site2 n) ℂ) :
    embed12 n (c • A) = c • embed12 n A := by
  ext p q; simp only [embed12, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; split_ifs <;> simp

lemma embed23_smul (n : ℕ) (c : ℂ) (A : Matrix (Site2 n) (Site2 n) ℂ) :
    embed23 n (c • A) = c • embed23 n A := by
  ext p q; simp only [embed23, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; split_ifs <;> simp

/-- Physical two-site permutation operator `ℙ |a, b⟩ = |b, a⟩` on `V_S ⊗ V_S`. -/
def swapOp (n : ℕ) : Matrix (Site2 n) (Site2 n) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

lemma swapOp_sq (n : ℕ) : swapOp n * swapOp n = 1 := by
  ext p q
  simp only [swapOp, mul_apply, Matrix.of_apply, one_apply]
  rw [Finset.sum_eq_single (p.2, p.1)]
  · by_cases h : p = q
    · subst h; simp
    · have hne : ¬ (p.2 = q.2 ∧ p.1 = q.1) := fun ⟨h1, h2⟩ => h (Prod.ext h2 h1)
      simp [h, hne]
  · intro r _ hr
    have hne : ¬ (p.1 = r.2 ∧ p.2 = r.1) := fun ⟨h1, h2⟩ => hr (Prod.ext h2.symm h1.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma swapOp_braid (n : ℕ) :
    embed12 n (swapOp n) * embed23 n (swapOp n) * embed12 n (swapOp n) =
      embed23 n (swapOp n) * embed12 n (swapOp n) * embed23 n (swapOp n) := by
  have he12 : ∀ p q : Site3 n, embed12 n (swapOp n) p q =
      if q = (p.2.1, p.1, p.2.2) then 1 else 0 := by
    intro p q
    simp only [embed12, swapOp, Matrix.of_apply]
    by_cases hq : q = (p.2.1, p.1, p.2.2)
    · subst hq; simp
    · rw [if_neg hq]
      split_ifs with h1 h2
      · exfalso; exact hq (Prod.ext h2.2.symm (Prod.ext h2.1.symm h1.symm))
      · rfl
      · rfl
  have he23 : ∀ p q : Site3 n, embed23 n (swapOp n) p q =
      if q = (p.1, p.2.2, p.2.1) then 1 else 0 := by
    intro p q
    simp only [embed23, swapOp, Matrix.of_apply]
    by_cases hq : q = (p.1, p.2.2, p.2.1)
    · subst hq; simp
    · rw [if_neg hq]
      split_ifs with h1 h2
      · exfalso; exact hq (Prod.ext h1.symm (Prod.ext h2.2.symm h2.1.symm))
      · rfl
      · rfl
  have hstep : ∀ (f : Site3 n → Site3 n) (M : Matrix (Site3 n) (Site3 n) ℂ) (p q : Site3 n),
      (∀ x y, M x y = if y = f x then 1 else 0) →
      ∀ (N : Matrix (Site3 n) (Site3 n) ℂ), (M * N) p q = N (f p) q := by
    intro f M p q hM N
    rw [mul_apply]
    rw [Finset.sum_eq_single (f p)]
    · rw [hM p (f p), if_pos rfl, one_mul]
    · intro x _ hx; rw [hM p x, if_neg hx, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext p q
  rw [Matrix.mul_assoc, hstep (fun x => (x.2.1, x.1, x.2.2)) _ p q he12,
    hstep (fun x => (x.1, x.2.2, x.2.1)) _ _ q he23, he12,
    Matrix.mul_assoc, hstep (fun x => (x.1, x.2.2, x.2.1)) _ p q he23,
    hstep (fun x => (x.2.1, x.1, x.2.2)) _ _ q he12, he23]

/-- Two-site total spin generators `S₁₂^α = S^α ⊗ I + I ⊗ S^α`. -/
noncomputable def S2x (n : ℕ) : Matrix (Site2 n) (Site2 n) ℂ :=
  kron (SxMat n) 1 + kron 1 (SxMat n)

noncomputable def S2y (n : ℕ) : Matrix (Site2 n) (Site2 n) ℂ :=
  kron (SyMat n) 1 + kron 1 (SyMat n)

noncomputable def S2z (n : ℕ) : Matrix (Site2 n) (Site2 n) ℂ :=
  kron (SzMat n) 1 + kron 1 (SzMat n)

/-- `SU(2)` invariance of a two-site operator `H` on `V_S ⊗ V_S`. -/
def IsSU2Invariant2 (n : ℕ) (H : Matrix (Site2 n) (Site2 n) ℂ) : Prop :=
  comm H (S2x n) = 0 ∧ comm H (S2y n) = 0 ∧ comm H (S2z n) = 0

/-- Two-site total spin Casimir `(S₁ + S₂)² = (S₁₂^x)² + (S₁₂^y)² + (S₁₂^z)²`. -/
noncomputable def casimir2 (n : ℕ) : Matrix (Site2 n) (Site2 n) ℂ :=
  S2x n ^ 2 + S2y n ^ 2 + S2z n ^ 2

/-- Spectral projection `P_j` onto total pair spin `j ∈ {0, …, n}` via Lagrange interpolation
of the two-site Casimir `C₁₂` at eigenvalues `j(j + 1)`. -/
noncomputable def pairProj (n : ℕ) (j : Fin (n + 1)) : Matrix (Site2 n) (Site2 n) ℂ :=
  (((List.finRange (n + 1)).filter (· ≠ j)).map fun k =>
    ((1 : ℂ) / (((j.val : ℂ) * ((j.val : ℂ) + 1)) - ((k.val : ℂ) * ((k.val : ℂ) + 1)))) •
      (casimir2 n - (((k.val : ℂ) * ((k.val : ℂ) + 1)) • (1 : Matrix (Site2 n) (Site2 n) ℂ)))).prod

/-- **Full physical three-site Reshetikhin condition (`PhysicalRC`, eq. (1))**:
`[[h₁₂, h₂₃], h₁₂ + h₂₃] = E₂₃ - E₁₂` on the full space `V_S^{\otimes 3}` for some
arbitrary two-site operator `E ∈ End(V_S ⊗ V_S)` (no prior symmetry/Hermiticity assumed on `E`). -/
def PhysicalRC (n : ℕ) (h : Matrix (Site2 n) (Site2 n) ℂ) : Prop :=
  ∃ E : Matrix (Site2 n) (Site2 n) ℂ,
    reshetikhinD (embed12 n h) (embed23 n h) = embed23 n E - embed12 n E

/-- Helper: `reshetikhinD A B` is Hermitian whenever `A` and `B` are Hermitian. -/
lemma reshetikhinD_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (reshetikhinD A B)ᴴ = reshetikhinD A B := by
  rw [reshetikhinD_expand]
  have h2H : (2 : Matrix α α ℂ)ᴴ = 2 := by
    rw [← one_add_one_eq_two, conjTranspose_add, conjTranspose_one]
  simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_mul, sq, hA, hB, h2H,
    Matrix.mul_assoc]
  have h2c : ∀ X : Matrix α α ℂ, X * 2 = 2 * X := fun X => by
    rw [← one_add_one_eq_two, mul_add, add_mul, mul_one, one_mul]
  rw [h2c A, h2c B, show A * (B * (2 * A)) = 2 * (A * (B * A)) by noncomm_ring,
    show B * (A * (2 * B)) = 2 * (B * (A * B)) by noncomm_ring]
  abel

/-- Helper: `reshetikhinD A B` is symmetric whenever `A` and `B` are symmetric. -/
lemma reshetikhinD_transpose {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (hA : Aᵀ = A) (hB : Bᵀ = B) :
    (reshetikhinD A B)ᵀ = reshetikhinD A B := by
  rw [reshetikhinD_expand]
  have h2T : (2 : Matrix α α ℂ)ᵀ = 2 := by
    rw [← one_add_one_eq_two, transpose_add, transpose_one]
  simp only [transpose_sub, transpose_add, transpose_mul, sq, hA, hB, h2T,
    Matrix.mul_assoc]
  have h2c : ∀ X : Matrix α α ℂ, X * 2 = 2 * X := fun X => by
    rw [← one_add_one_eq_two, mul_add, add_mul, mul_one, one_mul]
  rw [h2c A, h2c B, show A * (B * (2 * A)) = 2 * (A * (B * A)) by noncomm_ring,
    show B * (A * (2 * B)) = 2 * (B * (A * B)) by noncomm_ring]
  abel

/-- **Hermitianization of `E` (lines 56–62)**:
If a Hermitian two-site density `h` satisfies `PhysicalRC n h` with an arbitrary two-site `E`,
then it satisfies `PhysicalRC n h` with a Hermitian two-site operator `E' = (E + Eᴴ) / 2`. -/
theorem physicalRC_hermitian_E (n : ℕ) (h : Matrix (Site2 n) (Site2 n) ℂ)
    (hh : hᴴ = h) (hrc : PhysicalRC n h) :
    ∃ E : Matrix (Site2 n) (Site2 n) ℂ, Eᴴ = E ∧
      reshetikhinD (embed12 n h) (embed23 n h) = embed23 n E - embed12 n E := by
  rcases hrc with ⟨E, hE⟩
  refine ⟨(1 / 2 : ℂ) • (E + Eᴴ), ?_, ?_⟩
  · simp [conjTranspose_smul, conjTranspose_add, add_comm]
  · have hD_herm : (reshetikhinD (embed12 n h) (embed23 n h))ᴴ =
        reshetikhinD (embed12 n h) (embed23 n h) :=
      reshetikhinD_conjTranspose _ _ (by rw [embed12_conjTranspose, hh]) (by rw [embed23_conjTranspose, hh])
    have hE_herm : reshetikhinD (embed12 n h) (embed23 n h) = embed23 n Eᴴ - embed12 n Eᴴ := by
      rw [← hD_herm, hE, conjTranspose_sub, embed23_conjTranspose, embed12_conjTranspose]
    rw [embed23_smul, embed12_smul, embed23_add, embed12_add]
    ext p q
    have h1 := congrFun (congrFun hE p) q
    have h2 := congrFun (congrFun hE_herm p) q
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (h1 + h2) / 2

/-- **Symmetrization of `E`**:
If a symmetric two-site density `h` satisfies `PhysicalRC n h` with an arbitrary two-site `E`,
then it satisfies `PhysicalRC n h` with a symmetric two-site operator `E' = (E + Eᵀ) / 2`. -/
theorem physicalRC_transpose_E (n : ℕ) (h : Matrix (Site2 n) (Site2 n) ℂ)
    (hh : hᵀ = h) (hrc : PhysicalRC n h) :
    ∃ E : Matrix (Site2 n) (Site2 n) ℂ, Eᵀ = E ∧
      reshetikhinD (embed12 n h) (embed23 n h) = embed23 n E - embed12 n E := by
  rcases hrc with ⟨E, hE⟩
  refine ⟨(1 / 2 : ℂ) • (E + Eᵀ), ?_, ?_⟩
  · simp [transpose_smul, transpose_add, add_comm]
  · have hD_symm : (reshetikhinD (embed12 n h) (embed23 n h))ᵀ =
        reshetikhinD (embed12 n h) (embed23 n h) :=
      reshetikhinD_transpose _ _ (by rw [embed12_transpose, hh]) (by rw [embed23_transpose, hh])
    have hE_symm : reshetikhinD (embed12 n h) (embed23 n h) = embed23 n Eᵀ - embed12 n Eᵀ := by
      rw [← hD_symm, hE, transpose_sub, embed23_transpose, embed12_transpose]
    rw [embed23_smul, embed12_smul, embed23_add, embed12_add]
    ext p q
    have h1 := congrFun (congrFun hE p) q
    have h2 := congrFun (congrFun hE_symm p) q
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (h1 + h2) / 2

end AllSpin
