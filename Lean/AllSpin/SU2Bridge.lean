import AllSpin.SU2Rep
import AllSpin.Sufficiency

/-!
# AllSpin.SU2Bridge

Concrete physical `SU(2)` representation bridge on `V_S ⊗ V_S` and `V_S^{\otimes 3}`:
1. Algebraic `SU(2)`-averaging of the auxiliary operator `E` in `PhysicalRC` via the
   Hilbert–Schmidt self-adjoint double-commutator Laplacian `ℒ(X) = ∑_α [S^α, [S^α, X]]`
   (no Haar measure required; preserves Hermiticity).
2. Explicit singlet projector `singletProj n` on `V_S ⊗ V_S`, proving Hermiticity,
   idempotence, `swapOp` eigenvalue `(-1)^n`, and all Temperley–Lieb / Brauer relations
   on `V_S^{\otimes 3}`.
3. Unconditional physical sufficiency (`PhysicalRC n h`) on the full three-site space
   `V_S^{\otimes 3}` for Families I, II, and IV (for all `n ≥ 1`), plus affine invariance
   of `PhysicalRC`.
-/

noncomputable section

open Matrix BigOperators Finset

namespace AllSpin

lemma comm_flip {R : Type*} [Ring R] (A B : R) : comm A B = -comm B A := by
  simp [comm]

lemma real_smul_mat {α : Type*} (r : ℝ) (M : Matrix α α ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

/-! ## 1. Auxiliary Hilbert–Schmidt / Adjoint Laplacian Lemmas -/

/-- Frobenius / Hilbert–Schmidt inner product `⟪A, B⟫ = Tr(Aᴴ * B)`. -/
def hsInner {α : Type*} [Fintype α] [DecidableEq α] (A B : Matrix α α ℂ) : ℂ :=
  Matrix.trace (Aᴴ * B)

lemma hsInner_self_eq_sum {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    hsInner A A = ∑ i : α, ∑ j : α, star (A j i) * A j i := by
  simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]

lemma re_star_mul_self_nonneg (z : ℂ) : 0 ≤ (star z * z).re := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
    sub_neg_eq_add]
  exact add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)

lemma hsInner_self_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    hsInner A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hre : (hsInner A A).re = 0 := by rw [h]; simp
    rw [hsInner_self_eq_sum] at hre
    simp only [Complex.re_sum] at hre
    have hnn : ∀ i : α, 0 ≤ ∑ j : α, (star (A j i) * A j i).re := fun i =>
      Finset.sum_nonneg fun j _ => re_star_mul_self_nonneg (A j i)
    have hi0 : ∀ i : α, ∑ j : α, (star (A j i) * A j i).re = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn k)).mp hre i (Finset.mem_univ i)
    ext j i
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => re_star_mul_self_nonneg (A k i))).mp
      (hi0 i) j (Finset.mem_univ j)
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
      sub_neg_eq_add] at hj0
    have hre0 : (A j i).re = 0 := by nlinarith
    have him0 : (A j i).im = 0 := by nlinarith
    exact Complex.ext hre0 him0
  · intro h; subst h; simp [hsInner]

/-- For a Hermitian matrix `S`, `⟪A, [S, [S, B]]⟫ = ⟪[S, A], [S, B]⟫`. -/
lemma hsInner_double_comm {α : Type*} [Fintype α] [DecidableEq α]
    (S A B : Matrix α α ℂ) (hS : Sᴴ = S) :
    hsInner A (comm S (comm S B)) = hsInner (comm S A) (comm S B) := by
  have h1 : (comm S A)ᴴ = -comm S Aᴴ := by
    simp only [comm, conjTranspose_sub, conjTranspose_mul, hS, Matrix.mul_assoc]
    abel
  simp only [hsInner, h1, neg_mul, trace_neg]
  have h2 : Matrix.trace (Aᴴ * comm S (comm S B)) =
      Matrix.trace (comm Aᴴ S * comm S B) := by
    set C := comm S B
    have hc1 : Matrix.trace (Aᴴ * (S * C)) = Matrix.trace (Aᴴ * S * C) := by
      rw [Matrix.mul_assoc]
    have hc2 : Matrix.trace (Aᴴ * (C * S)) = Matrix.trace (S * Aᴴ * C) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Aᴴ * C) S, ← Matrix.mul_assoc]
    change Matrix.trace (Aᴴ * (S * C - C * S)) = Matrix.trace ((Aᴴ * S - S * Aᴴ) * C)
    rw [mul_sub, sub_mul, trace_sub, trace_sub, hc1, hc2]
  rw [h2]
  have h3 : comm Aᴴ S = -comm S Aᴴ := by simp [comm]
  rw [h3, neg_mul, trace_neg]

/-- Double-commutator `SU(2)` Casimir Laplacian on matrices of type `α`. -/
def adCasimir {α : Type*} [Fintype α] [DecidableEq α]
    (Sx Sy Sz : Matrix α α ℂ) : (Matrix α α ℂ) →ₗ[ℂ] (Matrix α α ℂ) where
  toFun X := comm Sx (comm Sx X) + comm Sy (comm Sy X) + comm Sz (comm Sz X)
  map_add' X Y := by
    have hstep : ∀ S : Matrix α α ℂ, comm S (comm S (X + Y)) =
        comm S (comm S X) + comm S (comm S Y) := by
      intro S; simp only [comm, mul_add, add_mul, mul_sub, sub_mul]; abel
    rw [hstep Sx, hstep Sy, hstep Sz]; abel
  map_smul' c X := by
    have hstep : ∀ S : Matrix α α ℂ, comm S (comm S (c • X)) = c • comm S (comm S X) := by
      intro S; simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub, ← smul_sub]
    simp only [RingHom.id_apply, hstep Sx, hstep Sy, hstep Sz, smul_add]

lemma adCasimir_herm_symm {α : Type*} [Fintype α] [DecidableEq α]
    (Sx Sy Sz : Matrix α α ℂ) (hx : Sxᴴ = Sx) (hy : Syᴴ = Sy) (hz : Szᴴ = Sz)
    (A B : Matrix α α ℂ) :
    hsInner A (adCasimir Sx Sy Sz B) = hsInner (adCasimir Sx Sy Sz A) B := by
  have hstep : ∀ S : Matrix α α ℂ, Sᴴ = S →
      hsInner A (comm S (comm S B)) = hsInner (comm S (comm S A)) B := by
    intro S hS
    rw [hsInner_double_comm S A B hS]
    have hrev : hsInner (comm S (comm S A)) B =
        star (hsInner B (comm S (comm S A))) := by
      simp only [hsInner, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    have hrev2 : hsInner (comm S A) (comm S B) =
        star (hsInner (comm S B) (comm S A)) := by
      simp only [hsInner, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [hrev, hrev2, hsInner_double_comm S B A hS]
  simp only [adCasimir, LinearMap.coe_mk, AddHom.coe_mk, hsInner, mul_add, add_mul,
    conjTranspose_add, trace_add]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hstep Sx hx) (hstep Sy hy)) (hstep Sz hz)

lemma adCasimir_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α]
    (Sx Sy Sz : Matrix α α ℂ) (hx : Sxᴴ = Sx) (hy : Syᴴ = Sy) (hz : Szᴴ = Sz)
    (A : Matrix α α ℂ) :
    adCasimir Sx Sy Sz A = 0 ↔ comm A Sx = 0 ∧ comm A Sy = 0 ∧ comm A Sz = 0 := by
  constructor
  · intro h
    have h0 : hsInner A (adCasimir Sx Sy Sz A) = 0 := by rw [h]; simp [hsInner]
    simp only [adCasimir, LinearMap.coe_mk, AddHom.coe_mk] at h0
    have hsum : hsInner A (comm Sx (comm Sx A) + comm Sy (comm Sy A) + comm Sz (comm Sz A)) =
        hsInner (comm Sx A) (comm Sx A) + hsInner (comm Sy A) (comm Sy A) +
          hsInner (comm Sz A) (comm Sz A) := by
      simp only [hsInner, mul_add, trace_add]
      rw [← hsInner, ← hsInner, ← hsInner,
        hsInner_double_comm Sx A A hx, hsInner_double_comm Sy A A hy,
        hsInner_double_comm Sz A A hz]
      rfl
    rw [hsum] at h0
    have hre : (hsInner (comm Sx A) (comm Sx A)).re + (hsInner (comm Sy A) (comm Sy A)).re +
        (hsInner (comm Sz A) (comm Sz A)).re = 0 := by
      have := congrArg Complex.re h0
      simpa using this
    have hnn : ∀ M : Matrix α α ℂ, 0 ≤ (hsInner M M).re := by
      intro M
      rw [hsInner_self_eq_sum]
      simp only [Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => re_star_mul_self_nonneg (M j i)
    have hre_x : (hsInner (comm Sx A) (comm Sx A)).re = 0 := by
      linarith [hnn (comm Sx A), hnn (comm Sy A), hnn (comm Sz A)]
    have hre_y : (hsInner (comm Sy A) (comm Sy A)).re = 0 := by
      linarith [hnn (comm Sx A), hnn (comm Sy A), hnn (comm Sz A)]
    have hre_z : (hsInner (comm Sz A) (comm Sz A)).re = 0 := by
      linarith [hnn (comm Sx A), hnn (comm Sy A), hnn (comm Sz A)]
    have hzero : ∀ M : Matrix α α ℂ, (hsInner M M).re = 0 → M = 0 := by
      intro M hM
      rw [← hsInner_self_eq_zero_iff]
      apply Complex.ext hM
      rw [hsInner_self_eq_sum]
      simp only [Complex.im_sum, Complex.star_def, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, neg_mul]
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      ring
    have hcx : comm Sx A = 0 := hzero _ hre_x
    have hcy : comm Sy A = 0 := hzero _ hre_y
    have hcz : comm Sz A = 0 := hzero _ hre_z
    refine ⟨?_, ?_, ?_⟩
    · rw [comm_flip, hcx, neg_zero]
    · rw [comm_flip, hcy, neg_zero]
    · rw [comm_flip, hcz, neg_zero]
  · rintro ⟨h1, h2, h3⟩
    have h1' : comm Sx A = 0 := by rw [comm_flip, h1, neg_zero]
    have h2' : comm Sy A = 0 := by rw [comm_flip, h2, neg_zero]
    have h3' : comm Sz A = 0 := by rw [comm_flip, h3, neg_zero]
    change comm Sx (comm Sx A) + comm Sy (comm Sy A) + comm Sz (comm Sz A) = 0
    rw [h1', h2', h3']; simp [comm]

/-- `ker(adCasimir) ∩ im(adCasimir) = {0}` by Hilbert–Schmidt self-adjointness. -/
lemma adCasimir_ker_inter_range {α : Type*} [Fintype α] [DecidableEq α]
    (Sx Sy Sz : Matrix α α ℂ) (hx : Sxᴴ = Sx) (hy : Syᴴ = Sy) (hz : Szᴴ = Sz)
    (X : Matrix α α ℂ)
    (hker : adCasimir Sx Sy Sz X = 0)
    (hrange : ∃ W, adCasimir Sx Sy Sz W = X) : X = 0 := by
  rcases hrange with ⟨W, rfl⟩
  rw [← hsInner_self_eq_zero_iff]
  rw [← adCasimir_herm_symm Sx Sy Sz hx hy hz W (adCasimir Sx Sy Sz W)]
  rw [hker]
  simp [hsInner]

/-- Every matrix decomposes as `ker(adCasimir) + im(adCasimir)` in finite dimensions. -/
lemma adCasimir_decomp {α : Type*} [Fintype α] [DecidableEq α]
    (Sx Sy Sz : Matrix α α ℂ) (hx : Sxᴴ = Sx) (hy : Syᴴ = Sy) (hz : Szᴴ = Sz)
    (E : Matrix α α ℂ) :
    ∃ E0 W : Matrix α α ℂ,
      adCasimir Sx Sy Sz E0 = 0 ∧ E = E0 + adCasimir Sx Sy Sz W := by
  let L := adCasimir Sx Sy Sz
  have hdisj : LinearMap.ker L ⊓ LinearMap.range L = ⊥ := by
    rw [eq_bot_iff]
    intro X ⟨hker, hrange⟩
    exact adCasimir_ker_inter_range Sx Sy Sz hx hy hz X hker hrange
  have htop : LinearMap.ker L ⊔ LinearMap.range L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker L) (LinearMap.range L)
    have h2 := LinearMap.finrank_range_add_finrank_ker L
    rw [hdisj, finrank_bot, add_zero] at h1
    omega
  have hmem : E ∈ LinearMap.ker L ⊔ LinearMap.range L := by rw [htop]; trivial
  rcases Submodule.mem_sup.mp hmem with ⟨E0, hE0, Y, ⟨W, rfl⟩, rfl⟩
  exact ⟨E0, W, hE0, rfl⟩

lemma adCasimir_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (Sx Sy Sz : Matrix α α ℂ) (hx : Sxᴴ = Sx) (hy : Syᴴ = Sy) (hz : Szᴴ = Sz)
    (X : Matrix α α ℂ) :
    (adCasimir Sx Sy Sz X)ᴴ = adCasimir Sx Sy Sz Xᴴ := by
  have hstep : ∀ S : Matrix α α ℂ, Sᴴ = S →
      (comm S (comm S X))ᴴ = comm S (comm S Xᴴ) := by
    intro S hS
    simp only [comm, conjTranspose_sub, conjTranspose_mul, hS]
    noncomm_ring
  simp only [adCasimir, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_add,
    hstep Sx hx, hstep Sy hy, hstep Sz hz]

/-! ## 2. Three-Site Total Spin Generators and `SU(2)` Averaging of `E` -/

/-- Three-site total spin generators `S₁₂₃^α = S^α ⊗ I ⊗ I + I ⊗ S^α ⊗ I + I ⊗ I ⊗ S^α`. -/
def S3op (n : ℕ) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Site3 n) (Site3 n) ℂ :=
  embed12 n (kron S 1 + kron 1 S) + kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (kron 1 S)

lemma kron_conjTranspose {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (kron A B)ᴴ = kron Aᴴ Bᴴ := by
  ext p q; simp [kron, conjTranspose_apply, mul_comm]

lemma S2x_conjTranspose (n : ℕ) : (S2x n)ᴴ = S2x n := by
  simp [S2x, conjTranspose_add, kron_conjTranspose, SxMat_conjTranspose]

lemma S2y_conjTranspose (n : ℕ) : (S2y n)ᴴ = S2y n := by
  simp [S2y, conjTranspose_add, kron_conjTranspose, SyMat_conjTranspose]

lemma S2z_conjTranspose (n : ℕ) : (S2z n)ᴴ = S2z n := by
  simp [S2z, conjTranspose_add, kron_conjTranspose, SzMat_conjTranspose]

lemma S3op_conjTranspose (n : ℕ) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hS : Sᴴ = S) :
    (S3op n S)ᴴ = S3op n S := by
  simp [S3op, conjTranspose_add, embed12_conjTranspose, kron_conjTranspose, hS]

lemma embed12_mul (n : ℕ) (A B : Matrix (Site2 n) (Site2 n) ℂ) :
    embed12 n (A * B) = embed12 n A * embed12 n B := by
  ext p q
  simp only [embed12, mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h3 : p.2.2 = q.2.2
  · rw [if_pos h3]
    have hsum : ∀ a b : Fin (n + 1),
        (∑ c : Fin (n + 1),
          (if p.2.2 = c then A (p.1, p.2.1) (a, b) else 0) *
          (if c = q.2.2 then B (a, b) (q.1, q.2.1) else 0)) =
        A (p.1, p.2.1) (a, b) * B (a, b) (q.1, q.2.1) := by
      intro a b
      rw [Finset.sum_eq_single p.2.2]
      · simp [h3]
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum]
  · rw [if_neg h3]
    symm
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro c _
    by_cases hc : p.2.2 = c
    · subst hc; simp [h3]
    · simp [hc]

lemma embed23_mul (n : ℕ) (A B : Matrix (Site2 n) (Site2 n) ℂ) :
    embed23 n (A * B) = embed23 n A * embed23 n B := by
  ext p q
  symm
  simp only [embed23, mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h1 : p.1 = q.1
  · rw [if_pos h1, Finset.sum_eq_single p.1]
    · simp [h1]
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg h1]
    apply Finset.sum_eq_zero; intro a _
    by_cases ha : p.1 = a
    · subst ha; simp [h1]
    · simp [ha]

lemma comm_site3_embed12 (n : ℕ) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (X : Matrix (Site2 n) (Site2 n) ℂ) :
    comm (kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (kron 1 S)) (embed12 n X) = 0 := by
  ext p q
  simp only [comm, Matrix.sub_apply, Matrix.zero_apply, mul_apply, kron, embed12, Matrix.of_apply,
    one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single p.2.1]
    · rw [Finset.sum_eq_single q.2.2]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single q.1]
        · rw [Finset.sum_eq_single q.2.1]
          · rw [Finset.sum_eq_single p.2.2]
            · simp only [↓reduceIte, one_mul, mul_one]; ring
            · intro c _ hc; simp [Ne.symm hc]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma S3op_eq_embed23 (n : ℕ) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    S3op n S = embed23 n (kron S 1 + kron 1 S) +
      embed12 n (kron S (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) := by
  ext p q
  simp only [S3op, embed12, embed23, kron, Matrix.add_apply, Matrix.of_apply, one_apply]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2.1 = q.2.1 <;> by_cases h3 : p.2.2 = q.2.2 <;>
    simp [h1, h2, h3] <;> ring

lemma comm_site1_embed23 (n : ℕ) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (X : Matrix (Site2 n) (Site2 n) ℂ) :
    comm (embed12 n (kron S (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))) (embed23 n X) = 0 := by
  ext p q
  simp only [comm, Matrix.sub_apply, Matrix.zero_apply, mul_apply, kron, embed12, embed23,
    Matrix.of_apply, one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single q.1]
  · rw [Finset.sum_eq_single p.2.1]
    · rw [Finset.sum_eq_single p.2.2]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single p.1]
        · rw [Finset.sum_eq_single q.2.1]
          · rw [Finset.sum_eq_single q.2.2]
            · simp only [↓reduceIte, mul_one, mul_comm, sub_self]
            · intro c _ hc; simp [hc]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha; simp [Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma comm_S3op_embed12 (n : ℕ) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (X : Matrix (Site2 n) (Site2 n) ℂ) :
    comm (S3op n S) (embed12 n X) = embed12 n (comm (kron S 1 + kron 1 S) X) := by
  have h1 : comm (embed12 n (kron S 1 + kron 1 S)) (embed12 n X) =
      embed12 n (comm (kron S 1 + kron 1 S) X) := by
    simp only [comm, ← embed12_mul]; ext p q; simp [embed12]; split_ifs <;> simp
  have h2 := comm_site3_embed12 n S X
  calc comm (S3op n S) (embed12 n X)
      = comm (embed12 n (kron S 1 + kron 1 S)) (embed12 n X) +
        comm (kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (kron 1 S)) (embed12 n X) := by
          simp only [S3op, comm, add_mul, mul_add]; abel
    _ = embed12 n (comm (kron S 1 + kron 1 S) X) := by rw [h1, h2, add_zero]

lemma comm_S3op_embed23 (n : ℕ) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (X : Matrix (Site2 n) (Site2 n) ℂ) :
    comm (S3op n S) (embed23 n X) = embed23 n (comm (kron S 1 + kron 1 S) X) := by
  have h1 : comm (embed23 n (kron S 1 + kron 1 S)) (embed23 n X) =
      embed23 n (comm (kron S 1 + kron 1 S) X) := by
    simp only [comm, ← embed23_mul]; ext p q; simp [embed23]; split_ifs <;> simp
  have h2 := comm_site1_embed23 n S X
  calc comm (S3op n S) (embed23 n X)
      = comm (embed23 n (kron S 1 + kron 1 S)) (embed23 n X) +
        comm (embed12 n (kron S (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))) (embed23 n X) := by
          rw [S3op_eq_embed23]; simp only [comm, add_mul, mul_add]; abel
    _ = embed23 n (comm (kron S 1 + kron 1 S) X) := by rw [h1, h2, add_zero]

/-- **SU(2)-invariant Hermitianization of `E` in `PhysicalRC` (M00, lines 34–39 & 56–62)**:
If `h` is `SU(2)`-invariant and Hermitian and satisfies `PhysicalRC n h` with an arbitrary
two-site operator `E`, then `PhysicalRC n h` holds with an `SU(2)`-invariant Hermitian `E'`. -/
theorem physicalRC_su2_hermitian_E (n : ℕ) (h : Matrix (Site2 n) (Site2 n) ℂ)
    (hinv : IsSU2Invariant2 n h) (hh : hᴴ = h) (hrc : PhysicalRC n h) :
    ∃ E : Matrix (Site2 n) (Site2 n) ℂ,
      IsSU2Invariant2 n E ∧ Eᴴ = E ∧
      reshetikhinD (embed12 n h) (embed23 n h) = embed23 n E - embed12 n E := by
  rcases physicalRC_hermitian_E n h hh hrc with ⟨Eh, _, hEeq⟩
  let L2 := adCasimir (S2x n) (S2y n) (S2z n)
  let L3 := adCasimir (S3op n (SxMat n)) (S3op n (SyMat n)) (S3op n (SzMat n))
  have hx2 := S2x_conjTranspose n
  have hy2 := S2y_conjTranspose n
  have hz2 := S2z_conjTranspose n
  have hx3 := S3op_conjTranspose n (SxMat n) (SxMat_conjTranspose n)
  have hy3 := S3op_conjTranspose n (SyMat n) (SyMat_conjTranspose n)
  have hz3 := S3op_conjTranspose n (SzMat n) (SzMat_conjTranspose n)
  rcases adCasimir_decomp (S2x n) (S2y n) (S2z n) hx2 hy2 hz2 Eh with ⟨E0, W, hE0ker, hEdecomp⟩
  have hinter : ∀ X : Matrix (Site2 n) (Site2 n) ℂ,
      L3 (embed23 n X - embed12 n X) = embed23 n (L2 X) - embed12 n (L2 X) := by
    intro X
    have hstep : ∀ S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        comm (S3op n S) (comm (S3op n S) (embed23 n X - embed12 n X)) =
        embed23 n (comm (kron S 1 + kron 1 S) (comm (kron S 1 + kron 1 S) X)) -
        embed12 n (comm (kron S 1 + kron 1 S) (comm (kron S 1 + kron 1 S) X)) := by
      intro S
      have hsub : comm (S3op n S) (embed23 n X - embed12 n X) =
          embed23 n (comm (kron S 1 + kron 1 S) X) - embed12 n (comm (kron S 1 + kron 1 S) X) := by
        rw [← comm_S3op_embed23, ← comm_S3op_embed12]
        simp [comm, mul_sub, sub_mul]; abel
      rw [hsub]
      have hsub2 : comm (S3op n S)
          (embed23 n (comm (kron S 1 + kron 1 S) X) - embed12 n (comm (kron S 1 + kron 1 S) X)) =
          comm (S3op n S) (embed23 n (comm (kron S 1 + kron 1 S) X)) -
          comm (S3op n S) (embed12 n (comm (kron S 1 + kron 1 S) X)) := by
        simp [comm, mul_sub, sub_mul]; abel
      rw [hsub2, comm_S3op_embed23, comm_S3op_embed12]
    change comm (S3op n (SxMat n)) (comm (S3op n (SxMat n)) (embed23 n X - embed12 n X)) +
           comm (S3op n (SyMat n)) (comm (S3op n (SyMat n)) (embed23 n X - embed12 n X)) +
           comm (S3op n (SzMat n)) (comm (S3op n (SzMat n)) (embed23 n X - embed12 n X)) =
           embed23 n (L2 X) - embed12 n (L2 X)
    rw [hstep (SxMat n), hstep (SyMat n), hstep (SzMat n)]
    change _ = embed23 n (comm (S2x n) (comm (S2x n) X) + comm (S2y n) (comm (S2y n) X) +
                          comm (S2z n) (comm (S2z n) X)) -
               embed12 n (comm (S2x n) (comm (S2x n) X) + comm (S2y n) (comm (S2y n) X) +
                          comm (S2z n) (comm (S2z n) X))
    simp only [embed23_add, embed12_add, S2x, S2y, S2z]
    abel
  have hDker : L3 (reshetikhinD (embed12 n h) (embed23 n h)) = 0 := by
    rw [adCasimir_eq_zero_iff _ _ _ hx3 hy3 hz3]
    have hcomm_D : ∀ S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        comm h (kron S 1 + kron 1 S) = 0 →
        comm (reshetikhinD (embed12 n h) (embed23 n h)) (S3op n S) = 0 := by
      intro S hS
      have hS' : comm (kron S 1 + kron 1 S) h = 0 := by rw [comm_flip, hS, neg_zero]
      have h12 : comm (S3op n S) (embed12 n h) = 0 := by
        rw [comm_S3op_embed12, hS']; ext p q; simp [embed12]
      have h23 : comm (S3op n S) (embed23 n h) = 0 := by
        rw [comm_S3op_embed23, hS']; ext p q; simp [embed23]
      have hc12 : S3op n S * embed12 n h = embed12 n h * S3op n S := sub_eq_zero.mp h12
      have hc23 : S3op n S * embed23 n h = embed23 n h * S3op n S := sub_eq_zero.mp h23
      rw [comm_flip, reshetikhinD_expand]
      simp only [comm, sq, mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_assoc]
      have h2m : ∀ M : Matrix (Site3 n) (Site3 n) ℂ, S3op n S * (2 * M) = 2 * (S3op n S * M) := by
        intro M; noncomm_ring
      have hm2 : ∀ M : Matrix (Site3 n) (Site3 n) ℂ, (2 * M) * S3op n S = 2 * (M * S3op n S) := by
        intro M; noncomm_ring
      simp only [h2m, hm2]
      have hl : ∀ X Y : Matrix (Site3 n) (Site3 n) ℂ,
          S3op n S * X = X * S3op n S → S3op n S * Y = Y * S3op n S →
          S3op n S * (X * Y) = (X * Y) * S3op n S := by
        intro X Y hX hY; rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, ← Matrix.mul_assoc]
      have h12_2 : S3op n S * (embed12 n h * embed12 n h) = (embed12 n h * embed12 n h) * S3op n S := hl _ _ hc12 hc12
      have h23_2 : S3op n S * (embed23 n h * embed23 n h) = (embed23 n h * embed23 n h) * S3op n S := hl _ _ hc23 hc23
      have h1223 : S3op n S * (embed12 n h * embed23 n h) = (embed12 n h * embed23 n h) * S3op n S := hl _ _ hc12 hc23
      have h2312 : S3op n S * (embed23 n h * embed12 n h) = (embed23 n h * embed12 n h) * S3op n S := hl _ _ hc23 hc12
      have h122312 : S3op n S * (embed12 n h * (embed23 n h * embed12 n h)) =
          (embed12 n h * (embed23 n h * embed12 n h)) * S3op n S := hl _ _ hc12 h2312
      have h231223 : S3op n S * (embed23 n h * (embed12 n h * embed23 n h)) =
          (embed23 n h * (embed12 n h * embed23 n h)) * S3op n S := hl _ _ hc23 h1223
      have h23_122 : S3op n S * (embed23 n h * (embed12 n h * embed12 n h)) =
          (embed23 n h * (embed12 n h * embed12 n h)) * S3op n S := hl _ _ hc23 h12_2
      have h122_23 : S3op n S * (embed12 n h * (embed12 n h * embed23 n h)) =
          (embed12 n h * (embed12 n h * embed23 n h)) * S3op n S := hl _ _ hc12 h1223
      have h12_232 : S3op n S * (embed12 n h * (embed23 n h * embed23 n h)) =
          (embed12 n h * (embed23 n h * embed23 n h)) * S3op n S := hl _ _ hc12 h23_2
      have h232_12 : S3op n S * (embed23 n h * (embed23 n h * embed12 n h)) =
          (embed23 n h * (embed23 n h * embed12 n h)) * S3op n S := hl _ _ hc23 h2312
      simp only [h122312, h231223, h23_122, h122_23, h12_232, h232_12, Matrix.mul_assoc]
      abel
    exact ⟨hcomm_D _ hinv.1, hcomm_D _ hinv.2.1, hcomm_D _ hinv.2.2⟩
  have hE0_3ker : L3 (embed23 n E0 - embed12 n E0) = 0 := by
    rw [hinter E0, hE0ker]
    ext p q; simp [embed23, embed12]
  have hW_zero : embed23 n (L2 W) - embed12 n (L2 W) = 0 := by
    have hdiff : embed23 n (L2 W) - embed12 n (L2 W) =
        reshetikhinD (embed12 n h) (embed23 n h) - (embed23 n E0 - embed12 n E0) := by
      rw [hEeq, hEdecomp, embed23_add, embed12_add]; abel
    apply adCasimir_ker_inter_range _ _ _ hx3 hy3 hz3
    · rw [hdiff, map_sub, hDker, hE0_3ker, sub_zero]
    · exact ⟨embed23 n W - embed12 n W, hinter W⟩
  have hE0_rc : reshetikhinD (embed12 n h) (embed23 n h) = embed23 n E0 - embed12 n E0 := by
    rw [hEeq, hEdecomp, embed23_add, embed12_add]
    have : embed23 n E0 + embed23 n (L2 W) - (embed12 n E0 + embed12 n (L2 W)) =
        (embed23 n E0 - embed12 n E0) + (embed23 n (L2 W) - embed12 n (L2 W)) := by abel
    rw [this, hW_zero, add_zero]
  refine ⟨(1 / 2 : ℂ) • (E0 + E0ᴴ), ?_, ?_, ?_⟩
  · unfold IsSU2Invariant2
    rw [← adCasimir_eq_zero_iff (S2x n) (S2y n) (S2z n) hx2 hy2 hz2]
    have hE0Hker : L2 E0ᴴ = 0 := by
      have hc := adCasimir_conjTranspose (S2x n) (S2y n) (S2z n) hx2 hy2 hz2 E0
      change adCasimir (S2x n) (S2y n) (S2z n) E0ᴴ = 0
      rw [← hc, hE0ker, conjTranspose_zero]
    change L2 ((1 / 2 : ℂ) • (E0 + E0ᴴ)) = 0
    rw [map_smul, map_add, hE0ker, hE0Hker, add_zero, smul_zero]
  · simp [conjTranspose_smul, conjTranspose_add, add_comm]
  · have hD_herm : (reshetikhinD (embed12 n h) (embed23 n h))ᴴ =
        reshetikhinD (embed12 n h) (embed23 n h) :=
      reshetikhinD_conjTranspose _ _ (by rw [embed12_conjTranspose, hh]) (by rw [embed23_conjTranspose, hh])
    have hE0H_rc : reshetikhinD (embed12 n h) (embed23 n h) = embed23 n E0ᴴ - embed12 n E0ᴴ := by
      rw [← hD_herm, hE0_rc, conjTranspose_sub, embed23_conjTranspose, embed12_conjTranspose]
    rw [embed23_smul, embed12_smul, embed23_add, embed12_add]
    ext p q
    have h1 := congrFun (congrFun hE0_rc p) q
    have h2 := congrFun (congrFun hE0H_rc p) q
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (h1 + h2) / 2

/-! ## 3. Affine Invariance of `PhysicalRC` -/

lemma embed12_one (n : ℕ) : embed12 n 1 = 1 := by
  ext p q
  simp only [embed12, Matrix.of_apply, one_apply]
  by_cases h : p = q
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; exact h (Prod.ext (Prod.mk.inj h2).1 (Prod.ext (Prod.mk.inj h2).2 h1))
    · rfl
    · rfl

lemma embed23_one (n : ℕ) : embed23 n 1 = 1 := by
  ext p q
  simp only [embed23, Matrix.of_apply, one_apply]
  by_cases h : p = q
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; exact h (Prod.ext h1 (Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h2).2))
    · rfl
    · rfl

theorem PhysicalRC.affine {n : ℕ} {h : Matrix (Site2 n) (Site2 n) ℂ}
    (hrc : PhysicalRC n h) (α β : ℂ) :
    PhysicalRC n (α • h + β • (1 : Matrix (Site2 n) (Site2 n) ℂ)) := by
  rcases hrc with ⟨E, hE⟩
  refine ⟨α ^ 3 • E, ?_⟩
  rw [embed12_add, embed23_add, embed12_smul, embed23_smul, embed12_smul, embed23_smul,
    embed12_one, embed23_one, embed23_smul, embed12_smul, ← smul_sub, ← hE]
  set A := embed12 n h
  set B := embed23 n h
  have hcomm : comm (α • A + β • (1 : Matrix (Site3 n) (Site3 n) ℂ))
      (α • B + β • (1 : Matrix (Site3 n) (Site3 n) ℂ)) = α ^ 2 • comm A B := by
    simp only [comm, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      smul_add, smul_sub, smul_smul, show α * α = α ^ 2 by ring, mul_comm β α]
    abel
  unfold reshetikhinD
  rw [hcomm]
  simp only [comm, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_add, smul_sub, smul_smul, show α * α ^ 2 = α ^ 3 by ring, show α ^ 2 * α = α ^ 3 by ring,
    mul_comm β (α ^ 2)]
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul,
    show α * α ^ 2 = α ^ 3 by ring]
  abel

/-! ## 4. Explicit Singlet Projector `P₀` and Brauer / Temperley–Lieb Relations -/

/-- Explicit physical singlet projector `P₀ = |0,0⟩⟨0,0|` on `V_S ⊗ V_S`. -/
def singletProj (n : ℕ) : Matrix (Site2 n) (Site2 n) ℂ :=
  Matrix.of fun p q =>
    if p.1.val + p.2.val = n ∧ q.1.val + q.2.val = n then
      ((-1 : ℂ) ^ (p.1.val + q.1.val)) / ((n + 1 : ℕ) : ℂ)
    else 0

lemma singletProj_conjTranspose (n : ℕ) : (singletProj n)ᴴ = singletProj n := by
  ext p q
  simp only [singletProj, conjTranspose_apply, Matrix.of_apply]
  by_cases h : p.1.val + p.2.val = n ∧ q.1.val + q.2.val = n
  · rw [if_pos ⟨h.2, h.1⟩, if_pos h]; simp [add_comm]
  · have h' : ¬ (q.1.val + q.2.val = n ∧ p.1.val + p.2.val = n) := fun ⟨a, b⟩ => h ⟨b, a⟩
    rw [if_neg h', if_neg h]; simp

lemma singletProj_sq (n : ℕ) : singletProj n * singletProj n = singletProj n := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  ext p q
  simp only [singletProj, mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hpq : p.1.val + p.2.val = n ∧ q.1.val + q.2.val = n
  · rw [if_pos hpq]
    have hinner : ∀ a : Fin (n + 1),
        (∑ b : Fin (n + 1),
          (if p.1.val + p.2.val = n ∧ a.val + b.val = n then (-1 : ℂ) ^ (p.1.val + a.val) / ↑(n + 1) else 0) *
          (if a.val + b.val = n ∧ q.1.val + q.2.val = n then (-1 : ℂ) ^ (a.val + q.1.val) / ↑(n + 1) else 0)) =
        (-1 : ℂ) ^ (p.1.val + q.1.val) / ((n + 1 : ℕ) : ℂ) ^ 2 := by
      intro a
      let b0 : Fin (n + 1) := ⟨n - a.val, by omega⟩
      rw [Finset.sum_eq_single b0]
      · have hab : a.val + b0.val = n := by dsimp [b0]; omega
        rw [if_pos ⟨hpq.1, hab⟩, if_pos ⟨hab, hpq.2⟩]
        have hsign : (-1 : ℂ) ^ (p.1.val + a.val) * (-1 : ℂ) ^ (a.val + q.1.val) =
            (-1 : ℂ) ^ (p.1.val + q.1.val) := by
          rw [← pow_add]
          have : p.1.val + a.val + (a.val + q.1.val) = p.1.val + q.1.val + 2 * a.val := by omega
          rw [this, pow_add, pow_mul]; norm_num
        field_simp [hn]
        exact hsign
      · intro b _ hb
        have hne : a.val + b.val ≠ n := by intro h; apply hb; ext; dsimp [b0]; omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn]
  · rw [if_neg hpq]
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    by_cases h1 : p.1.val + p.2.val = n
    · have h2 : q.1.val + q.2.val ≠ n := fun h => hpq ⟨h1, h⟩
      simp [h2]
    · simp [h1]

lemma swapOp_mul_singletProj (n : ℕ) :
    swapOp n * singletProj n = (-1 : ℂ) ^ n • singletProj n := by
  ext p q
  simp only [swapOp, singletProj, mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (p.2, p.1)]
  · simp only [and_self, ↓reduceIte, one_mul]
    by_cases hpq : p.1.val + p.2.val = n ∧ q.1.val + q.2.val = n
    · have hpq' : p.2.val + p.1.val = n ∧ q.1.val + q.2.val = n := ⟨by omega, hpq.2⟩
      rw [if_pos hpq', if_pos hpq]
      have hsign : (-1 : ℂ) ^ (p.2.val + q.1.val) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ (p.1.val + q.1.val) := by
        have h2 : (-1 : ℂ) ^ (2 * p.1.val) = 1 := by rw [pow_mul]; norm_num
        have he : n + (p.1.val + q.1.val) = (p.2.val + q.1.val) + 2 * p.1.val := by omega
        calc (-1 : ℂ) ^ (p.2.val + q.1.val)
            = (-1 : ℂ) ^ (p.2.val + q.1.val) * (-1 : ℂ) ^ (2 * p.1.val) := by rw [h2, mul_one]
          _ = (-1 : ℂ) ^ (n + (p.1.val + q.1.val)) := by rw [← pow_add, ← he]
          _ = (-1 : ℂ) ^ n * (-1 : ℂ) ^ (p.1.val + q.1.val) := pow_add _ _ _
      rw [hsign]; ring
    · have hpq' : ¬ (p.2.val + p.1.val = n ∧ q.1.val + q.2.val = n) := by
        intro ⟨h1, h2⟩; exact hpq ⟨by omega, h2⟩
      rw [if_neg hpq', if_neg hpq, mul_zero]
  · intro r _ hr
    have hne : ¬ (p.1 = r.2 ∧ p.2 = r.1) := fun ⟨h1, h2⟩ => hr (Prod.ext h2.symm h1.symm)
    rw [if_neg hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma singletProj_mul_swapOp (n : ℕ) :
    singletProj n * swapOp n = (-1 : ℂ) ^ n • singletProj n := by
  have h := congrArg Matrix.conjTranspose (swapOp_mul_singletProj n)
  have hswapH : (swapOp n)ᴴ = swapOp n := by
    ext p q; simp only [swapOp, conjTranspose_apply, Matrix.of_apply]
    by_cases h : p.1 = q.2 ∧ p.2 = q.1
    · rw [if_pos ⟨h.2.symm, h.1.symm⟩, if_pos h]; simp
    · have h' : ¬ (q.1 = p.2 ∧ q.2 = p.1) := fun ⟨a, b⟩ => h ⟨b.symm, a.symm⟩
      rw [if_neg h', if_neg h]; simp
  rw [conjTranspose_mul, singletProj_conjTranspose, hswapH, conjTranspose_smul,
    singletProj_conjTranspose] at h
  have hstar : star ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := by simp
  rw [hstar] at h
  exact h

/-- Helper: left-multiplication by `embed12 n (swapOp n)`. -/
lemma embed12_swap_mul (n : ℕ) (M : Matrix (Site3 n) (Site3 n) ℂ) (p q : Site3 n) :
    (embed12 n (swapOp n) * M) p q = M (p.2.1, p.1, p.2.2) q := by
  rw [mul_apply, Finset.sum_eq_single (p.2.1, p.1, p.2.2)]
  · simp [embed12, swapOp]
  · intro r _ hr
    have hne : ¬ (p.2.2 = r.2.2 ∧ p.1 = r.2.1 ∧ p.2.1 = r.1) := by
      intro ⟨h3, h1, h2⟩; exact hr (Prod.ext h2.symm (Prod.ext h1.symm h3.symm))
    simp only [embed12, swapOp, Matrix.of_apply]
    split_ifs with h3 h12
    · exfalso; exact hne ⟨h3, h12.1, h12.2⟩
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: right-multiplication by `embed12 n (swapOp n)`. -/
lemma mul_embed12_swap (n : ℕ) (M : Matrix (Site3 n) (Site3 n) ℂ) (p q : Site3 n) :
    (M * embed12 n (swapOp n)) p q = M p (q.2.1, q.1, q.2.2) := by
  rw [mul_apply, Finset.sum_eq_single (q.2.1, q.1, q.2.2)]
  · simp [embed12, swapOp]
  · intro r _ hr
    have hne : ¬ (r.2.2 = q.2.2 ∧ r.1 = q.2.1 ∧ r.2.1 = q.1) := by
      intro ⟨h3, h1, h2⟩; exact hr (Prod.ext h1 (Prod.ext h2 h3))
    simp only [embed12, swapOp, Matrix.of_apply]
    split_ifs with h3 h12
    · exfalso; exact hne ⟨h3, h12.1, h12.2⟩
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: left-multiplication by `embed23 n (swapOp n)`. -/
lemma embed23_swap_mul (n : ℕ) (M : Matrix (Site3 n) (Site3 n) ℂ) (p q : Site3 n) :
    (embed23 n (swapOp n) * M) p q = M (p.1, p.2.2, p.2.1) q := by
  rw [mul_apply, Finset.sum_eq_single (p.1, p.2.2, p.2.1)]
  · simp [embed23, swapOp]
  · intro r _ hr
    have hne : ¬ (p.1 = r.1 ∧ p.2.1 = r.2.2 ∧ p.2.2 = r.2.1) := by
      intro ⟨h1, h2, h3⟩; exact hr (Prod.ext h1.symm (Prod.ext h3.symm h2.symm))
    simp only [embed23, swapOp, Matrix.of_apply]
    split_ifs with h1 h23
    · exfalso; exact hne ⟨h1, h23.1, h23.2⟩
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: right-multiplication by `embed23 n (swapOp n)`. -/
lemma mul_embed23_swap (n : ℕ) (M : Matrix (Site3 n) (Site3 n) ℂ) (p q : Site3 n) :
    (M * embed23 n (swapOp n)) p q = M p (q.1, q.2.2, q.2.1) := by
  rw [mul_apply, Finset.sum_eq_single (q.1, q.2.2, q.2.1)]
  · simp [embed23, swapOp]
  · intro r _ hr
    have hne : ¬ (r.1 = q.1 ∧ r.2.1 = q.2.2 ∧ r.2.2 = q.2.1) := by
      intro ⟨h1, h2, h3⟩; exact hr (Prod.ext h1 (Prod.ext h2 h3))
    simp only [embed23, swapOp, Matrix.of_apply]
    split_ifs with h1 h23
    · exfalso; exact hne ⟨h1, h23.1, h23.2⟩
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Explicit product `K₁ * K₂` on `Site3 n`. -/
lemma singletProj_12_mul_23 (n : ℕ) (p q : Site3 n) :
    (embed12 n (singletProj n) * embed23 n (singletProj n)) p q =
      if p.2.2 = q.1 ∧ p.1.val + p.2.1.val = n ∧ q.2.1.val + q.2.2.val = n then
        (-1 : ℂ) ^ (p.1.val + n + q.2.1.val) / ((n + 1 : ℕ) : ℂ) ^ 2
      else 0 := by
  simp only [mul_apply, embed12, embed23, singletProj, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hpq : p.2.2 = q.1 ∧ p.1.val + p.2.1.val = n ∧ q.2.1.val + q.2.2.val = n
  · rcases hpq with ⟨h31, hp12, hq23⟩
    rw [if_pos ⟨h31, hp12, hq23⟩]
    let b0 : Fin (n + 1) := ⟨n - q.1.val, by omega⟩
    rw [Finset.sum_eq_single q.1]
    · rw [Finset.sum_eq_single b0]
      · rw [Finset.sum_eq_single p.2.2]
        · have hqb : q.1.val + b0.val = n := by dsimp [b0]; omega
          have hbp : b0.val + p.2.2.val = n := by dsimp [b0]; rw [h31]; omega
          rw [if_pos rfl, if_pos ⟨hp12, hqb⟩, if_pos rfl, if_pos ⟨hbp, hq23⟩,
            div_mul_div_comm, ← pow_add, ← sq]
          congr 1; congr 1; omega
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; apply Finset.sum_eq_zero; intro c _
        have hne : q.1.val + b.val ≠ n := by intro h; apply hb; ext; dsimp [b0]; omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hpq]
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro c _
    by_cases h1 : p.2.2 = c
    · subst h1
      by_cases h2 : a = q.1
      · subst h2
        by_cases h3 : p.1.val + p.2.1.val = n
        · by_cases h4 : q.2.1.val + q.2.2.val = n
          · have hne : p.2.2 ≠ q.1 := fun h => hpq ⟨h, h3, h4⟩
            by_cases hab : q.1.val + b.val = n
            · have hbc : b.val + p.2.2.val ≠ n := fun h => hne (by ext; omega)
              simp [hbc]
            · simp [hab]
          · simp [h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]

/-- Explicit product `K₂ * K₁` on `Site3 n`. -/
lemma singletProj_23_mul_12 (n : ℕ) (p q : Site3 n) :
    (embed23 n (singletProj n) * embed12 n (singletProj n)) p q =
      if p.1 = q.2.2 ∧ p.2.1.val + p.2.2.val = n ∧ q.1.val + q.2.1.val = n then
        (-1 : ℂ) ^ (p.2.1.val + n + q.1.val) / ((n + 1 : ℕ) : ℂ) ^ 2
      else 0 := by
  simp only [mul_apply, embed12, embed23, singletProj, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hpq : p.1 = q.2.2 ∧ p.2.1.val + p.2.2.val = n ∧ q.1.val + q.2.1.val = n
  · rcases hpq with ⟨h13, hp23, hq12⟩
    rw [if_pos ⟨h13, hp23, hq12⟩]
    let b0 : Fin (n + 1) := ⟨n - p.1.val, by omega⟩
    rw [Finset.sum_eq_single p.1]
    · rw [Finset.sum_eq_single b0]
      · rw [Finset.sum_eq_single q.2.2]
        · have hab : p.1.val + b0.val = n := by dsimp [b0]; omega
          have hbc : b0.val + q.2.2.val = n := by dsimp [b0]; rw [← h13]; omega
          rw [if_pos rfl, if_pos ⟨hp23, hbc⟩, if_pos rfl, if_pos ⟨hab, hq12⟩,
            div_mul_div_comm, ← pow_add, ← sq]
          congr 1; congr 1; omega
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; apply Finset.sum_eq_zero; intro c _
        have hne : p.1.val + b.val ≠ n := by intro h; apply hb; ext; dsimp [b0]; omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hpq]
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro c _
    by_cases h1 : p.1 = a
    · subst h1
      by_cases h2 : c = q.2.2
      · subst h2
        by_cases h3 : p.2.1.val + p.2.2.val = n
        · by_cases h4 : q.1.val + q.2.1.val = n
          · have hne : p.1 ≠ q.2.2 := fun h => hpq ⟨h, h3, h4⟩
            by_cases hab : p.1.val + b.val = n
            · have hbc : b.val + q.2.2.val ≠ n := fun h => hne (by ext; omega)
              simp [hbc]
            · simp [hab]
          · simp [h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]

lemma singletProj_TL12 (n : ℕ) :
    embed12 n (singletProj n) * embed23 n (singletProj n) * embed12 n (singletProj n) =
      (1 / ((n + 1 : ℕ) : ℂ) ^ 2) • embed12 n (singletProj n) := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  ext p q
  rw [mul_apply]
  simp_rw [singletProj_12_mul_23]
  simp only [embed12, singletProj, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  by_cases hpq : p.2.2 = q.2.2 ∧ p.1.val + p.2.1.val = n ∧ q.1.val + q.2.1.val = n
  · rcases hpq with ⟨h3, hp12, hq12⟩
    rw [if_pos h3, if_pos ⟨hp12, hq12⟩]
    let b0 : Fin (n + 1) := ⟨n - p.2.2.val, by omega⟩
    rw [Finset.sum_eq_single p.2.2]
    · rw [Finset.sum_eq_single b0]
      · rw [Finset.sum_eq_single q.2.2]
        · have hb : b0.val + q.2.2.val = n := by dsimp [b0]; rw [← h3]; omega
          have hab : p.2.2.val + b0.val = n := by dsimp [b0]; omega
          have hcond1 : p.2.2 = p.2.2 ∧ p.1.val + p.2.1.val = n ∧ b0.val + q.2.2.val = n := ⟨rfl, hp12, hb⟩
          have hcond2 : p.2.2.val + b0.val = n ∧ q.1.val + q.2.1.val = n := ⟨hab, hq12⟩
          simp only [hcond1, hcond2, and_self, ↓reduceIte]
          have hsign : (-1 : ℂ) ^ (p.1.val + n + b0.val) * (-1 : ℂ) ^ (p.2.2.val + q.1.val) =
              (-1 : ℂ) ^ (p.1.val + q.1.val) := by
            rw [← pow_add]
            have : p.1.val + n + b0.val + (p.2.2.val + q.1.val) = p.1.val + q.1.val + 2 * n := by omega
            rw [this, pow_add, pow_mul]; norm_num
          rw [div_mul_div_comm, hsign]; ring
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; apply Finset.sum_eq_zero; intro c _
        have hne : p.2.2.val + b.val ≠ n := by intro h; apply hb; ext; dsimp [b0]; omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hrhs : (if p.2.2 = q.2.2 then
        if p.1.val + p.2.1.val = n ∧ q.1.val + q.2.1.val = n then
          (-1 : ℂ) ^ (p.1.val + q.1.val) / ↑(n + 1) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · exfalso; exact hpq ⟨h1, h2.1, h2.2⟩
      · rfl
      · rfl
    rw [hrhs, mul_zero]
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro c _
    by_cases h1 : p.2.2 = a
    · subst h1
      by_cases h2 : c = q.2.2
      · subst h2
        by_cases h3 : p.1.val + p.2.1.val = n
        · by_cases h4 : q.1.val + q.2.1.val = n
          · have hne : p.2.2 ≠ q.2.2 := fun h => hpq ⟨h, h3, h4⟩
            by_cases h5 : b.val + q.2.2.val = n
            · have h6 : p.2.2.val + b.val ≠ n := fun h => hne (by ext; omega)
              simp [h6]
            · simp [h5]
          · simp [h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]

lemma singletProj_TL23 (n : ℕ) :
    embed23 n (singletProj n) * embed12 n (singletProj n) * embed23 n (singletProj n) =
      (1 / ((n + 1 : ℕ) : ℂ) ^ 2) • embed23 n (singletProj n) := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  ext p q
  rw [mul_apply]
  simp_rw [singletProj_23_mul_12]
  simp only [embed23, singletProj, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  by_cases hpq : p.1 = q.1 ∧ p.2.1.val + p.2.2.val = n ∧ q.2.1.val + q.2.2.val = n
  · rcases hpq with ⟨h1, hp23, hq23⟩
    rw [if_pos h1, if_pos ⟨hp23, hq23⟩]
    let b0 : Fin (n + 1) := ⟨n - p.1.val, by omega⟩
    rw [Finset.sum_eq_single q.1]
    · rw [Finset.sum_eq_single b0]
      · rw [Finset.sum_eq_single p.1]
        · have hab : q.1.val + b0.val = n := by dsimp [b0]; rw [← h1]; omega
          have hbc : b0.val + p.1.val = n := by dsimp [b0]; omega
          have hcond1 : p.1 = p.1 ∧ p.2.1.val + p.2.2.val = n ∧ q.1.val + b0.val = n := ⟨rfl, hp23, hab⟩
          have hcond2 : b0.val + p.1.val = n ∧ q.2.1.val + q.2.2.val = n := ⟨hbc, hq23⟩
          simp only [hcond1, hcond2, and_self, ↓reduceIte]
          have hsign : (-1 : ℂ) ^ (p.2.1.val + n + q.1.val) * (-1 : ℂ) ^ (b0.val + q.2.1.val) =
              (-1 : ℂ) ^ (p.2.1.val + q.2.1.val) := by
            rw [← pow_add]
            have : p.2.1.val + n + q.1.val + (b0.val + q.2.1.val) = p.2.1.val + q.2.1.val + 2 * n := by omega
            rw [this, pow_add, pow_mul]; norm_num
          rw [div_mul_div_comm, hsign]; ring
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; apply Finset.sum_eq_zero; intro c _
        have hne : q.1.val + b.val ≠ n := by intro h; apply hb; ext; dsimp [b0]; rw [h1]; omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hrhs : (if p.1 = q.1 then
        if p.2.1.val + p.2.2.val = n ∧ q.2.1.val + q.2.2.val = n then
          (-1 : ℂ) ^ (p.2.1.val + q.2.1.val) / ↑(n + 1) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · exfalso; exact hpq ⟨h1, h2.1, h2.2⟩
      · rfl
      · rfl
    rw [hrhs, mul_zero]
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro c _
    by_cases h1 : p.1 = c
    · subst h1
      by_cases h2 : a = q.1
      · subst h2
        by_cases h3 : p.2.1.val + p.2.2.val = n
        · by_cases h4 : q.2.1.val + q.2.2.val = n
          · have hne : p.1 ≠ q.1 := fun h => hpq ⟨h, h3, h4⟩
            by_cases h5 : q.1.val + b.val = n
            · have h6 : b.val + p.1.val ≠ n := fun h => hne (by ext; omega)
              simp [h6]
            · simp [h5]
          · simp [h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]

lemma brauer_PK2P (n : ℕ) :
    embed12 n (swapOp n) * embed23 n (singletProj n) * embed12 n (swapOp n) =
      embed23 n (swapOp n) * embed12 n (singletProj n) * embed23 n (swapOp n) := by
  ext p q
  rw [mul_embed12_swap, embed12_swap_mul, mul_embed23_swap, embed23_swap_mul]
  simp only [embed12, embed23, singletProj, Matrix.of_apply]

lemma brauer_PQK1 (n : ℕ) :
    embed12 n (swapOp n) * embed23 n (swapOp n) * embed12 n (singletProj n) =
      embed23 n (singletProj n) * embed12 n (swapOp n) * embed23 n (swapOp n) := by
  ext p q
  rw [Matrix.mul_assoc, embed12_swap_mul, embed23_swap_mul, mul_embed23_swap, mul_embed12_swap]
  simp [embed12, embed23, singletProj]

lemma brauer_K1QP (n : ℕ) :
    embed12 n (singletProj n) * embed23 n (swapOp n) * embed12 n (swapOp n) =
      embed23 n (swapOp n) * embed12 n (swapOp n) * embed23 n (singletProj n) := by
  ext p q
  rw [mul_embed12_swap, mul_embed23_swap, Matrix.mul_assoc, embed23_swap_mul, embed12_swap_mul]
  simp [embed12, embed23, singletProj]

lemma brauer_PK2K1 (n : ℕ) :
    embed12 n (swapOp n) * embed23 n (singletProj n) * embed12 n (singletProj n) =
      ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • (embed23 n (swapOp n) * embed12 n (singletProj n)) := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  ext p q
  rw [Matrix.mul_assoc, embed12_swap_mul, singletProj_23_mul_12]
  simp only [Matrix.smul_apply, smul_eq_mul, embed23_swap_mul, embed12, singletProj, Matrix.of_apply]
  by_cases h : p.2.1 = q.2.2 ∧ p.1.val + p.2.2.val = n ∧ q.1.val + q.2.1.val = n
  · rcases h with ⟨h1, h2, h3⟩
    rw [if_pos ⟨h1, h2, h3⟩, if_pos h1, if_pos ⟨h2, h3⟩]
    field_simp [hn]; rw [← pow_add]; congr 1; omega
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; exact h ⟨h1, h2.1, h2.2⟩
    · simp
    · simp

lemma brauer_K1K2P (n : ℕ) :
    embed12 n (singletProj n) * embed23 n (singletProj n) * embed12 n (swapOp n) =
      ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • (embed12 n (singletProj n) * embed23 n (swapOp n)) := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  ext p q
  rw [mul_embed12_swap, singletProj_12_mul_23]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_embed23_swap, embed12, singletProj, Matrix.of_apply]
  by_cases h : p.2.2 = q.2.1 ∧ p.1.val + p.2.1.val = n ∧ q.1.val + q.2.2.val = n
  · rcases h with ⟨h1, h2, h3⟩
    rw [if_pos ⟨h1, h2, h3⟩, if_pos h1, if_pos ⟨h2, h3⟩]
    field_simp [hn]; rw [← pow_add]; congr 1; omega
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; exact h ⟨h1, h2.1, h2.2⟩
    · simp
    · simp

lemma brauer_QK1K2 (n : ℕ) :
    embed23 n (swapOp n) * embed12 n (singletProj n) * embed23 n (singletProj n) =
      ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • (embed12 n (swapOp n) * embed23 n (singletProj n)) := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  ext p q
  rw [Matrix.mul_assoc, embed23_swap_mul, singletProj_12_mul_23]
  simp only [Matrix.smul_apply, smul_eq_mul, embed12_swap_mul, embed23, singletProj, Matrix.of_apply]
  by_cases h : p.2.1 = q.1 ∧ p.1.val + p.2.2.val = n ∧ q.2.1.val + q.2.2.val = n
  · rcases h with ⟨h1, h2, h3⟩
    rw [if_pos ⟨h1, h2, h3⟩, if_pos h1, if_pos ⟨h2, h3⟩]
    field_simp [hn]; rw [← pow_add]; congr 1; omega
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; exact h ⟨h1, h2.1, h2.2⟩
    · simp
    · simp

lemma brauer_K2K1Q (n : ℕ) :
    embed23 n (singletProj n) * embed12 n (singletProj n) * embed23 n (swapOp n) =
      ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • (embed23 n (singletProj n) * embed12 n (swapOp n)) := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  ext p q
  rw [mul_embed23_swap, singletProj_23_mul_12]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_embed12_swap, embed23, singletProj, Matrix.of_apply]
  by_cases h : p.1 = q.2.1 ∧ p.2.1.val + p.2.2.val = n ∧ q.1.val + q.2.2.val = n
  · rcases h with ⟨h1, h2, h3⟩
    rw [if_pos ⟨h1, h2, h3⟩, if_pos h1, if_pos ⟨h2, h3⟩]
    field_simp [hn]; rw [← pow_add]; congr 1; omega
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; exact h ⟨h1, h2.1, h2.2⟩
    · simp
    · simp

lemma brauer_K1QK1 (n : ℕ) :
    embed12 n (singletProj n) * embed23 n (swapOp n) * embed12 n (singletProj n) =
      (1 / ((n + 1 : ℕ) : ℂ)) • embed12 n (singletProj n) := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  ext p q
  rw [Matrix.mul_assoc, mul_apply]
  simp only [embed23_swap_mul, embed12, singletProj, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  by_cases hpq : p.2.2 = q.2.2 ∧ p.1.val + p.2.1.val = n ∧ q.1.val + q.2.1.val = n
  · rcases hpq with ⟨h3, hp12, hq12⟩
    rw [if_pos h3, if_pos ⟨hp12, hq12⟩]
    let a0 : Fin (n + 1) := ⟨n - p.2.2.val, by omega⟩
    rw [Finset.sum_eq_single a0]
    · rw [Finset.sum_eq_single q.2.2]
      · rw [Finset.sum_eq_single p.2.2]
        · have hab : a0.val + q.2.2.val = n := by dsimp [a0]; rw [← h3]; omega
          have hac : a0.val + p.2.2.val = n := by dsimp [a0]; omega
          simp only [hp12, hab, hac, hq12, and_self, ↓reduceIte]
          have hsign : (-1 : ℂ) ^ (p.1.val + a0.val) * (-1 : ℂ) ^ (a0.val + q.1.val) =
              (-1 : ℂ) ^ (p.1.val + q.1.val) := by
            rw [← pow_add]
            have : p.1.val + a0.val + (a0.val + q.1.val) = p.1.val + q.1.val + 2 * a0.val := by omega
            rw [this, pow_add, pow_mul]; norm_num
          rw [div_mul_div_comm, hsign]; ring
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; apply Finset.sum_eq_zero; intro c _
        simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      by_cases h1 : p.2.2 = c
      · subst h1
        have hne : a.val + p.2.2.val ≠ n := by intro h; apply ha; ext; dsimp [a0]; omega
        simp [hne]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hrhs : (if p.2.2 = q.2.2 then
        if p.1.val + p.2.1.val = n ∧ q.1.val + q.2.1.val = n then
          (-1 : ℂ) ^ (p.1.val + q.1.val) / ↑(n + 1) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · exfalso; exact hpq ⟨h1, h2.1, h2.2⟩
      · rfl
      · rfl
    rw [hrhs, mul_zero]
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro c _
    by_cases h1 : p.2.2 = c
    · subst h1
      by_cases h2 : b = q.2.2
      · subst h2
        by_cases h3 : p.1.val + p.2.1.val = n
        · by_cases h4 : q.1.val + q.2.1.val = n
          · have hne : p.2.2 ≠ q.2.2 := fun h => hpq ⟨h, h3, h4⟩
            by_cases h5 : a.val + q.2.2.val = n
            · have h6 : a.val + p.2.2.val ≠ n := fun h => hne (by ext; omega)
              simp [h6]
            · simp [h5]
          · simp [h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]

lemma brauer_K2PK2 (n : ℕ) :
    embed23 n (singletProj n) * embed12 n (swapOp n) * embed23 n (singletProj n) =
      (1 / ((n + 1 : ℕ) : ℂ)) • embed23 n (singletProj n) := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  ext p q
  rw [Matrix.mul_assoc, mul_apply]
  simp only [embed12_swap_mul, embed23, singletProj, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  by_cases hpq : p.1 = q.1 ∧ p.2.1.val + p.2.2.val = n ∧ q.2.1.val + q.2.2.val = n
  · rcases hpq with ⟨h1, hp23, hq23⟩
    rw [if_pos h1, if_pos ⟨hp23, hq23⟩]
    let c0 : Fin (n + 1) := ⟨n - p.1.val, by omega⟩
    rw [Finset.sum_eq_single p.1]
    · rw [Finset.sum_eq_single q.1]
      · rw [Finset.sum_eq_single c0]
        · have hbc : q.1.val + c0.val = n := by dsimp [c0]; rw [← h1]; omega
          have hac : p.1.val + c0.val = n := by dsimp [c0]; omega
          simp only [hp23, hbc, hac, hq23, and_self, ↓reduceIte]
          have hsign : (-1 : ℂ) ^ (p.2.1.val + q.1.val) * (-1 : ℂ) ^ (p.1.val + q.2.1.val) =
              (-1 : ℂ) ^ (p.2.1.val + q.2.1.val) := by
            rw [← pow_add, h1]
            have : p.2.1.val + q.1.val + (q.1.val + q.2.1.val) = p.2.1.val + q.2.1.val + 2 * q.1.val := by omega
            rw [this, pow_add, pow_mul]; norm_num
          rw [div_mul_div_comm, hsign]; ring
        · intro c _ hc
          have hne : p.1.val + c.val ≠ n := by intro h; apply hc; ext; dsimp [c0]; omega
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; apply Finset.sum_eq_zero; intro c _
        simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hrhs : (if p.1 = q.1 then
        if p.2.1.val + p.2.2.val = n ∧ q.2.1.val + q.2.2.val = n then
          (-1 : ℂ) ^ (p.2.1.val + q.2.1.val) / ↑(n + 1) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · exfalso; exact hpq ⟨h1, h2.1, h2.2⟩
      · rfl
      · rfl
    rw [hrhs, mul_zero]
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro c _
    by_cases h1 : p.1 = a
    · subst h1
      by_cases h2 : b = q.1
      · subst h2
        by_cases h3 : p.2.1.val + p.2.2.val = n
        · by_cases h4 : q.2.1.val + q.2.2.val = n
          · have hne : p.1 ≠ q.1 := fun h => hpq ⟨h, h3, h4⟩
            by_cases h5 : q.1.val + c.val = n
            · have h6 : p.1.val + c.val ≠ n := fun h => hne (by ext; omega)
              simp [h6]
            · simp [h5]
          · simp [h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]

/-! ## 5. Unconditional Physical Sufficiency on Full `V_S^{\otimes 3}` for Families I, II, IV -/

/-- **Physical sufficiency of Family I (`h = ℙ`)** on `V_S^{\otimes 3}` for all `n`. -/
theorem physicalRC_familyI (n : ℕ) : PhysicalRC n (swapOp n) := by
  refine ⟨(-2 : ℂ) • swapOp n, ?_⟩
  have h := familyI_sufficiency (embed12 n (swapOp n)) (embed23 n (swapOp n))
    (by rw [← embed12_mul, swapOp_sq, embed12_one])
    (by rw [← embed23_mul, swapOp_sq, embed23_one])
    (swapOp_braid n)
  rw [real_smul_mat, real_smul_mat] at h
  rw [embed23_smul, embed12_smul]
  simpa using h

/-- **Physical sufficiency of Family IV (`h = P₀`)** on `V_S^{\otimes 3}` for all `n`. -/
theorem physicalRC_familyIV (n : ℕ) : PhysicalRC n (singletProj n) := by
  refine ⟨(-(2 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ 2) • singletProj n, ?_⟩
  have h := familyIV_sufficiency (embed12 n (singletProj n)) (embed23 n (singletProj n))
    (1 / ((n + 1 : ℕ) : ℝ) ^ 2)
    (by rw [← embed12_mul, singletProj_sq])
    (by rw [← embed23_mul, singletProj_sq])
    (by rw [real_smul_mat]; convert singletProj_TL12 n using 2; push_cast; ring)
    (by rw [real_smul_mat]; convert singletProj_TL23 n using 2; push_cast; ring)
  rw [real_smul_mat, real_smul_mat] at h
  rw [embed23_smul, embed12_smul]
  convert h using 2 <;> (congr 1; push_cast; ring)

/-- **Physical sufficiency of Family II** on `V_S^{\otimes 3}` for all `n ≥ 1`:
`h_II = ((n + 1)/2 - (-1)^n) ℙ - (-1)^n (n + 1) P₀` satisfies `PhysicalRC n h_II`. -/
theorem physicalRC_familyII (n : ℕ) (hn : 1 ≤ n) :
    PhysicalRC n ((((n + 1 : ℝ) / 2 - (-1 : ℝ) ^ n : ℝ) : ℂ) • swapOp n -
      (((-1 : ℝ) ^ n * (n + 1 : ℝ) : ℝ) : ℂ) • singletProj n) := by
  let d : ℝ := (n + 1 : ℕ)
  let σ : ℝ := (-1 : ℝ) ^ n
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hα_ne : d / 2 - σ ≠ 0 := by
    dsimp [d, σ]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h1 : (-1 : ℝ) ^ n = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
      rw [h1]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      push_cast; linarith
    · have h1 : (-1 : ℝ) ^ n = -1 := by rw [hm, pow_add, pow_mul]; norm_num
      rw [h1]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; linarith
  let x : ℝ := -(σ * d) / (d / 2 - σ)
  have hx : x * (d - 2 * σ) = -2 * σ * d := by
    have h2 : d - 2 * σ = 2 * (d / 2 - σ) := by ring
    rw [h2]
    dsimp only [x]
    rw [div_mul_eq_mul_div, show -(σ * d) * (2 * (d / 2 - σ)) = (-2 * σ * d) * (d / 2 - σ) by ring,
      mul_div_cancel_right₀ _ hα_ne]
  have hbase : PhysicalRC n (swapOp n + (x : ℂ) • singletProj n) := by
    let η : ℝ := -2 * x * (x ^ 2 / d ^ 2 + x / d + 1)
    refine ⟨(-2 : ℂ) • swapOp n + (η : ℂ) • singletProj n, ?_⟩
    have h := familyII_sufficiency
      (embed12 n (swapOp n)) (embed23 n (swapOp n))
      (embed12 n (singletProj n)) (embed23 n (singletProj n))
      d σ x hd hx
      (by rw [← embed12_mul, swapOp_sq, embed12_one])
      (by rw [← embed23_mul, swapOp_sq, embed23_one])
      (swapOp_braid n)
      (by rw [← embed12_mul, singletProj_sq])
      (by rw [← embed23_mul, singletProj_sq])
      (by rw [real_smul_mat]; convert singletProj_TL12 n using 2; dsimp [d]; push_cast; ring)
      (by rw [real_smul_mat]; convert singletProj_TL23 n using 2; dsimp [d]; push_cast; ring)
      (by rw [← embed12_mul, swapOp_mul_singletProj, embed12_smul, real_smul_mat]; congr 1; dsimp [σ]; push_cast; rfl)
      (by rw [← embed12_mul, singletProj_mul_swapOp, embed12_smul, real_smul_mat]; congr 1; dsimp [σ]; push_cast; rfl)
      (by rw [← embed23_mul, swapOp_mul_singletProj, embed23_smul, real_smul_mat]; congr 1; dsimp [σ]; push_cast; rfl)
      (by rw [← embed23_mul, singletProj_mul_swapOp, embed23_smul, real_smul_mat]; congr 1; dsimp [σ]; push_cast; rfl)
      (brauer_PK2P n) (brauer_PQK1 n) (brauer_K1QP n)
      (by rw [real_smul_mat]; convert brauer_PK2K1 n using 2; dsimp [d, σ]; push_cast; ring)
      (by rw [real_smul_mat]; convert brauer_K1K2P n using 2; dsimp [d, σ]; push_cast; ring)
      (by rw [real_smul_mat]; convert brauer_QK1K2 n using 2; dsimp [d, σ]; push_cast; ring)
      (by rw [real_smul_mat]; convert brauer_K2K1Q n using 2; dsimp [d, σ]; push_cast; ring)
      (by rw [real_smul_mat]; convert brauer_K1QK1 n using 2; dsimp [d]; push_cast; ring)
      (by rw [real_smul_mat]; convert brauer_K2PK2 n using 2; dsimp [d]; push_cast; ring)
    simp only [real_smul_mat] at h
    rw [embed12_add, embed23_add, embed12_smul, embed23_smul, embed23_add, embed12_add,
      embed23_smul, embed23_smul, embed12_smul, embed12_smul]
    have h2c : ((-2 : ℝ) : ℂ) = (-2 : ℂ) := by norm_num
    rw [← h2c]
    exact h
  have hscaled := hbase.affine (((d / 2 - σ : ℝ) : ℂ)) 0
  have heq : (((d / 2 - σ : ℝ) : ℂ) • (swapOp n + (x : ℂ) • singletProj n) + (0 : ℂ) • 1) =
      ((((n + 1 : ℝ) / 2 - (-1 : ℝ) ^ n : ℝ) : ℂ) • swapOp n -
        (((-1 : ℝ) ^ n * (n + 1 : ℝ) : ℝ) : ℂ) • singletProj n) := by
    have hmul : (d / 2 - σ) * x = -(σ * d) := by
      dsimp only [x]; rw [mul_div_cancel₀ _ hα_ne]
    have hmulC : ((d / 2 - σ : ℝ) : ℂ) * (x : ℂ) = -((σ * d : ℝ) : ℂ) := by
      exact_mod_cast hmul
    rw [zero_smul, add_zero, smul_add, smul_smul, hmulC, neg_smul, ← sub_eq_add_neg]
    congr 1 <;> (congr 1; dsimp [d, σ]; push_cast; ring)
  rw [← heq]
  exact hscaled

end AllSpin
