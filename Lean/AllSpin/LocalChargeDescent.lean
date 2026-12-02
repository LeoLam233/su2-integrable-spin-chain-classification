import AllSpin.InfiniteChainBoost

/-!
# Unconditional Physical Hokkyo Descent (`arXiv:2501.18400v3`) & Corollary 2

This module closes `E02-Htest` unconditionally for all isotropic spin-`S` (`n = 2S ≥ 1`) chains
on both periodic rings (`3 ≤ k ≤ N/2 - 1`, arbitrary site-dependent coefficients) and the
infinite chain `ℤ` (arbitrary finite-range local charges `k ≥ 3`), and combines the result with
`AllSpin.InfiniteChainBoost` (`E02-Hboost`) and `AllSpin.PhysicalTheorem1` (`Theorem 1`) to
deliver the complete unconditional physical Corollary 2:

* `corollary2_physical_ring`
* `corollary2_physical_infinite`
-/

open scoped Matrix ComplexOrder
open Matrix BigOperators

namespace AllSpin

/-! ### Section 1: Spatial Reversal `revBlock`, Endpoint Maps `opL`/`opR`, and Left-Inverse Step-Down -/

/-- Spatial reversal of a `k`-site block state `σ ↦ σ ∘ Fin.rev`. -/
def revState {n k : ℕ} (σ : BlockState n k) : BlockState n k := fun j => σ j.rev

lemma revState_invol {n k : ℕ} (σ : BlockState n k) : revState (revState σ) = σ := by
  funext j; simp [revState]

def revStateEquiv (n k : ℕ) : BlockState n k ≃ BlockState n k where
  toFun := revState
  invFun := revState
  left_inv := revState_invol
  right_inv := revState_invol

/-- Spatial reversal of a `k`-site block operator: `(revBlock A) σ τ = A (revState σ) (revState τ)`. -/
def revBlock {n k : ℕ} (A : BlockOp n k) : BlockOp n k :=
  Matrix.of fun σ τ => A (revState σ) (revState τ)

lemma revBlock_invol {n k : ℕ} (A : BlockOp n k) : revBlock (revBlock A) = A := by
  ext σ τ; simp [revBlock, revState_invol]

lemma revBlock_zero {n k : ℕ} : revBlock (0 : BlockOp n k) = 0 := by
  ext σ τ; rfl

lemma revBlock_add {n k : ℕ} (A B : BlockOp n k) : revBlock (A + B) = revBlock A + revBlock B := by
  ext σ τ; rfl

lemma revBlock_sub {n k : ℕ} (A B : BlockOp n k) : revBlock (A - B) = revBlock A - revBlock B := by
  ext σ τ; rfl

lemma revBlock_neg {n k : ℕ} (A : BlockOp n k) : revBlock (-A) = -revBlock A := by
  ext σ τ; rfl

lemma revBlock_smul {n k : ℕ} (c : ℂ) (A : BlockOp n k) : revBlock (c • A) = c • revBlock A := by
  ext σ τ; rfl

lemma revBlock_mul {n k : ℕ} (A B : BlockOp n k) : revBlock (A * B) = revBlock A * revBlock B := by
  ext σ τ
  simp only [revBlock, Matrix.of_apply, Matrix.mul_apply]
  rw [← (revStateEquiv n k).sum_comp]
  rfl

lemma revBlock_comm {n k : ℕ} (A B : BlockOp n k) :
    revBlock (comm A B) = comm (revBlock A) (revBlock B) := by
  simp only [comm, revBlock_sub, revBlock_mul]

lemma revBlock_liftBlock {n k m : ℕ} (r : ℕ) (hr : r + k ≤ m) (A : BlockOp n k) :
    revBlock (liftBlock (m := m) r hr A) =
    liftBlock (m := m) (m - (r + k)) (by omega) (revBlock A) := by
  ext σ τ
  simp only [revBlock, liftBlock, Matrix.of_apply]
  have hiff : (∀ j : Fin m, ¬(r ≤ j.val ∧ j.val < r + k) → revState σ j = revState τ j) ↔
      (∀ j : Fin m, ¬(m - (r + k) ≤ j.val ∧ j.val < m - (r + k) + k) → σ j = τ j) := by
    constructor
    · intro h j hj
      have h1 := h j.rev (by simp only [Fin.val_rev]; omega)
      simpa [revState] using h1
    · intro h j hj
      exact h j.rev (by simp only [Fin.val_rev]; omega)
  by_cases hc : ∀ j : Fin m, ¬(m - (r + k) ≤ j.val ∧ j.val < m - (r + k) + k) → σ j = τ j
  · rw [if_pos (hiff.mpr hc), if_pos hc]
    congr 1 <;> (funext t; simp only [revState]; congr 1; ext; simp only [Fin.val_rev]; omega)
  · rw [if_neg (mt hiff.mp hc), if_neg hc]

lemma trLeft_revBlock {n k : ℕ} (A : BlockOp n (k + 1)) :
    trLeft (revBlock A) = revBlock (trRight A) := by
  ext σ τ
  simp only [trLeft, trRight, revBlock, Matrix.of_apply]
  have hst : ∀ (u : BlockState n k) (x : Fin (n + 1)),
      revState (Fin.cons x u : BlockState n (k + 1)) = Fin.snoc (revState u) x := by
    intro u x; funext j; simp only [revState]
    cases j using Fin.lastCases with
    | last => simp [Fin.rev_last]
    | cast j' =>
      have hrev : j'.castSucc.rev = j'.rev.succ := by ext; simp [Fin.val_rev]; omega
      rw [hrev, Fin.cons_succ, Fin.snoc_castSucc]; rfl
  apply Finset.sum_congr rfl; intro x _
  rw [hst σ x, hst τ x]

lemma trRight_revBlock {n k : ℕ} (A : BlockOp n (k + 1)) :
    trRight (revBlock A) = revBlock (trLeft A) := by
  have h := congrArg revBlock (trLeft_revBlock (revBlock A))
  simpa [revBlock_invol] using h.symm

lemma isTracelessBlock_revBlock {n k : ℕ} (A : BlockOp n k) (hA : IsTracelessBlock k A) :
    IsTracelessBlock k (revBlock A) := by
  cases k with
  | zero => simp only [IsTracelessBlock] at hA ⊢; rw [hA, revBlock_zero]
  | succ k' =>
    cases k' with
    | zero =>
      simp only [IsTracelessBlock, Matrix.trace, Matrix.diag, revBlock, Matrix.of_apply] at hA ⊢
      rw [← (revStateEquiv n 1).sum_comp]
      simpa [revStateEquiv, revState_invol] using hA
    | succ k'' =>
      exact ⟨by rw [trLeft_revBlock, hA.2, revBlock_zero],
             by rw [trRight_revBlock, hA.1, revBlock_zero]⟩

lemma revBlock_hTraceless (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    revBlock (mat2ToBlock2 (hTraceless n lam)) = mat2ToBlock2 (hTraceless n lam) := by
  ext σ τ
  simp only [revBlock, mat2ToBlock2, Matrix.of_apply, revState]
  exact hTraceless_apply_swap n lam (σ 0) (σ 1) (τ 0) (τ 1)

/-- Left endpoint commutator `opL n lam X = [h₀^{(0,1)}, X^{(1..k+1)}]`. -/
noncomputable def opL (n : ℕ) (lam : Fin (n + 1) → ℝ) {k : ℕ}
    (X : BlockOp n (k + 1)) : BlockOp n (k + 2) :=
  comm (liftBlock 0 (by omega : 0 + 2 ≤ k + 2) (mat2ToBlock2 (hTraceless n lam)))
       (liftBlock 1 (by omega : 1 + (k + 1) ≤ k + 2) X)

/-- Right endpoint commutator `opR n lam X = [X^{(0..k)}, h₀^{(k,k+1)}]`. -/
noncomputable def opR (n : ℕ) (lam : Fin (n + 1) → ℝ) {k : ℕ}
    (X : BlockOp n (k + 1)) : BlockOp n (k + 2) :=
  comm (liftBlock 0 (by omega : 0 + (k + 1) ≤ k + 2) X)
       (liftBlock k (by omega : k + 2 ≤ k + 2) (mat2ToBlock2 (hTraceless n lam)))

lemma revBlock_opL (n : ℕ) (lam : Fin (n + 1) → ℝ) {k : ℕ} (X : BlockOp n (k + 1)) :
    revBlock (opL n lam X) = -opR n lam (revBlock X) := by
  simp only [opL, opR, revBlock_comm, revBlock_liftBlock, revBlock_hTraceless]
  rw [comm_flip]
  congr 1
  have hL : liftBlock (m := k + 2) (k + 2 - (1 + (k + 1))) (by omega) (revBlock X) =
      liftBlock (m := k + 2) 0 (by omega) (revBlock X) := by
    ext σ τ; simp [liftBlock, show k + 2 - (1 + (k + 1)) = 0 by omega]
  have hR : liftBlock (m := k + 2) (k + 2 - (0 + 2)) (by omega) (mat2ToBlock2 (hTraceless n lam)) =
      liftBlock (m := k + 2) k (by omega) (mat2ToBlock2 (hTraceless n lam)) := by
    ext σ τ; simp [liftBlock, show k + 2 - (0 + 2) = k by omega]
  rw [hL, hR]

lemma revBlock_opR (n : ℕ) (lam : Fin (n + 1) → ℝ) {k : ℕ} (X : BlockOp n (k + 1)) :
    revBlock (opR n lam X) = -opL n lam (revBlock X) := by
  have h := congrArg revBlock (revBlock_opL n lam (revBlock X))
  simpa [revBlock_invol, revBlock_neg, neg_eq_iff_eq_neg] using h.symm

lemma opL_zero (n : ℕ) (lam : Fin (n + 1) → ℝ) {k : ℕ} :
    opL n lam (0 : BlockOp n (k + 1)) = 0 := by
  simp [opL, liftBlock_zero, comm]

lemma opR_zero (n : ℕ) (lam : Fin (n + 1) → ℝ) {k : ℕ} :
    opR n lam (0 : BlockOp n (k + 1)) = 0 := by
  simp [opR, liftBlock_zero, comm]

lemma opL_add (n : ℕ) (lam : Fin (n + 1) → ℝ) {k : ℕ} (A B : BlockOp n (k + 1)) :
    opL n lam (A + B) = opL n lam A + opL n lam B := by
  simp only [opL, liftBlock_add, comm, mul_add, add_mul]; abel

lemma opR_add (n : ℕ) (lam : Fin (n + 1) → ℝ) {k : ℕ} (A B : BlockOp n (k + 1)) :
    opR n lam (A + B) = opR n lam A + opR n lam B := by
  simp only [opR, liftBlock_add, comm, mul_add, add_mul]; abel

lemma opL_sub (n : ℕ) (lam : Fin (n + 1) → ℝ) {k : ℕ} (A B : BlockOp n (k + 1)) :
    opL n lam (A - B) = opL n lam A - opL n lam B := by
  simp only [opL, liftBlock_sub, comm, mul_sub, sub_mul]; abel

lemma opR_sub (n : ℕ) (lam : Fin (n + 1) → ℝ) {k : ℕ} (A B : BlockOp n (k + 1)) :
    opR n lam (A - B) = opR n lam A - opR n lam B := by
  simp only [opR, liftBlock_sub, comm, mul_sub, sub_mul]; abel

lemma opL_neg (n : ℕ) (lam : Fin (n + 1) → ℝ) {k : ℕ} (A : BlockOp n (k + 1)) :
    opL n lam (-A) = -opL n lam A := by
  simp only [opL, liftBlock_neg, comm, mul_neg, neg_mul]; abel

lemma opR_neg (n : ℕ) (lam : Fin (n + 1) → ℝ) {k : ℕ} (A : BlockOp n (k + 1)) :
    opR n lam (-A) = -opR n lam A := by
  simp only [opR, liftBlock_neg, comm, mul_neg, neg_mul]; abel

lemma opL_smul (n : ℕ) (lam : Fin (n + 1) → ℝ) {k : ℕ} (c : ℂ) (A : BlockOp n (k + 1)) :
    opL n lam (c • A) = c • opL n lam A := by
  simp only [opL, liftBlock_smul, comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma opR_smul (n : ℕ) (lam : Fin (n + 1) → ℝ) {k : ℕ} (c : ℂ) (A : BlockOp n (k + 1)) :
    opR n lam (c • A) = c • opR n lam A := by
  simp only [opR, liftBlock_smul, comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma opL_sum (n : ℕ) (lam : Fin (n + 1) → ℝ) {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → BlockOp n (k + 1)) :
    opL n lam (∑ i ∈ s, f i) = ∑ i ∈ s, opL n lam (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [opL_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, opL_add, ih, Finset.sum_insert ha]

lemma opR_sum (n : ℕ) (lam : Fin (n + 1) → ℝ) {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → BlockOp n (k + 1)) :
    opR n lam (∑ i ∈ s, f i) = ∑ i ∈ s, opR n lam (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [opR_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, opR_add, ih, Finset.sum_insert ha]

lemma isTracelessBlock_opR {n k : ℕ} (hk : 1 ≤ k) (lam : Fin (n + 1) → ℝ)
    (A : BlockOp n (k + 1)) (hA : IsTracelessBlock (k + 1) A) :
    IsTracelessBlock (k + 2) (opR n lam A) :=
  isTracelessBlock_comm_overlap_right hk A (mat2ToBlock2 (hTraceless n lam)) hA
    (hTraceless_block2_traceless n lam)

lemma isTracelessBlock_opL {n k : ℕ} (hk : 1 ≤ k) (lam : Fin (n + 1) → ℝ)
    (A : BlockOp n (k + 1)) (hA : IsTracelessBlock (k + 1) A) :
    IsTracelessBlock (k + 2) (opL n lam A) := by
  have h1 : IsTracelessBlock (k + 2) (opR n lam (revBlock A)) :=
    isTracelessBlock_opR hk lam (revBlock A) (isTracelessBlock_revBlock A hA)
  have h2 : IsTracelessBlock (k + 2) (revBlock (-opR n lam (revBlock A))) := by
    rw [revBlock_neg]
    have hneg : IsTracelessBlock (k + 2) (-revBlock (opR n lam (revBlock A))) := by
      have h3 := isTracelessBlock_revBlock _ h1
      have hsub : -revBlock (opR n lam (revBlock A)) = 0 - revBlock (opR n lam (revBlock A)) := by abel
      exact ⟨by rw [hsub, trLeft_sub, trLeft_zero, h3.1, sub_self],
             by rw [hsub, trRight_sub, trRight_zero, h3.2, sub_self]⟩
    exact hneg
  rwa [← revBlock_opL, revBlock_invol] at h2

/-- Left endpoint injectivity lifted to `BlockOp n (k + 1)` via `revBlock` +
`block_endpoint_comm_injective_right`. -/
theorem block_endpoint_comm_injective_left {n k : ℕ} (hn : 1 ≤ n) (lam : Fin (n + 1) → ℝ)
    (hnc : NonconstantSpec lam) (A : BlockOp n (k + 1)) (hA_tr : trLeft A = 0)
    (hcomm : opL n lam A = 0) :
    A = 0 := by
  have htrR : trRight (revBlock A) = 0 := by rw [trRight_revBlock, hA_tr, revBlock_zero]
  have hcommR : opR n lam (revBlock A) = 0 := by
    have h := congrArg revBlock hcomm
    rw [revBlock_opL, revBlock_zero, neg_eq_zero] at h
    exact h
  have hrev0 : revBlock A = 0 := block_endpoint_comm_injective_right hn lam hnc (revBlock A) htrR hcommR
  have := congrArg revBlock hrev0
  rwa [revBlock_invol, revBlock_zero] at this

/-- `opR` and `opL` commute on `BlockOp n (k + 1)` whenever `1 ≤ k` (range `≥ 2`). -/
lemma opR_opL_comm {n k : ℕ} (hk : 1 ≤ k) (lam : Fin (n + 1) → ℝ)
    (X : BlockOp n (k + 1)) :
    opR n lam (opL n lam X) = opL n lam (opR n lam X) := by
  set h0 := mat2ToBlock2 (hTraceless n lam)
  simp only [opR, opL, liftBlock_comm, liftBlock_comp]
  have hdisj : comm (liftBlock (0 + 0) (by omega : 0 + 0 + 2 ≤ k + 3) h0)
      (liftBlock (k + 1) (by omega : k + 1 + 2 ≤ k + 3) h0) = 0 :=
    liftBlock_comm_disjoint (0 + 0) (k + 1) (by omega) (by omega) (Or.inl (by omega)) h0 h0
  have hJ : ∀ (A B C : BlockOp n (k + 3)), comm A C = 0 →
      comm (comm A B) C = comm A (comm B C) := by
    intro A B C hAC
    have h1 : A * C = C * A := sub_eq_zero.mp hAC
    simp only [comm]
    calc (A * B - B * A) * C - C * (A * B - B * A)
        = A * B * C - B * (A * C) - (C * A) * B + C * B * A := by noncomm_ring
      _ = A * B * C - B * (C * A) - (A * C) * B + C * B * A := by rw [h1]
      _ = A * (B * C - C * B) - (B * C - C * B) * A := by noncomm_ring
  have h1 := hJ (liftBlock 0 (by omega : 0 + 2 ≤ k + 3) h0)
    (liftBlock 1 (by omega : 1 + (k + 1) ≤ k + 3) X)
    (liftBlock (k + 1) (by omega : (k + 1) + 2 ≤ k + 3) h0) hdisj
  have harg4 : liftBlock (1 + k) (by omega : 1 + k + 2 ≤ k + 3) h0 =
      liftBlock (k + 1) (by omega : (k + 1) + 2 ≤ k + 3) h0 := by
    ext σ τ; simp [liftBlock, Nat.add_comm]
  rw [harg4]
  exact h1

/-- Existence of a linear left inverse `rInv : Mat2 n →ₗ[ℂ] Mat1 n` for `b ↦ [b ⊗ I, h₀]`
on traceless single-site matrices. -/
lemma exists_rInv (n : ℕ) (hn : 1 ≤ n) (lam : Fin (n + 1) → ℝ) (hnc : NonconstantSpec lam) :
    ∃ rInv : Mat2 n →ₗ[ℂ] Mat1 n,
      (∀ M : Mat2 n, (rInv M).trace = 0) ∧
      (∀ b : Mat1 n, b.trace = 0 → rInv (comm (kron b (1 : Mat1 n)) (hTraceless n lam)) = b) := by
  let V0 : Submodule ℂ (Mat1 n) := LinearMap.ker (Matrix.traceLinearMap (Fin (n + 1)) ℂ ℂ)
  let rMap : V0 →ₗ[ℂ] Mat2 n :=
    { toFun := fun b => comm (kron b.1 (1 : Mat1 n)) (hTraceless n lam)
      map_add' := fun b₁ b₂ => by
        have h : kron (b₁.1 + b₂.1) (1 : Mat1 n) = kron b₁.1 1 + kron b₂.1 1 := by
          ext ⟨a, c⟩ ⟨d, e⟩; simp [kron, add_mul]
        change comm (kron (b₁.1 + b₂.1) 1) _ = _
        rw [h]; simp only [comm, add_mul, mul_add]; abel
      map_smul' := fun c b => by
        have h : kron (c • b.1) (1 : Mat1 n) = c • kron b.1 1 := by
          ext ⟨a, d⟩ ⟨e, f⟩; simp [kron, mul_assoc]
        change comm (kron (c • b.1) 1) _ = _
        rw [h]; simp only [comm, Matrix.smul_mul, Matrix.mul_smul, smul_sub, RingHom.id_apply] }
  have hinj : Function.Injective rMap := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    exact Subtype.ext (endpoint_comm_injective_left n hn lam hnc b.1 b.2 hb)
  rcases rMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj) with ⟨g, hg⟩
  refine ⟨V0.subtype.comp g, fun M => (g M).2, fun b hb => ?_⟩
  have h := LinearMap.congr_fun hg ⟨b, hb⟩
  exact congrArg Subtype.val h

/-- Splice a `k`-site prefix `σ'` with a 2-site suffix `(p1, p2)` into a `(k + 2)`-site state. -/
def spliceR2 {n k : ℕ} (σ' : BlockState n k) (p : Site2 n) : BlockState n (k + 2) :=
  fun j => if h : j.val < k then σ' ⟨j.val, h⟩ else if j.val = k then p.1 else p.2

/-- Splice a `k`-site prefix `σ'` with a 1-site suffix `x` into a `(k + 1)`-site state. -/
def spliceR1 {n k : ℕ} (σ' : BlockState n k) (x : Fin (n + 1)) : BlockState n (k + 1) :=
  fun j => if h : j.val < k then σ' ⟨j.val, h⟩ else x

/-- Apply a linear map `rInv : Mat2 n →ₗ[ℂ] Mat1 n` to the last two sites `(k, k+1)` of
`A : BlockOp n (k + 2)`, producing a `BlockOp n (k + 1)`. -/
def applyRInv {n k : ℕ} (rInv : Mat2 n →ₗ[ℂ] Mat1 n) (A : BlockOp n (k + 2)) :
    BlockOp n (k + 1) :=
  Matrix.of fun σ τ =>
    let σ' : BlockState n k := fun t => σ ⟨t.val, by omega⟩
    let τ' : BlockState n k := fun t => τ ⟨t.val, by omega⟩
    let slice : Mat2 n := Matrix.of fun p q => A (spliceR2 σ' p) (spliceR2 τ' q)
    rInv slice (σ ⟨k, by omega⟩) (τ ⟨k, by omega⟩)

lemma trRight_applyRInv {n k : ℕ} (rInv : Mat2 n →ₗ[ℂ] Mat1 n)
    (htr : ∀ M : Mat2 n, (rInv M).trace = 0) (A : BlockOp n (k + 2)) :
    trRight (applyRInv rInv A) = 0 := by
  ext σ τ
  simp only [trRight, applyRInv, Matrix.of_apply, Matrix.zero_apply]
  have h1 : ∀ x : Fin (n + 1), (fun t : Fin k => (Fin.snoc σ x : BlockState n (k + 1)) ⟨t.val, by omega⟩) = σ := by
    intro x; funext t; simp [Fin.snoc]
  have h2 : ∀ x : Fin (n + 1), (fun t : Fin k => (Fin.snoc τ x : BlockState n (k + 1)) ⟨t.val, by omega⟩) = τ := by
    intro x; funext t; simp [Fin.snoc]
  have h3 : ∀ x : Fin (n + 1), (Fin.snoc σ x : BlockState n (k + 1)) ⟨k, by omega⟩ = x := by
    intro x; simp [Fin.snoc]
  have h4 : ∀ x : Fin (n + 1), (Fin.snoc τ x : BlockState n (k + 1)) ⟨k, by omega⟩ = x := by
    intro x; simp [Fin.snoc]
  simp_rw [h1, h2, h3, h4]
  exact htr _

lemma trLeft_applyRInv {n k : ℕ} (hk : 1 ≤ k) (rInv : Mat2 n →ₗ[ℂ] Mat1 n)
    (A : BlockOp n (k + 2)) (hA : trLeft A = 0) :
    trLeft (applyRInv rInv A) = 0 := by
  cases k with
  | zero => omega
  | succ k' =>
  ext σ τ
  simp only [trLeft, applyRInv, Matrix.of_apply, Matrix.zero_apply]
  let slice : Fin (n + 1) → Mat2 n := fun x => Matrix.of fun p q =>
    A (spliceR2 (fun t : Fin (k' + 1) => (Fin.cons x σ : BlockState n (k' + 2)) ⟨t.val, by omega⟩) p)
      (spliceR2 (fun t : Fin (k' + 1) => (Fin.cons x τ : BlockState n (k' + 2)) ⟨t.val, by omega⟩) q)
  have hlast : ∀ (u : BlockState n (k' + 1)) (x : Fin (n + 1)),
      (Fin.cons x u : BlockState n (k' + 2)) ⟨k' + 1, by omega⟩ = u ⟨k', by omega⟩ := by
    intro u x; rfl
  change (∑ x : Fin (n + 1), rInv (slice x)
    ((Fin.cons x σ : BlockState n (k' + 2)) ⟨k' + 1, by omega⟩)
    ((Fin.cons x τ : BlockState n (k' + 2)) ⟨k' + 1, by omega⟩)) = 0
  simp_rw [hlast]
  rw [← Matrix.sum_apply, ← map_sum]
  have hsum0 : (∑ x : Fin (n + 1), slice x) = 0 := by
    ext p q
    simp only [slice, Matrix.sum_apply, Matrix.of_apply, Matrix.zero_apply]
    have hsp : ∀ (u : BlockState n (k' + 1)) (r : Site2 n) (x : Fin (n + 1)),
        spliceR2 (fun t : Fin (k' + 1) => (Fin.cons x u : BlockState n (k' + 2)) ⟨t.val, by omega⟩) r =
        Fin.cons x (spliceR2 (fun t : Fin k' => u ⟨t.val, by omega⟩) r) := by
      intro u r x; funext j; cases j using Fin.cases with
      | zero => simp [spliceR2]
      | succ j' =>
        simp only [Fin.cons_succ, spliceR2]
        by_cases h1 : j'.val < k'
        · simp [show j'.val + 1 < k' + 1 by omega, h1]; rfl
        · by_cases h2 : j'.val = k'
          · simp [show ¬(j'.val + 1 < k' + 1) by omega, show j'.val + 1 = k' + 1 by omega, h1, h2]
          · simp [show ¬(j'.val + 1 < k' + 1) by omega, show ¬(j'.val + 1 = k' + 1) by omega, h1, h2]
    simp_rw [hsp]
    have h := congrFun (congrFun hA (spliceR2 (fun t : Fin k' => σ ⟨t.val, by omega⟩) p))
      (spliceR2 (fun t : Fin k' => τ ⟨t.val, by omega⟩) q)
    simpa [trLeft] using h
  rw [hsum0, map_zero]; rfl

lemma applyRInv_opR {n k : ℕ} (lam : Fin (n + 1) → ℝ) (rInv : Mat2 n →ₗ[ℂ] Mat1 n)
    (hinv : ∀ b : Mat1 n, b.trace = 0 → rInv (comm (kron b (1 : Mat1 n)) (hTraceless n lam)) = b)
    (X : BlockOp n (k + 1)) (hX : trRight X = 0) :
    applyRInv rInv (opR n lam X) = X := by
  ext σ τ
  simp only [applyRInv, Matrix.of_apply]
  let σ' : BlockState n k := fun t => σ ⟨t.val, by omega⟩
  let τ' : BlockState n k := fun t => τ ⟨t.val, by omega⟩
  let b : Mat1 n := Matrix.of fun x y => X (spliceR1 σ' x) (spliceR1 τ' y)
  have hb_tr : b.trace = 0 := by
    have h := congrFun (congrFun hX σ') τ'
    simp only [trRight, Matrix.trace, Matrix.diag, Matrix.of_apply, Matrix.zero_apply, b] at h ⊢
    convert h using 2 with x
    congr 1 <;> (funext j; by_cases hj : j.val < k <;> simp [spliceR1, Fin.snoc, hj])
  have hslice : (Matrix.of fun p q : Site2 n =>
      opR n lam X (spliceR2 σ' p) (spliceR2 τ' q)) =
      comm (kron b (1 : Mat1 n)) (hTraceless n lam) := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [opR, comm, Matrix.sub_apply, Matrix.mul_apply, liftBlock, Matrix.of_apply]
    let f1 : Fin (n + 1) → BlockState n (k + 2) := fun x => spliceR2 τ' (x, a2)
    have hS1 : (∑ μ : BlockState n (k + 2),
        (if ∀ j : Fin (k + 2), ¬(0 ≤ j.val ∧ j.val < 0 + (k + 1)) → spliceR2 σ' (a1, a2) j = μ j then
          X (fun t : Fin (k + 1) => spliceR2 σ' (a1, a2) ⟨0 + t.val, by omega⟩)
            (fun t : Fin (k + 1) => μ ⟨0 + t.val, by omega⟩) else 0) *
        (if ∀ j : Fin (k + 2), ¬(k ≤ j.val ∧ j.val < k + 2) → μ j = spliceR2 τ' (b1, b2) j then
          mat2ToBlock2 (hTraceless n lam) (fun t : Fin 2 => μ ⟨k + t.val, by omega⟩)
            (fun t : Fin 2 => spliceR2 τ' (b1, b2) ⟨k + t.val, by omega⟩) else 0)) =
      ∑ x : Fin (n + 1), b a1 x * hTraceless n lam (x, a2) (b1, b2) := by
      have hterm : ∀ μ : BlockState n (k + 2),
          (if ∀ j : Fin (k + 2), ¬(0 ≤ j.val ∧ j.val < 0 + (k + 1)) → spliceR2 σ' (a1, a2) j = μ j then
            X (fun t : Fin (k + 1) => spliceR2 σ' (a1, a2) ⟨0 + t.val, by omega⟩)
              (fun t : Fin (k + 1) => μ ⟨0 + t.val, by omega⟩) else 0) *
          (if ∀ j : Fin (k + 2), ¬(k ≤ j.val ∧ j.val < k + 2) → μ j = spliceR2 τ' (b1, b2) j then
            mat2ToBlock2 (hTraceless n lam) (fun t : Fin 2 => μ ⟨k + t.val, by omega⟩)
              (fun t : Fin 2 => spliceR2 τ' (b1, b2) ⟨k + t.val, by omega⟩) else 0) =
          if μ = f1 (μ ⟨k, by omega⟩) then
            b a1 (μ ⟨k, by omega⟩) * hTraceless n lam (μ ⟨k, by omega⟩, a2) (b1, b2)
          else 0 := by
        intro μ
        by_cases hc : (∀ j : Fin (k + 2), ¬(0 ≤ j.val ∧ j.val < 0 + (k + 1)) → spliceR2 σ' (a1, a2) j = μ j) ∧
            (∀ j : Fin (k + 2), ¬(k ≤ j.val ∧ j.val < k + 2) → μ j = spliceR2 τ' (b1, b2) j)
        · have hμ : μ = f1 (μ ⟨k, by omega⟩) := by
            funext j; by_cases h1 : j.val < k
            · rw [hc.2 j (by omega)]; simp [f1, spliceR2, h1]
            · by_cases h2 : j.val = k
              · simp [f1, spliceR2, h1, h2]; congr 1; exact Fin.ext h2
              · have h := (hc.1 j (by omega)).symm; rw [h]; simp [f1, spliceR2, h1, h2]
          rw [if_pos hc.1, if_pos hc.2, if_pos hμ]
          simp only [mat2ToBlock2, Matrix.of_apply, b]
          congr 1
          · congr 1
            · funext t; by_cases ht : t.val < k
              · simp [spliceR2, spliceR1, ht]
              · simp [spliceR2, spliceR1, ht, show t.val = k by omega]
            · funext t; rw [hμ]; by_cases ht : t.val < k
              · simp [f1, spliceR2, spliceR1, ht]
              · simp [f1, spliceR2, spliceR1, ht, show t.val = k by omega]
          · congr 1
            · rw [hμ]; ext <;> simp [f1, spliceR2]
            · ext <;> simp [spliceR2]
        · have hne : μ ≠ f1 (μ ⟨k, by omega⟩) := by
            intro hμ; apply hc; constructor
            · intro j hj; rw [hμ]; simp [f1, spliceR2, show ¬(j.val < k) by omega, show ¬(j.val = k) by omega]
            · intro j hj; rw [hμ]; simp [f1, spliceR2, show j.val < k by omega]
          rw [if_neg hne]
          by_cases h1 : ∀ j : Fin (k + 2), ¬(0 ≤ j.val ∧ j.val < 0 + (k + 1)) → spliceR2 σ' (a1, a2) j = μ j
          · rw [if_neg (fun h2 => hc ⟨h1, h2⟩), mul_zero]
          · rw [if_neg h1, zero_mul]
      simp_rw [hterm]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f1))]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro x _
          have hf : f1 x ⟨k, by omega⟩ = x := by simp [f1, spliceR2]
          rw [hf, if_pos rfl]
        · intro x₁ _ x₂ _ h; have := congrFun h ⟨k, by omega⟩; simpa [f1, spliceR2] using this
      · intro μ _ hnot; rw [if_neg]; intro hμ; apply hnot
        exact Finset.mem_image.mpr ⟨μ ⟨k, by omega⟩, Finset.mem_univ _, hμ.symm⟩
    let f2 : Fin (n + 1) → BlockState n (k + 2) := fun x => spliceR2 σ' (x, b2)
    have hS2 : (∑ μ : BlockState n (k + 2),
        (if ∀ j : Fin (k + 2), ¬(k ≤ j.val ∧ j.val < k + 2) → spliceR2 σ' (a1, a2) j = μ j then
          mat2ToBlock2 (hTraceless n lam) (fun t : Fin 2 => spliceR2 σ' (a1, a2) ⟨k + t.val, by omega⟩)
            (fun t : Fin 2 => μ ⟨k + t.val, by omega⟩) else 0) *
        (if ∀ j : Fin (k + 2), ¬(0 ≤ j.val ∧ j.val < 0 + (k + 1)) → μ j = spliceR2 τ' (b1, b2) j then
          X (fun t : Fin (k + 1) => μ ⟨0 + t.val, by omega⟩)
            (fun t : Fin (k + 1) => spliceR2 τ' (b1, b2) ⟨0 + t.val, by omega⟩) else 0)) =
      ∑ x : Fin (n + 1), hTraceless n lam (a1, a2) (x, b2) * b x b1 := by
      have hterm : ∀ μ : BlockState n (k + 2),
          (if ∀ j : Fin (k + 2), ¬(k ≤ j.val ∧ j.val < k + 2) → spliceR2 σ' (a1, a2) j = μ j then
            mat2ToBlock2 (hTraceless n lam) (fun t : Fin 2 => spliceR2 σ' (a1, a2) ⟨k + t.val, by omega⟩)
              (fun t : Fin 2 => μ ⟨k + t.val, by omega⟩) else 0) *
          (if ∀ j : Fin (k + 2), ¬(0 ≤ j.val ∧ j.val < 0 + (k + 1)) → μ j = spliceR2 τ' (b1, b2) j then
            X (fun t : Fin (k + 1) => μ ⟨0 + t.val, by omega⟩)
              (fun t : Fin (k + 1) => spliceR2 τ' (b1, b2) ⟨0 + t.val, by omega⟩) else 0) =
          if μ = f2 (μ ⟨k, by omega⟩) then
            hTraceless n lam (a1, a2) (μ ⟨k, by omega⟩, b2) * b (μ ⟨k, by omega⟩) b1
          else 0 := by
        intro μ
        by_cases hc : (∀ j : Fin (k + 2), ¬(k ≤ j.val ∧ j.val < k + 2) → spliceR2 σ' (a1, a2) j = μ j) ∧
            (∀ j : Fin (k + 2), ¬(0 ≤ j.val ∧ j.val < 0 + (k + 1)) → μ j = spliceR2 τ' (b1, b2) j)
        · have hμ : μ = f2 (μ ⟨k, by omega⟩) := by
            funext j; by_cases h1 : j.val < k
            · rw [← hc.1 j (by omega)]; simp [f2, spliceR2, h1]
            · by_cases h2 : j.val = k
              · simp [f2, spliceR2, h1, h2]; congr 1; exact Fin.ext h2
              · rw [hc.2 j (by omega)]; simp [f2, spliceR2, h1, h2]
          rw [if_pos hc.1, if_pos hc.2, if_pos hμ]
          simp only [mat2ToBlock2, Matrix.of_apply, b]
          congr 1
          · congr 1
            · ext <;> simp [spliceR2]
            · rw [hμ]; ext <;> simp [f2, spliceR2]
          · congr 1
            · funext t; rw [hμ]; by_cases ht : t.val < k
              · simp [f2, spliceR2, spliceR1, ht]
              · simp [f2, spliceR2, spliceR1, ht, show t.val = k by omega]
            · funext t; by_cases ht : t.val < k
              · simp [spliceR2, spliceR1, ht]
              · simp [spliceR2, spliceR1, ht, show t.val = k by omega]
        · have hne : μ ≠ f2 (μ ⟨k, by omega⟩) := by
            intro hμ; apply hc; constructor
            · intro j hj; rw [hμ]; simp [f2, spliceR2, show j.val < k by omega]
            · intro j hj; rw [hμ]; simp [f2, spliceR2, show ¬(j.val < k) by omega, show ¬(j.val = k) by omega]
          rw [if_neg hne]
          by_cases h1 : ∀ j : Fin (k + 2), ¬(k ≤ j.val ∧ j.val < k + 2) → spliceR2 σ' (a1, a2) j = μ j
          · rw [if_neg (fun h2 => hc ⟨h1, h2⟩), mul_zero]
          · rw [if_neg h1, zero_mul]
      simp_rw [hterm]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f2))]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro x _
          have hf : f2 x ⟨k, by omega⟩ = x := by simp [f2, spliceR2]
          rw [hf, if_pos rfl]
        · intro x₁ _ x₂ _ h; have := congrFun h ⟨k, by omega⟩; simpa [f2, spliceR2] using this
      · intro μ _ hnot; rw [if_neg]; intro hμ; apply hnot
        exact Finset.mem_image.mpr ⟨μ ⟨k, by omega⟩, Finset.mem_univ _, hμ.symm⟩
    rw [hS1, hS2]
    have hk1 : (∑ x : Site2 n, kron b (1 : Mat1 n) (a1, a2) x * hTraceless n lam x (b1, b2)) =
        ∑ x : Fin (n + 1), b a1 x * hTraceless n lam (x, a2) (b1, b2) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_eq_single a2]
      · simp [kron]
      · intro c _ hc; simp [kron, Ne.symm hc]
      · intro hc; exact absurd (Finset.mem_univ a2) hc
    have hk2 : (∑ x : Site2 n, hTraceless n lam (a1, a2) x * kron b (1 : Mat1 n) x (b1, b2)) =
        ∑ x : Fin (n + 1), hTraceless n lam (a1, a2) (x, b2) * b x b1 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_eq_single b2]
      · simp [kron]
      · intro c _ hc; simp [kron, hc]
      · intro hc; exact absurd (Finset.mem_univ b2) hc
    rw [hk1, hk2]
  rw [hslice, hinv b hb_tr]
  simp only [b, Matrix.of_apply]
  have hsp1 : ∀ (u : BlockState n (k + 1)), spliceR1 (fun t : Fin k => u ⟨t.val, by omega⟩) (u ⟨k, by omega⟩) = u := by
    intro u; funext j; by_cases hj : j.val < k
    · simp [spliceR1, hj]
    · simp only [spliceR1, dif_neg hj]; congr 1; ext; simp; omega
  rw [hsp1 σ, hsp1 τ]

/-- `applyRInv` commutes with `opL` on `BlockOp n (k + 2)` when `1 ≤ k` (disjoint endpoints!). -/
lemma applyRInv_opL {n k : ℕ} (hk : 1 ≤ k) (lam : Fin (n + 1) → ℝ)
    (rInv : Mat2 n →ₗ[ℂ] Mat1 n) (X : BlockOp n (k + 2)) :
    applyRInv rInv (opL n lam X) = opL n lam (applyRInv rInv X) := by
  ext σ τ
  simp only [applyRInv, opL, comm, Matrix.sub_apply, Matrix.mul_apply, liftBlock, Matrix.of_apply]
  set h0 := mat2ToBlock2 (hTraceless n lam)
  let σ' : BlockState n (k + 1) := fun t => σ ⟨t.val, by omega⟩
  let τ' : BlockState n (k + 1) := fun t => τ ⟨t.val, by omega⟩
  let M1 : Fin (n + 1) → Mat2 n := fun y => Matrix.of fun p q =>
    X (spliceR2 (fun t : Fin k => if t.val = 0 then y else σ ⟨t.val + 1, by omega⟩) p)
      (spliceR2 (fun t : Fin k => τ ⟨t.val + 1, by omega⟩) q)
  let M2 : Fin (n + 1) → Mat2 n := fun y => Matrix.of fun p q =>
    X (spliceR2 (fun t : Fin k => σ ⟨t.val + 1, by omega⟩) p)
      (spliceR2 (fun t : Fin k => if t.val = 0 then y else τ ⟨t.val + 1, by omega⟩) q)
  let c1 : Fin (n + 1) → ℂ := fun y => h0 (fun t : Fin 2 => σ ⟨t.val, by omega⟩)
    (fun t : Fin 2 => if t.val = 0 then τ 0 else y)
  let c2 : Fin (n + 1) → ℂ := fun y => h0 (fun t : Fin 2 => if t.val = 0 then σ 0 else y)
    (fun t : Fin 2 => τ ⟨t.val, by omega⟩)
  -- Evaluate RHS1 and RHS2
  have hRHS1 : (∑ μ : BlockState n (k + 2),
      (if ∀ j : Fin (k + 2), ¬(0 ≤ j.val ∧ j.val < 0 + 2) → σ j = μ j then
        h0 (fun t : Fin 2 => σ ⟨0 + t.val, by omega⟩) (fun t : Fin 2 => μ ⟨0 + t.val, by omega⟩) else 0) *
      (if ∀ j : Fin (k + 2), ¬(1 ≤ j.val ∧ j.val < 1 + (k + 1)) → μ j = τ j then
        rInv (Matrix.of fun p q =>
          X (spliceR2 (fun t : Fin k => μ ⟨1 + t.val, by omega⟩) p)
            (spliceR2 (fun t : Fin k => τ ⟨1 + t.val, by omega⟩) q))
          (μ ⟨1 + k, by omega⟩) (τ ⟨1 + k, by omega⟩) else 0)) =
    ∑ y : Fin (n + 1), c1 y * rInv (M1 y) (σ ⟨k + 1, by omega⟩) (τ ⟨k + 1, by omega⟩) := by
    let f : Fin (n + 1) → BlockState n (k + 2) := fun y j =>
      if j.val = 0 then τ 0 else if j.val = 1 then y else σ j
    have hterm : ∀ μ : BlockState n (k + 2),
        (if ∀ j : Fin (k + 2), ¬(0 ≤ j.val ∧ j.val < 0 + 2) → σ j = μ j then
          h0 (fun t : Fin 2 => σ ⟨0 + t.val, by omega⟩) (fun t : Fin 2 => μ ⟨0 + t.val, by omega⟩) else 0) *
        (if ∀ j : Fin (k + 2), ¬(1 ≤ j.val ∧ j.val < 1 + (k + 1)) → μ j = τ j then
          rInv (Matrix.of fun p q =>
            X (spliceR2 (fun t : Fin k => μ ⟨1 + t.val, by omega⟩) p)
              (spliceR2 (fun t : Fin k => τ ⟨1 + t.val, by omega⟩) q))
            (μ ⟨1 + k, by omega⟩) (τ ⟨1 + k, by omega⟩) else 0) =
        if μ = f (μ ⟨1, by omega⟩) then
          c1 (μ ⟨1, by omega⟩) * rInv (M1 (μ ⟨1, by omega⟩)) (σ ⟨k + 1, by omega⟩) (τ ⟨k + 1, by omega⟩)
        else 0 := by
      intro μ
      by_cases hc : (∀ j : Fin (k + 2), ¬(0 ≤ j.val ∧ j.val < 0 + 2) → σ j = μ j) ∧
          (∀ j : Fin (k + 2), ¬(1 ≤ j.val ∧ j.val < 1 + (k + 1)) → μ j = τ j)
      · have hμ : μ = f (μ ⟨1, by omega⟩) := by
          funext j; simp only [f]
          by_cases h0' : j.val = 0
          · rw [if_pos h0', show j = 0 from Fin.ext h0']; exact hc.2 0 (by simp)
          · by_cases h1' : j.val = 1
            · rw [if_neg h0', if_pos h1']; congr 1; exact Fin.ext h1'
            · rw [if_neg h0', if_neg h1']; exact (hc.1 j (by omega)).symm
        rw [if_pos hc.1, if_pos hc.2, if_pos hμ]
        have hlk : μ ⟨1 + k, by omega⟩ = σ ⟨k + 1, by omega⟩ := by
          rw [hμ]; simp only [f, show ¬(1 + k = 0) by omega, show ¬(1 + k = 1) by omega, ite_false]
          congr 1; ext; simp; omega
        have htk : τ ⟨1 + k, by omega⟩ = τ ⟨k + 1, by omega⟩ := by congr 1; ext; simp; omega
        rw [hlk, htk]
        congr 1
        · simp only [c1]; congr 1
          · funext t; congr 1; ext; simp
          · funext t; rw [hμ]; fin_cases t <;> simp [f]
        · refine congrFun (congrFun (congrArg rInv ?_) _) _
          ext p q; simp only [M1, Matrix.of_apply]; congr 1
          · congr 1; funext t; rw [hμ]
            by_cases ht0 : t.val = 0
            · simp [f, ht0]
            · simp only [f, show ¬(1 + t.val = 0) by omega, show ¬(1 + t.val = 1) by omega, ite_false, if_neg ht0]
              congr 1; ext; simp; omega
          · congr 1; funext t; congr 1; ext; simp; omega
      · have hne : μ ≠ f (μ ⟨1, by omega⟩) := by
          intro hμ; apply hc; constructor
          · intro j hj; have hj0 : j.val ≠ 0 := by omega
            have hj1 : j.val ≠ 1 := by omega
            rw [hμ]; simp only [f, if_neg hj0, if_neg hj1]
          · intro j hj; have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [hj0, hμ]; simp [f]
        rw [if_neg hne]
        by_cases h1 : ∀ j : Fin (k + 2), ¬(0 ≤ j.val ∧ j.val < 0 + 2) → σ j = μ j
        · rw [if_neg (fun h2 => hc ⟨h1, h2⟩), mul_zero]
        · rw [if_neg h1, zero_mul]
    rw [Finset.sum_congr rfl (fun μ _ => hterm μ)]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image]
      · apply Finset.sum_congr rfl; intro y _
        have hf : f y ⟨1, by omega⟩ = y := by simp [f]
        rw [hf, if_pos rfl]
      · intro y₁ _ y₂ _ h; have := congrFun h ⟨1, by omega⟩; simpa [f] using this
    · intro μ _ hnot; rw [if_neg]; intro hμ; apply hnot
      exact Finset.mem_image.mpr ⟨μ ⟨1, by omega⟩, Finset.mem_univ _, hμ.symm⟩
  have hRHS2 : (∑ μ : BlockState n (k + 2),
      (if ∀ j : Fin (k + 2), ¬(1 ≤ j.val ∧ j.val < 1 + (k + 1)) → σ j = μ j then
        rInv (Matrix.of fun p q =>
          X (spliceR2 (fun t : Fin k => σ ⟨1 + t.val, by omega⟩) p)
            (spliceR2 (fun t : Fin k => μ ⟨1 + t.val, by omega⟩) q))
          (σ ⟨1 + k, by omega⟩) (μ ⟨1 + k, by omega⟩) else 0) *
      (if ∀ j : Fin (k + 2), ¬(0 ≤ j.val ∧ j.val < 0 + 2) → μ j = τ j then
        h0 (fun t : Fin 2 => μ ⟨0 + t.val, by omega⟩) (fun t : Fin 2 => τ ⟨0 + t.val, by omega⟩) else 0)) =
    ∑ y : Fin (n + 1), rInv (M2 y) (σ ⟨k + 1, by omega⟩) (τ ⟨k + 1, by omega⟩) * c2 y := by
    let f : Fin (n + 1) → BlockState n (k + 2) := fun y j =>
      if j.val = 0 then σ 0 else if j.val = 1 then y else τ j
    have hterm : ∀ μ : BlockState n (k + 2),
        (if ∀ j : Fin (k + 2), ¬(1 ≤ j.val ∧ j.val < 1 + (k + 1)) → σ j = μ j then
          rInv (Matrix.of fun p q =>
            X (spliceR2 (fun t : Fin k => σ ⟨1 + t.val, by omega⟩) p)
              (spliceR2 (fun t : Fin k => μ ⟨1 + t.val, by omega⟩) q))
            (σ ⟨1 + k, by omega⟩) (μ ⟨1 + k, by omega⟩) else 0) *
        (if ∀ j : Fin (k + 2), ¬(0 ≤ j.val ∧ j.val < 0 + 2) → μ j = τ j then
          h0 (fun t : Fin 2 => μ ⟨0 + t.val, by omega⟩) (fun t : Fin 2 => τ ⟨0 + t.val, by omega⟩) else 0) =
        if μ = f (μ ⟨1, by omega⟩) then
          rInv (M2 (μ ⟨1, by omega⟩)) (σ ⟨k + 1, by omega⟩) (τ ⟨k + 1, by omega⟩) * c2 (μ ⟨1, by omega⟩)
        else 0 := by
      intro μ
      by_cases hc : (∀ j : Fin (k + 2), ¬(1 ≤ j.val ∧ j.val < 1 + (k + 1)) → σ j = μ j) ∧
          (∀ j : Fin (k + 2), ¬(0 ≤ j.val ∧ j.val < 0 + 2) → μ j = τ j)
      · have hμ : μ = f (μ ⟨1, by omega⟩) := by
          funext j; simp only [f]
          by_cases h0' : j.val = 0
          · rw [if_pos h0', show j = 0 from Fin.ext h0']; exact (hc.1 0 (by simp)).symm
          · by_cases h1' : j.val = 1
            · rw [if_neg h0', if_pos h1']; congr 1; exact Fin.ext h1'
            · rw [if_neg h0', if_neg h1']; exact hc.2 j (by omega)
        rw [if_pos hc.1, if_pos hc.2, if_pos hμ]
        have hlk : μ ⟨1 + k, by omega⟩ = τ ⟨k + 1, by omega⟩ := by
          rw [hμ]; simp only [f, show ¬(1 + k = 0) by omega, show ¬(1 + k = 1) by omega, ite_false]
          congr 1; ext; simp; omega
        have hsk : σ ⟨1 + k, by omega⟩ = σ ⟨k + 1, by omega⟩ := by congr 1; ext; simp; omega
        rw [hlk, hsk]
        congr 1
        · refine congrFun (congrFun (congrArg rInv ?_) _) _
          ext p q; simp only [M2, Matrix.of_apply]; congr 1
          · congr 1; funext t; congr 1; ext; simp; omega
          · congr 1; funext t; rw [hμ]
            by_cases ht0 : t.val = 0
            · simp [f, ht0]
            · simp only [f, show ¬(1 + t.val = 0) by omega, show ¬(1 + t.val = 1) by omega, ite_false, if_neg ht0]
              congr 1; ext; simp; omega
        · simp only [c2]; congr 1
          · funext t; rw [hμ]; fin_cases t <;> simp [f]
          · funext t; congr 1; ext; simp
      · have hne : μ ≠ f (μ ⟨1, by omega⟩) := by
          intro hμ; apply hc; constructor
          · intro j hj; have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [hj0, hμ]; simp [f]
          · intro j hj; have hj0 : j.val ≠ 0 := by omega
            have hj1 : j.val ≠ 1 := by omega
            rw [hμ]; simp only [f, if_neg hj0, if_neg hj1]
        rw [if_neg hne]
        by_cases h1 : ∀ j : Fin (k + 2), ¬(1 ≤ j.val ∧ j.val < 1 + (k + 1)) → σ j = μ j
        · rw [if_neg (fun h2 => hc ⟨h1, h2⟩), mul_zero]
        · rw [if_neg h1, zero_mul]
    rw [Finset.sum_congr rfl (fun μ _ => hterm μ)]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image]
      · apply Finset.sum_congr rfl; intro y _
        have hf : f y ⟨1, by omega⟩ = y := by simp [f]
        rw [hf, if_pos rfl]
      · intro y₁ _ y₂ _ h; have := congrFun h ⟨1, by omega⟩; simpa [f] using this
    · intro μ _ hnot; rw [if_neg]; intro hμ; apply hnot
      exact Finset.mem_image.mpr ⟨μ ⟨1, by omega⟩, Finset.mem_univ _, hμ.symm⟩
  rw [hRHS1, hRHS2]
  have hcomb : (∑ y : Fin (n + 1), c1 y * rInv (M1 y) (σ ⟨k + 1, by omega⟩) (τ ⟨k + 1, by omega⟩)) -
      (∑ y : Fin (n + 1), rInv (M2 y) (σ ⟨k + 1, by omega⟩) (τ ⟨k + 1, by omega⟩) * c2 y) =
      rInv ((∑ y : Fin (n + 1), c1 y • M1 y) - (∑ y : Fin (n + 1), c2 y • M2 y))
        (σ ⟨k + 1, by omega⟩) (τ ⟨k + 1, by omega⟩) := by
    rw [map_sub, map_sum, map_sum]
    simp only [Matrix.sub_apply, Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
    congr 1; apply Finset.sum_congr rfl; intro y _; ring
  rw [hcomb]
  refine congrFun (congrFun (congrArg rInv ?_) _) _
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    c1, c2, M1, M2]
  congr 1
  · let f : Fin (n + 1) → BlockState n (k + 3) := fun y j =>
      if j.val = 0 then τ 0 else if j.val = 1 then y else spliceR2 σ' (p1, p2) j
    have hterm : ∀ μ : BlockState n (k + 3),
        (if ∀ j : Fin (k + 3), ¬(0 ≤ j.val ∧ j.val < 0 + 2) → spliceR2 σ' (p1, p2) j = μ j then
          h0 (fun t : Fin 2 => spliceR2 σ' (p1, p2) ⟨0 + t.val, by omega⟩)
            (fun t : Fin 2 => μ ⟨0 + t.val, by omega⟩) else 0) *
        (if ∀ j : Fin (k + 3), ¬(1 ≤ j.val ∧ j.val < 1 + (k + 2)) → μ j = spliceR2 τ' (q1, q2) j then
          X (fun t : Fin (k + 2) => μ ⟨1 + t.val, by omega⟩)
            (fun t : Fin (k + 2) => spliceR2 τ' (q1, q2) ⟨1 + t.val, by omega⟩) else 0) =
        if μ = f (μ ⟨1, by omega⟩) then
          h0 (fun t : Fin 2 => σ ⟨t.val, by omega⟩) (fun t : Fin 2 => if t.val = 0 then τ 0 else μ ⟨1, by omega⟩) *
          X (spliceR2 (fun t : Fin k => if t.val = 0 then μ ⟨1, by omega⟩ else σ ⟨t.val + 1, by omega⟩) (p1, p2))
            (spliceR2 (fun t : Fin k => τ ⟨t.val + 1, by omega⟩) (q1, q2))
        else 0 := by
      intro μ
      by_cases hc : (∀ j : Fin (k + 3), ¬(0 ≤ j.val ∧ j.val < 0 + 2) → spliceR2 σ' (p1, p2) j = μ j) ∧
          (∀ j : Fin (k + 3), ¬(1 ≤ j.val ∧ j.val < 1 + (k + 2)) → μ j = spliceR2 τ' (q1, q2) j)
      · have hμ : μ = f (μ ⟨1, by omega⟩) := by
          funext j; simp only [f]
          by_cases h0' : j.val = 0
          · rw [if_pos h0', show j = 0 from Fin.ext h0']
            simpa [spliceR2, τ', show (0 : ℕ) < k + 1 by omega] using hc.2 0 (by simp)
          · by_cases h1' : j.val = 1
            · rw [if_neg h0', if_pos h1']; congr 1; exact Fin.ext h1'
            · rw [if_neg h0', if_neg h1']; exact (hc.1 j (by omega)).symm
        rw [if_pos hc.1, if_pos hc.2, if_pos hμ]
        congr 1
        · congr 1
          · funext t; fin_cases t <;> simp [spliceR2, σ', show (0 : ℕ) < k + 1 by omega, show (1 : ℕ) < k + 1 by omega]
          · funext t; rw [hμ]; fin_cases t <;> simp [f]
        · congr 1
          · funext t; rw [hμ]
            by_cases ht1 : t.val < k
            · by_cases ht0 : t.val = 0
              · simp only [f, spliceR2, dif_pos ht1, if_pos ht0, show ¬(1 + t.val = 0) by omega, show 1 + t.val = 1 by omega, ite_false, ite_true]
              · simp only [f, spliceR2, σ', show ¬(1 + t.val = 0) by omega, show ¬(1 + t.val = 1) by omega,
                  show 1 + t.val < k + 1 by omega, ht1, ht0, ite_false, dite_true]
                congr 1; ext; simp; omega
            · by_cases ht2 : t.val = k
              · simp only [f, spliceR2, show ¬(1 + t.val = 0) by omega, show ¬(1 + t.val = 1) by omega,
                  show ¬(1 + t.val < k + 1) by omega, if_pos (show 1 + t.val = k + 1 by omega), dif_neg ht1, if_pos ht2, ite_false, dite_false]
              · simp only [f, spliceR2, show ¬(1 + t.val = 0) by omega, show ¬(1 + t.val = 1) by omega,
                  show ¬(1 + t.val < k + 1) by omega, show ¬(1 + t.val = k + 1) by omega, dif_neg ht1, if_neg ht2, ite_false, dite_false]
          · funext t
            by_cases ht1 : t.val < k
            · simp only [spliceR2, τ', show 1 + t.val < k + 1 by omega, ht1, dite_true]
              congr 1; ext; simp; omega
            · by_cases ht2 : t.val = k
              · simp only [spliceR2, show ¬(1 + t.val < k + 1) by omega, if_pos (show 1 + t.val = k + 1 by omega), dif_neg ht1, if_pos ht2, dite_false]
              · simp only [spliceR2, show ¬(1 + t.val < k + 1) by omega, show ¬(1 + t.val = k + 1) by omega, dif_neg ht1, if_neg ht2, dite_false, ite_false]
      · have hne : μ ≠ f (μ ⟨1, by omega⟩) := by
          intro hμ; apply hc; constructor
          · intro j hj; have hj0 : j.val ≠ 0 := by omega
            have hj1 : j.val ≠ 1 := by omega
            rw [hμ]; simp only [f, if_neg hj0, if_neg hj1]
          · intro j hj; have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [hj0, hμ]; simp [f, spliceR2, τ', show (0 : ℕ) < k + 1 by omega]
        rw [if_neg hne]
        by_cases h1 : ∀ j : Fin (k + 3), ¬(0 ≤ j.val ∧ j.val < 0 + 2) → spliceR2 σ' (p1, p2) j = μ j
        · rw [if_neg (fun h2 => hc ⟨h1, h2⟩), mul_zero]
        · rw [if_neg h1, zero_mul]
    rw [Finset.sum_congr rfl (fun μ _ => hterm μ)]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image]
      · apply Finset.sum_congr rfl; intro y _
        have hf : f y ⟨1, by omega⟩ = y := by simp [f]
        rw [hf, if_pos rfl]
      · intro y₁ _ y₂ _ h; have := congrFun h ⟨1, by omega⟩; simpa [f] using this
    · intro μ _ hnot; rw [if_neg]; intro hμ; apply hnot
      exact Finset.mem_image.mpr ⟨μ ⟨1, by omega⟩, Finset.mem_univ _, hμ.symm⟩
  · let f : Fin (n + 1) → BlockState n (k + 3) := fun y j =>
      if j.val = 0 then σ 0 else if j.val = 1 then y else spliceR2 τ' (q1, q2) j
    have hterm : ∀ μ : BlockState n (k + 3),
        (if ∀ j : Fin (k + 3), ¬(1 ≤ j.val ∧ j.val < 1 + (k + 2)) → spliceR2 σ' (p1, p2) j = μ j then
          X (fun t : Fin (k + 2) => spliceR2 σ' (p1, p2) ⟨1 + t.val, by omega⟩)
            (fun t : Fin (k + 2) => μ ⟨1 + t.val, by omega⟩) else 0) *
        (if ∀ j : Fin (k + 3), ¬(0 ≤ j.val ∧ j.val < 0 + 2) → μ j = spliceR2 τ' (q1, q2) j then
          h0 (fun t : Fin 2 => μ ⟨0 + t.val, by omega⟩)
            (fun t : Fin 2 => spliceR2 τ' (q1, q2) ⟨0 + t.val, by omega⟩) else 0) =
        if μ = f (μ ⟨1, by omega⟩) then
          h0 (fun t : Fin 2 => if t.val = 0 then σ 0 else μ ⟨1, by omega⟩) (fun t : Fin 2 => τ ⟨t.val, by omega⟩) *
          X (spliceR2 (fun t : Fin k => σ ⟨t.val + 1, by omega⟩) (p1, p2))
            (spliceR2 (fun t : Fin k => if t.val = 0 then μ ⟨1, by omega⟩ else τ ⟨t.val + 1, by omega⟩) (q1, q2))
        else 0 := by
      intro μ
      by_cases hc : (∀ j : Fin (k + 3), ¬(1 ≤ j.val ∧ j.val < 1 + (k + 2)) → spliceR2 σ' (p1, p2) j = μ j) ∧
          (∀ j : Fin (k + 3), ¬(0 ≤ j.val ∧ j.val < 0 + 2) → μ j = spliceR2 τ' (q1, q2) j)
      · have hμ : μ = f (μ ⟨1, by omega⟩) := by
          funext j; simp only [f]
          by_cases h0' : j.val = 0
          · rw [if_pos h0', show j = 0 from Fin.ext h0']
            simpa [spliceR2, σ', show (0 : ℕ) < k + 1 by omega] using (hc.1 0 (by simp)).symm
          · by_cases h1' : j.val = 1
            · rw [if_neg h0', if_pos h1']; congr 1; exact Fin.ext h1'
            · rw [if_neg h0', if_neg h1']; exact hc.2 j (by omega)
        rw [if_pos hc.1, if_pos hc.2, if_pos hμ, mul_comm]
        congr 1
        · congr 1
          · funext t; rw [hμ]; fin_cases t <;> simp [f]
          · funext t; fin_cases t <;> simp [spliceR2, τ', show (0 : ℕ) < k + 1 by omega, show (1 : ℕ) < k + 1 by omega]
        · congr 1
          · funext t
            by_cases ht1 : t.val < k
            · simp only [spliceR2, σ', show 1 + t.val < k + 1 by omega, ht1, dite_true]
              congr 1; ext; simp; omega
            · by_cases ht2 : t.val = k
              · simp only [spliceR2, show ¬(1 + t.val < k + 1) by omega, if_pos (show 1 + t.val = k + 1 by omega), dif_neg ht1, if_pos ht2, dite_false]
              · simp only [spliceR2, show ¬(1 + t.val < k + 1) by omega, show ¬(1 + t.val = k + 1) by omega, dif_neg ht1, if_neg ht2, dite_false, ite_false]
          · funext t; rw [hμ]
            by_cases ht1 : t.val < k
            · by_cases ht0 : t.val = 0
              · simp only [f, spliceR2, dif_pos ht1, if_pos ht0, show ¬(1 + t.val = 0) by omega, show 1 + t.val = 1 by omega, ite_false, ite_true]
              · simp only [f, spliceR2, τ', show ¬(1 + t.val = 0) by omega, show ¬(1 + t.val = 1) by omega,
                  show 1 + t.val < k + 1 by omega, ht1, ht0, ite_false, dite_true]
                congr 1; ext; simp; omega
            · by_cases ht2 : t.val = k
              · simp only [f, spliceR2, show ¬(1 + t.val = 0) by omega, show ¬(1 + t.val = 1) by omega,
                  show ¬(1 + t.val < k + 1) by omega, if_pos (show 1 + t.val = k + 1 by omega), dif_neg ht1, if_pos ht2, ite_false, dite_false]
              · simp only [f, spliceR2, show ¬(1 + t.val = 0) by omega, show ¬(1 + t.val = 1) by omega,
                  show ¬(1 + t.val < k + 1) by omega, show ¬(1 + t.val = k + 1) by omega, dif_neg ht1, if_neg ht2, ite_false, dite_false]
      · have hne : μ ≠ f (μ ⟨1, by omega⟩) := by
          intro hμ; apply hc; constructor
          · intro j hj; have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [hj0, hμ]; simp [f, spliceR2, σ', show (0 : ℕ) < k + 1 by omega]
          · intro j hj; have hj0 : j.val ≠ 0 := by omega
            have hj1 : j.val ≠ 1 := by omega
            rw [hμ]; simp only [f, if_neg hj0, if_neg hj1]
        rw [if_neg hne]
        by_cases h1 : ∀ j : Fin (k + 3), ¬(1 ≤ j.val ∧ j.val < 1 + (k + 2)) → spliceR2 σ' (p1, p2) j = μ j
        · rw [if_neg (fun h2 => hc ⟨h1, h2⟩), mul_zero]
        · rw [if_neg h1, zero_mul]
    rw [Finset.sum_congr rfl (fun μ _ => hterm μ)]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image]
      · apply Finset.sum_congr rfl; intro y _
        have hf : f y ⟨1, by omega⟩ = y := by simp [f]
        rw [hf, if_pos rfl]
      · intro y₁ _ y₂ _ h; have := congrFun h ⟨1, by omega⟩; simpa [f] using this
    · intro μ _ hnot; rw [if_neg]; intro hμ; apply hnot
      exact Finset.mem_image.mpr ⟨μ ⟨1, by omega⟩, Finset.mem_univ _, hμ.symm⟩

/-- **Core Step-Down Lemma**: if `X, Y : ℤ → BlockOp n (k + 2)` (`1 ≤ k`, range `≥ 3`) are
traceless at both ends and satisfy `opR (X i) = opL (Y (i + 1))` for all `i : ℤ`, then there
exists `Z : ℤ → BlockOp n (k + 1)` traceless at both ends with `X i = opL (Z (i + 1))` and
`Y i = opR (Z i)` for all `i : ℤ`. -/
theorem opR_eq_opL_step_down {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (lam : Fin (n + 1) → ℝ)
    (hnc : NonconstantSpec lam) (X Y : ℤ → BlockOp n (k + 2))
    (hX : ∀ i : ℤ, IsTracelessBlock (k + 2) (X i))
    (hY : ∀ i : ℤ, IsTracelessBlock (k + 2) (Y i))
    (heq : ∀ i : ℤ, opR n lam (X i) = opL n lam (Y (i + 1))) :
    ∃ Z : ℤ → BlockOp n (k + 1),
      (∀ i : ℤ, IsTracelessBlock (k + 1) (Z i)) ∧
      (∀ i : ℤ, X i = opL n lam (Z (i + 1))) ∧
      (∀ i : ℤ, Y i = opR n lam (Z i)) := by
  rcases exists_rInv n hn lam hnc with ⟨rInv, htr, hinv⟩
  let Z : ℤ → BlockOp n (k + 1) := fun i => applyRInv rInv (Y i)
  have hZ_tr : ∀ i : ℤ, IsTracelessBlock (k + 1) (Z i) := by
    intro i
    cases k with
    | zero => omega
    | succ k' =>
      exact ⟨trLeft_applyRInv (by omega) rInv (Y i) (hY i).1, trRight_applyRInv rInv htr (Y i)⟩
  have hX_eq : ∀ i : ℤ, X i = opL n lam (Z (i + 1)) := by
    intro i
    calc X i = applyRInv rInv (opR n lam (X i)) := (applyRInv_opR lam rInv hinv (X i) (hX i).2).symm
      _ = applyRInv rInv (opL n lam (Y (i + 1))) := by rw [heq i]
      _ = opL n lam (applyRInv rInv (Y (i + 1))) := applyRInv_opL hk lam rInv (Y (i + 1))
      _ = opL n lam (Z (i + 1)) := rfl
  have hY_eq : ∀ i : ℤ, Y i = opR n lam (Z i) := by
    intro i
    have hdiff : opL n lam (Y i - opR n lam (Z i)) = 0 := by
      rw [opL_sub]
      have h1 := heq (i - 1)
      rw [sub_add_cancel] at h1
      rw [← h1, hX_eq (i - 1), sub_add_cancel, opR_opL_comm hk lam (Z i), sub_self]
    have htr_diff : trLeft (Y i - opR n lam (Z i)) = 0 := by
      rw [trLeft_sub, (hY i).1, (isTracelessBlock_opR hk lam (Z i) (hZ_tr i)).1, sub_self]
    exact sub_eq_zero.mp (block_endpoint_comm_injective_left hn lam hnc _ htr_diff hdiff)
  exact ⟨Z, hZ_tr, hX_eq, hY_eq⟩

/-! ### Section 2: Canonical Doubling Hierarchy `deltaK` & Top-Block Rigidity -/

/-- Canonical `(m + 2)`-site doubling operator `δ_{m+2}`:
`deltaK n lam 0 = h₀`, `deltaK n lam (m + 1) = opR n lam (deltaK n lam m)`. -/
noncomputable def deltaK (n : ℕ) (lam : Fin (n + 1) → ℝ) : (m : ℕ) → BlockOp n (m + 2)
  | 0 => mat2ToBlock2 (hTraceless n lam)
  | m + 1 => opR n lam (deltaK n lam m)

lemma deltaK_isTraceless (n : ℕ) (lam : Fin (n + 1) → ℝ) (m : ℕ) :
    IsTracelessBlock (m + 2) (deltaK n lam m) := by
  induction m with
  | zero => exact hTraceless_block2_traceless n lam
  | succ m ih => exact isTracelessBlock_opR (by omega) lam (deltaK n lam m) ih

lemma deltaKBlock_ne_zero {n : ℕ} (hn : 1 ≤ n) (lam : Fin (n + 1) → ℝ) (hnc : NonconstantSpec lam)
    (m : ℕ) : deltaK n lam m ≠ 0 := by
  induction m with
  | zero =>
    intro h0; apply hTraceless_ne_zero n lam hnc
    ext ⟨a, b⟩ ⟨a', b'⟩
    have h := congrFun (congrFun h0 (Fin.cons a (fun _ => b))) (Fin.cons a' (fun _ => b'))
    simpa [deltaK, mat2ToBlock2] using h
  | succ m ih =>
    intro h0
    exact ih (block_endpoint_comm_injective_right hn lam hnc (deltaK n lam m)
      (deltaK_isTraceless n lam m).2 h0)

/-- Left-right associativity of doubling: `opL (deltaK m) = deltaK (m + 1)`. -/
lemma deltaK_left_eq_right (n : ℕ) (lam : Fin (n + 1) → ℝ) (m : ℕ) :
    opL n lam (deltaK n lam m) = deltaK n lam (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    calc opL n lam (deltaK n lam (m + 1))
        = opL n lam (opR n lam (deltaK n lam m)) := rfl
      _ = opR n lam (opL n lam (deltaK n lam m)) := (opR_opL_comm (by omega) lam _).symm
      _ = opR n lam (deltaK n lam (m + 1)) := by rw [ih]
      _ = deltaK n lam (m + 2) := rfl

/-- Helper converting `BlockOp n 2` to `Mat2 n`. -/
def block2ToMat2 {n : ℕ} (A : BlockOp n 2) : Mat2 n :=
  Matrix.of fun p q => A (Fin.cons p.1 (fun _ => p.2)) (Fin.cons q.1 (fun _ => q.2))

lemma mat2ToBlock2_block2ToMat2 {n : ℕ} (A : BlockOp n 2) :
    mat2ToBlock2 (block2ToMat2 A) = A := by
  ext σ τ; simp only [mat2ToBlock2, block2ToMat2, Matrix.of_apply]
  congr 1 <;> (funext j; fin_cases j <;> rfl)

lemma block2ToMat2_mat2ToBlock2 {n : ℕ} (M : Mat2 n) :
    block2ToMat2 (mat2ToBlock2 M) = M := by
  ext ⟨a, b⟩ ⟨c, d⟩; rfl

lemma tr2_1_block2ToMat2 {n : ℕ} (A : BlockOp n 2) (hA : trLeft A = 0) :
    tr2_1 n (block2ToMat2 A) = 0 := by
  ext a b
  have h := congrFun (congrFun hA (fun _ => a)) (fun _ => b)
  simpa [tr2_1, trLeft, block2ToMat2] using h

lemma tr2_2_block2ToMat2 {n : ℕ} (A : BlockOp n 2) (hA : trRight A = 0) :
    tr2_2 n (block2ToMat2 A) = 0 := by
  ext a b
  have h := congrFun (congrFun hA (fun _ => a)) (fun _ => b)
  simp only [tr2_2, trRight, block2ToMat2, Matrix.of_apply, Matrix.zero_apply] at h ⊢
  convert h using 2 with x
  congr 1 <;> (funext j; fin_cases j <;> simp [Fin.snoc])

/-- Convert `opR n lam A = opL n lam B` on `BlockOp n 2` into `embed12`/`embed23` form on `Site3 n`. -/
lemma opR_eq_opL_to_embed12_embed23 {n : ℕ} (lam : Fin (n + 1) → ℝ)
    (A B : BlockOp n 2) (h : opR n lam A = opL n lam B) :
    comm (embed12 n (block2ToMat2 A)) (embed23 n (hTraceless n lam)) =
    comm (embed12 n (hTraceless n lam)) (embed23 n (block2ToMat2 B)) := by
  ext ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  let equiv3 : Site3 n ≃ BlockState n 3 :=
    { toFun := fun p => Fin.cons p.1 (Fin.cons p.2.1 (fun _ => p.2.2))
      invFun := fun f => (f 0, f 1, f 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun f => by funext j; fin_cases j <;> rfl }
  have hlift0 : ∀ (M : Mat2 n) (p q : Site3 n),
      (liftBlock (m := 3) 0 (by omega) (mat2ToBlock2 M)) (equiv3 p) (equiv3 q) = embed12 n M p q := by
    intro M ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩
    simp only [liftBlock, mat2ToBlock2, embed12, equiv3, Matrix.of_apply, Equiv.coe_fn_mk]
    have hiff : (∀ j : Fin 3, ¬(0 ≤ j.val ∧ j.val < 0 + 2) →
        (Fin.cons p1 (Fin.cons p2 (fun _ : Fin 1 => p3)) : BlockState n 3) j =
        (Fin.cons q1 (Fin.cons q2 (fun _ : Fin 1 => q3)) : BlockState n 3) j) ↔ p3 = q3 := by
      constructor
      · intro hh; exact hh 2 (by simp)
      · intro hp j hj; fin_cases j <;> simp at hj <;> exact hp
    by_cases hp : p3 = q3
    · rw [if_pos (hiff.mpr hp), if_pos hp]; rfl
    · rw [if_neg (mt hiff.mp hp), if_neg hp]
  have hlift1 : ∀ (M : Mat2 n) (p q : Site3 n),
      (liftBlock (m := 3) 1 (by omega) (mat2ToBlock2 M)) (equiv3 p) (equiv3 q) = embed23 n M p q := by
    intro M ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩
    simp only [liftBlock, mat2ToBlock2, embed23, equiv3, Matrix.of_apply, Equiv.coe_fn_mk]
    have hiff : (∀ j : Fin 3, ¬(1 ≤ j.val ∧ j.val < 1 + 2) →
        (Fin.cons p1 (Fin.cons p2 (fun _ : Fin 1 => p3)) : BlockState n 3) j =
        (Fin.cons q1 (Fin.cons q2 (fun _ : Fin 1 => q3)) : BlockState n 3) j) ↔ p1 = q1 := by
      constructor
      · intro hh; exact hh 0 (by simp)
      · intro hp j hj; fin_cases j <;> simp at hj <;> exact hp
    by_cases hp : p1 = q1
    · rw [if_pos (hiff.mpr hp), if_pos hp]; rfl
    · rw [if_neg (mt hiff.mp hp), if_neg hp]
  have hmul : ∀ (P Q : BlockOp n 3) (P' Q' : Matrix (Site3 n) (Site3 n) ℂ),
      (∀ p q, P (equiv3 p) (equiv3 q) = P' p q) →
      (∀ p q, Q (equiv3 p) (equiv3 q) = Q' p q) →
      (P * Q) (equiv3 (a1, a2, a3)) (equiv3 (b1, b2, b3)) = (P' * Q') (a1, a2, a3) (b1, b2, b3) := by
    intro P Q P' Q' hP hQ
    simp only [Matrix.mul_apply]
    rw [← equiv3.sum_comp]
    apply Finset.sum_congr rfl; intro x _
    rw [hP, hQ]
  have he := congrFun (congrFun h (equiv3 (a1, a2, a3))) (equiv3 (b1, b2, b3))
  rw [← mat2ToBlock2_block2ToMat2 A, ← mat2ToBlock2_block2ToMat2 B] at he
  simp only [opR, opL, comm, Matrix.sub_apply] at he ⊢
  rw [hmul _ _ _ _ (hlift0 (block2ToMat2 A)) (hlift1 (hTraceless n lam)),
      hmul _ _ _ _ (hlift1 (hTraceless n lam)) (hlift0 (block2ToMat2 A)),
      hmul _ _ _ _ (hlift0 (hTraceless n lam)) (hlift1 (block2ToMat2 B)),
      hmul _ _ _ _ (hlift1 (block2ToMat2 B)) (hlift0 (hTraceless n lam))] at he
  exact he

/-- **Top-Block Rigidity on `ℤ` (Hokkyo `2501.18400v3` Prop. 6)**:
For ANY `m : ℕ` (range `m + 2 ≥ 2`), if `X : ℤ → BlockOp n (m + 2)` is traceless at both ends
and satisfies `opR (X i) = opL (X (i + 1))` for every `i : ℤ`, then there is a SINGLE
site-independent scalar `c : ℂ` such that `X i = c • deltaK n lam m` for all `i : ℤ`. -/
theorem top_block_rigidity_int {n : ℕ} (hn : 1 ≤ n) (lam : Fin (n + 1) → ℝ)
    (hnc : NonconstantSpec lam) :
    ∀ (m : ℕ) (X : ℤ → BlockOp n (m + 2)),
      (∀ i : ℤ, IsTracelessBlock (m + 2) (X i)) →
      (∀ i : ℤ, opR n lam (X i) = opL n lam (X (i + 1))) →
      ∃ c : ℂ, ∀ i : ℤ, X i = c • deltaK n lam m := by
  intro m
  induction m with
  | zero =>
    intro X hX heq
    rcases two_site_constraint_physical n hn lam hnc (fun i => block2ToMat2 (X i))
      (fun i => tr2_1_block2ToMat2 (X i) (hX i).1)
      (fun i => tr2_2_block2ToMat2 (X i) (hX i).2)
      (fun i => opR_eq_opL_to_embed12_embed23 lam (X i) (X (i + 1)) (heq i)) with ⟨b, hb⟩
    refine ⟨b, fun i => ?_⟩
    rw [← mat2ToBlock2_block2ToMat2 (X i), hb i]
    ext σ τ; rfl
  | succ m ih =>
    intro X hX heq
    rcases opR_eq_opL_step_down hn (by omega) lam hnc X X hX hX heq with ⟨Z, hZ, hXL, hXR⟩
    have hZ_eq : ∀ i : ℤ, opR n lam (Z i) = opL n lam (Z (i + 1)) := by
      intro i; rw [← hXR i, ← hXL i]
    rcases ih Z hZ hZ_eq with ⟨c, hc⟩
    refine ⟨c, fun i => ?_⟩
    rw [hXL i, hc (i + 1), opL_smul, deltaK_left_eq_right]


/-! ### Section 3: Hokkyo Lemma 7, Lemma 13, and Proposition 12 Descent (`k ≥ 4 → k = 3`) -/

/-- Pure associative-ring form of Hokkyo `2501.18400v3` Lemma 7 (Eq. 58 / Eq. 104):
whenever `[D, E] = 0`, `[[[D, C], C], E] + [D, [[C, E], C]] = 2 • [[[D, C], E], C]`. -/
lemma double_comm_split {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] (D C E : R) (hDE : comm D E = 0) :
    comm (comm (comm D C) C) E + comm D (comm (comm C E) C) =
    (2 : ℂ) • comm (comm (comm D C) E) C := by
  have h1 : D * E = E * D := sub_eq_zero.mp hDE
  have hJ1 : comm (comm (comm D C) C) E =
      comm (comm (comm D C) E) C + comm (comm D C) (comm C E) := by
    simp only [comm]; noncomm_ring
  have hDC_E : comm (comm D C) E = comm D (comm C E) := by
    simp only [comm]
    calc (D * C - C * D) * E - E * (D * C - C * D)
        = D * C * E - C * (D * E) - (E * D) * C + E * C * D := by noncomm_ring
      _ = D * C * E - C * (E * D) - (D * E) * C + E * C * D := by rw [h1]
      _ = D * (C * E - E * C) - (C * E - E * C) * D := by noncomm_ring
  have hJ2 : comm D (comm (comm C E) C) =
      comm (comm D (comm C E)) C - comm (comm D C) (comm C E) := by
    simp only [comm]; noncomm_ring
  rw [hJ1, hJ2, ← hDC_E, two_smul]
  abel

/-- Helper Jacobi identity when `[A, C] = 0`: `[[A, B], C] = [A, [B, C]]`. -/
lemma comm_assoc_of_comm_zero {R : Type*} [Ring R] (A B C : R) (hAC : comm A C = 0) :
    comm (comm A B) C = comm A (comm B C) := by
  have h1 : A * C = C * A := sub_eq_zero.mp hAC
  simp only [comm]
  calc (A * B - B * A) * C - C * (A * B - B * A)
      = A * B * C - B * (A * C) - (C * A) * B + C * B * A := by noncomm_ring
    _ = A * B * C - B * (C * A) - (A * C) * B + C * B * A := by rw [h1]
    _ = A * (B * C - C * B) - (B * C - C * B) * A := by noncomm_ring

/-- Helper: `liftBlock` congruence on offset equality. -/
lemma liftBlock_congr_offset {n k m : ℕ} {r₁ r₂ : ℕ} (h : r₁ = r₂)
    {hr₁ : r₁ + k ≤ m} {hr₂ : r₂ + k ≤ m} (A : BlockOp n k) :
    liftBlock (m := m) r₁ hr₁ A = liftBlock (m := m) r₂ hr₂ A := by
  subst h; rfl

/-- Helper: `liftBlock` congruence on block size equality (for transporting `deltaK`). -/
lemma liftBlock_deltaK_congr {n m : ℕ} (lam : Fin (n + 1) → ℝ) {r₁ r₂ a₁ a₂ : ℕ}
    (hr : r₁ = r₂) (ha : a₁ = a₂) {h1 : r₁ + (a₁ + 2) ≤ m} {h2 : r₂ + (a₂ + 2) ≤ m} :
    liftBlock (m := m) r₁ h1 (deltaK n lam a₁) = liftBlock (m := m) r₂ h2 (deltaK n lam a₂) := by
  subst hr; subst ha; rfl

/-- Splitting `deltaK n lam m` at any interior bond `1 ≤ l ≤ m - 1`:
`deltaK m = [[deltaK (l-1) at 0, h₀ at l], deltaK (m-l-1) at l+1]`. -/
lemma deltaK_split (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    ∀ (r l : ℕ), 1 ≤ l →
      deltaK n lam (l + 1 + r) =
      comm (comm (liftBlock (m := l + 1 + r + 2) 0 (by omega) (deltaK n lam (l - 1)))
                 (liftBlock (m := l + 1 + r + 2) l (by omega) (mat2ToBlock2 (hTraceless n lam))))
           (liftBlock (m := l + 1 + r + 2) (l + 1) (by omega) (deltaK n lam r)) := by
  intro r
  induction r with
  | zero =>
    intro l hl
    cases l with
    | zero => omega
    | succ l' =>
      set h0 := mat2ToBlock2 (hTraceless n lam)
      change opR n lam (opR n lam (deltaK n lam l')) = _
      simp only [opR, liftBlock_comm, liftBlock_comp]
      rw [liftBlock_congr_offset (show 0 + 0 = 0 by omega),
          liftBlock_congr_offset (show 0 + (l' + 1) = l' + 1 by omega)]
      rfl
  | succ r ih =>
    intro l hl
    set h0 := mat2ToBlock2 (hTraceless n lam)
    have hstep : deltaK n lam (l + 1 + (r + 1)) = opR n lam (deltaK n lam (l + 1 + r)) := rfl
    rw [hstep, ih l hl]
    simp only [opR, liftBlock_comm, liftBlock_comp]
    have hdisj1 : comm (liftBlock (m := l + 1 + (r + 1) + 2) (0 + 0) (by omega) (deltaK n lam (l - 1)))
        (liftBlock (m := l + 1 + (r + 1) + 2) (l + 1 + r + 1) (by omega) h0) = 0 :=
      liftBlock_comm_disjoint _ _ _ _ (Or.inl (by omega)) _ _
    have hdisj2 : comm (liftBlock (m := l + 1 + (r + 1) + 2) (0 + l) (by omega) h0)
        (liftBlock (m := l + 1 + (r + 1) + 2) (l + 1 + r + 1) (by omega) h0) = 0 :=
      liftBlock_comm_disjoint _ _ _ _ (Or.inl (by omega)) _ _
    have hdisj12 : comm (comm (liftBlock (m := l + 1 + (r + 1) + 2) (0 + 0) (by omega) (deltaK n lam (l - 1)))
        (liftBlock (m := l + 1 + (r + 1) + 2) (0 + l) (by omega) h0))
        (liftBlock (m := l + 1 + (r + 1) + 2) (l + 1 + r + 1) (by omega) h0) = 0 := by
      have ha : liftBlock (m := l + 1 + (r + 1) + 2) (0 + 0) (by omega) (deltaK n lam (l - 1)) *
          liftBlock (m := l + 1 + (r + 1) + 2) (l + 1 + r + 1) (by omega) h0 =
          liftBlock (m := l + 1 + (r + 1) + 2) (l + 1 + r + 1) (by omega) h0 *
          liftBlock (m := l + 1 + (r + 1) + 2) (0 + 0) (by omega) (deltaK n lam (l - 1)) :=
        sub_eq_zero.mp hdisj1
      have hb : liftBlock (m := l + 1 + (r + 1) + 2) (0 + l) (by omega) h0 *
          liftBlock (m := l + 1 + (r + 1) + 2) (l + 1 + r + 1) (by omega) h0 =
          liftBlock (m := l + 1 + (r + 1) + 2) (l + 1 + r + 1) (by omega) h0 *
          liftBlock (m := l + 1 + (r + 1) + 2) (0 + l) (by omega) h0 :=
        sub_eq_zero.mp hdisj2
      have hcomm_of : ∀ (A B X : BlockOp n (l + 1 + (r + 1) + 2)),
          A * X = X * A → B * X = X * B → comm (comm A B) X = 0 := by
        intro A B X hAX hBX; simp only [comm]
        calc (A * B - B * A) * X - X * (A * B - B * A)
            = A * (B * X) - B * (A * X) - (X * A) * B + (X * B) * A := by noncomm_ring
          _ = A * (X * B) - B * (X * A) - (A * X) * B + (B * X) * A := by rw [hAX, hBX]
          _ = 0 := by noncomm_ring
      exact hcomm_of _ _ _ ha hb
    rw [comm_assoc_of_comm_zero _ _ _ hdisj12]
    have hR : comm (liftBlock (m := l + 1 + (r + 1) + 2) (0 + (l + 1)) (by omega) (deltaK n lam r))
        (liftBlock (m := l + 1 + (r + 1) + 2) (l + 1 + r + 1) (by omega) h0) =
        liftBlock (m := l + 1 + (r + 1) + 2) (l + 1) (by omega) (deltaK n lam (r + 1)) := by
      change _ = liftBlock (m := l + 1 + (r + 1) + 2) (l + 1) (by omega) (opR n lam (deltaK n lam r))
      simp only [opR, liftBlock_comm, liftBlock_comp]
      rw [liftBlock_congr_offset (hr₂ := by omega) (show l + 1 + 0 = 0 + (l + 1) by omega),
          liftBlock_congr_offset (hr₂ := by omega) (show l + 1 + (r + 1) = l + 1 + r + 1 by omega)]
    rw [hR, liftBlock_congr_offset (hr₂ := by omega) (show 0 + 0 = 0 by omega),
        liftBlock_congr_offset (hr₂ := by omega) (show 0 + l = l by omega)]

/-- Transported form of `deltaK_split` for arbitrary `m` with `1 ≤ l` and `l < m`. -/
lemma deltaK_split_aux (n : ℕ) (lam : Fin (n + 1) → ℝ) (m l r : ℕ)
    (hl1 : 1 ≤ l) (hm : l + 1 + r = m) :
    deltaK n lam m =
    comm (comm (liftBlock (m := m + 2) 0 (by omega) (deltaK n lam (l - 1)))
               (liftBlock (m := m + 2) l (by omega) (mat2ToBlock2 (hTraceless n lam))))
         (liftBlock (m := m + 2) (l + 1) (by omega) (deltaK n lam r)) := by
  subst hm; exact deltaK_split n lam r l hl1

lemma deltaK_split_of_lt (n : ℕ) (lam : Fin (n + 1) → ℝ) (m l : ℕ) (hl1 : 1 ≤ l) (hlm : l < m) :
    deltaK n lam m =
    comm (comm (liftBlock (m := m + 2) 0 (by omega) (deltaK n lam (l - 1)))
               (liftBlock (m := m + 2) l (by omega) (mat2ToBlock2 (hTraceless n lam))))
         (liftBlock (m := m + 2) (l + 1) (by omega) (deltaK n lam (m - l - 1))) :=
  deltaK_split_aux n lam m l (m - l - 1) hl1 (by omega)

/-- Internal commutator term `F^{(m+2)}_l = [δ_{m+2}, h₀^{(l)}]` for `0 ≤ l ≤ m`. -/
noncomputable def F_term (n : ℕ) (lam : Fin (n + 1) → ℝ) (m l : ℕ) (hl : l ≤ m) :
    BlockOp n (m + 2) :=
  comm (deltaK n lam m) (liftBlock (m := m + 2) l (by omega) (mat2ToBlock2 (hTraceless n lam)))

/-- Total internal commutator `F^{(m+2)} = ∑_{l=0}^m F^{(m+2)}_l`. -/
noncomputable def F_sum (n : ℕ) (lam : Fin (n + 1) → ℝ) (m : ℕ) : BlockOp n (m + 2) :=
  ∑ l : Fin (m + 1), F_term n lam m l.val (by omega)

/-- Hokkyo Lemma 13 left split `F_{L, l}^{(m+2)}`. -/
noncomputable def F_L (n : ℕ) (lam : Fin (n + 1) → ℝ) (m l : ℕ) (hl : l ≤ m) :
    BlockOp n (m + 2) :=
  if h : 1 ≤ l ∧ l < m then
    let h0 := mat2ToBlock2 (hTraceless n lam)
    let D := liftBlock (m := m + 2) 0 (by omega) (deltaK n lam (l - 1))
    let C := liftBlock (m := m + 2) l (by omega) h0
    let E := liftBlock (m := m + 2) (l + 1) (by omega) (deltaK n lam (m - l - 1))
    comm (comm (comm D C) C) E
  else
    F_term n lam m l hl

/-- Hokkyo Lemma 13 right split `F_{R, l}^{(m+2)}`. -/
noncomputable def F_R (n : ℕ) (lam : Fin (n + 1) → ℝ) (m l : ℕ) (hl : l ≤ m) :
    BlockOp n (m + 2) :=
  if h : 1 ≤ l ∧ l < m then
    let h0 := mat2ToBlock2 (hTraceless n lam)
    let D := liftBlock (m := m + 2) 0 (by omega) (deltaK n lam (l - 1))
    let C := liftBlock (m := m + 2) l (by omega) h0
    let E := liftBlock (m := m + 2) (l + 1) (by omega) (deltaK n lam (m - l - 1))
    comm D (comm (comm C E) C)
  else
    F_term n lam m l hl

/-- Eq. (118): `F_L + F_R = 2 • F_term` for all `0 ≤ l ≤ m`. -/
lemma F_L_add_F_R (n : ℕ) (lam : Fin (n + 1) → ℝ) (m l : ℕ) (hl : l ≤ m) :
    F_L n lam m l hl + F_R n lam m l hl = (2 : ℂ) • F_term n lam m l hl := by
  by_cases h : 1 ≤ l ∧ l < m
  · simp only [F_L, F_R, dif_pos h]
    have hDE : comm (liftBlock (m := m + 2) 0 (by omega) (deltaK n lam (l - 1)))
        (liftBlock (m := m + 2) (l + 1) (by omega) (deltaK n lam (m - l - 1))) = 0 :=
      liftBlock_comm_disjoint _ _ _ _ (Or.inl (by omega)) _ _
    rw [double_comm_split _ _ _ hDE]
    congr 1; simp only [F_term]; congr 1
    exact (deltaK_split_of_lt n lam m l h.1 h.2).symm
  · simp only [F_L, F_R, dif_neg h, two_smul]

/-- Eq. (120): `opR (F_L m l) = F_L (m + 1) l` for `1 ≤ m` and `l ≤ m`. -/
lemma opR_F_L (n : ℕ) (lam : Fin (n + 1) → ℝ) (m l : ℕ) (hm : 1 ≤ m) (hl : l ≤ m) :
    opR n lam (F_L n lam m l hl) = F_L n lam (m + 1) l (by omega) := by
  set h0 := mat2ToBlock2 (hTraceless n lam)
  by_cases hl0 : l = 0
  · subst hl0
    have hneg1 : ¬(1 ≤ 0 ∧ 0 < m) := by omega
    have hneg2 : ¬(1 ≤ 0 ∧ 0 < m + 1) := by omega
    simp only [F_L, dif_neg hneg1, dif_neg hneg2, F_term, opR, liftBlock_comm, liftBlock_comp]
    have hdisj : comm (liftBlock (m := m + 3) (0 + 0) (by omega) h0)
        (liftBlock (m := m + 3) (m + 1) (by omega) h0) = 0 :=
      liftBlock_comm_disjoint _ _ _ _ (Or.inl (by omega)) _ _
    have hJ : ∀ (A B C : BlockOp n (m + 3)), comm B C = 0 →
        comm (comm A B) C = comm (comm A C) B := by
      intro A B C hBC
      have h1 : B * C = C * B := sub_eq_zero.mp hBC
      simp only [comm]
      calc (A * B - B * A) * C - C * (A * B - B * A)
          = A * (B * C) - B * A * C - C * A * B + (C * B) * A := by noncomm_ring
        _ = A * (C * B) - B * A * C - C * A * B + (B * C) * A := by rw [h1]
        _ = (A * C - C * A) * B - B * (A * C - C * A) := by noncomm_ring
    rw [hJ _ _ _ hdisj, liftBlock_congr_offset (show 0 + 0 = 0 by omega)]
    rfl
  · by_cases hlm : l < m
    · have h1 : 1 ≤ l ∧ l < m := ⟨by omega, hlm⟩
      have h2 : 1 ≤ l ∧ l < m + 1 := ⟨by omega, by omega⟩
      simp only [F_L, dif_pos h1, dif_pos h2, opR, liftBlock_comm, liftBlock_comp]
      have hdisjD : comm (liftBlock (m := m + 3) (0 + 0) (by omega) (deltaK n lam (l - 1)))
          (liftBlock (m := m + 3) (m + 1) (by omega) h0) = 0 :=
        liftBlock_comm_disjoint _ _ _ _ (Or.inl (by omega)) _ _
      have hdisjC : comm (liftBlock (m := m + 3) (0 + l) (by omega) h0)
          (liftBlock (m := m + 3) (m + 1) (by omega) h0) = 0 :=
        liftBlock_comm_disjoint _ _ _ _ (Or.inl (by omega)) _ _
      have hcomm_of : ∀ (A B X : BlockOp n (m + 3)), comm A X = 0 → comm B X = 0 →
          comm (comm A B) X = 0 := by
        intro A B X hAX hBX
        have ha : A * X = X * A := sub_eq_zero.mp hAX
        have hb : B * X = X * B := sub_eq_zero.mp hBX
        simp only [comm]
        calc (A * B - B * A) * X - X * (A * B - B * A)
            = A * (B * X) - B * (A * X) - (X * A) * B + (X * B) * A := by noncomm_ring
          _ = A * (X * B) - B * (X * A) - (A * X) * B + (B * X) * A := by rw [ha, hb]
          _ = 0 := by noncomm_ring
      have hdisjL := hcomm_of _ _ _ (hcomm_of _ _ _ hdisjD hdisjC) hdisjC
      rw [comm_assoc_of_comm_zero _ _ _ hdisjL]
      have hR : comm (liftBlock (m := m + 3) (0 + (l + 1)) (by omega) (deltaK n lam (m - l - 1)))
          (liftBlock (m := m + 3) (m + 1) (by omega) h0) =
          liftBlock (m := m + 3) (l + 1) (by omega) (deltaK n lam (m + 1 - l - 1)) := by
        rw [liftBlock_deltaK_congr lam (h2 := by omega) rfl (show m + 1 - l - 1 = (m - l - 1) + 1 by omega)]
        change _ = liftBlock (m := m + 3) (l + 1) (by omega) (opR n lam (deltaK n lam (m - l - 1)))
        simp only [opR, liftBlock_comm, liftBlock_comp]
        rw [liftBlock_congr_offset (hr₂ := by omega) (show l + 1 + 0 = 0 + (l + 1) by omega),
            liftBlock_congr_offset (hr₂ := by omega) (show l + 1 + (m - l - 1 + 1) = m + 1 by omega)]
      rw [hR, liftBlock_congr_offset (hr₂ := by omega) (show 0 + 0 = 0 by omega),
          liftBlock_congr_offset (hr₂ := by omega) (show 0 + l = l by omega)]
    · have hle : l = m := by omega
      subst hle
      have hneg1 : ¬(1 ≤ l ∧ l < l) := by omega
      have hpos2 : 1 ≤ l ∧ l < l + 1 := ⟨by omega, by omega⟩
      simp only [F_L, dif_neg hneg1, dif_pos hpos2, F_term, opR, liftBlock_comm, liftBlock_comp]
      rw [liftBlock_deltaK_congr lam (h2 := by omega) rfl (show l + 1 - l - 1 = 0 by omega)]
      cases l with
      | zero => omega
      | succ l' =>
        change comm (comm (liftBlock (m := l' + 1 + 3) 0 (by omega) (opR n lam (deltaK n lam l')))
            (liftBlock (m := l' + 1 + 3) (0 + (l' + 1)) (by omega) h0))
            (liftBlock (m := l' + 1 + 3) (l' + 1 + 1) (by omega) h0) = _
        simp only [opR, liftBlock_comm, liftBlock_comp]
        rw [liftBlock_congr_offset (show 0 + 0 = 0 by omega),
            liftBlock_congr_offset (show 0 + (l' + 1) = l' + 1 by omega)]
        rfl

/-- Eq. (122): `opL (F_L m l) = F_L (m + 1) (l + 1)` for `1 ≤ l ≤ m`. -/
lemma opL_F_L (n : ℕ) (lam : Fin (n + 1) → ℝ) (m l : ℕ) (hl1 : 1 ≤ l) (hlm : l ≤ m) :
    opL n lam (F_L n lam m l hlm) = F_L n lam (m + 1) (l + 1) (by omega) := by
  set h0 := mat2ToBlock2 (hTraceless n lam)
  by_cases hlt : l < m
  · have h1 : 1 ≤ l ∧ l < m := ⟨hl1, hlt⟩
    have h2 : 1 ≤ l + 1 ∧ l + 1 < m + 1 := ⟨by omega, by omega⟩
    simp only [F_L, dif_pos h1, dif_pos h2, opL, liftBlock_comm, liftBlock_comp]
    have hdisjC : comm (liftBlock (m := m + 3) 0 (by omega) h0)
        (liftBlock (m := m + 3) (1 + l) (by omega) h0) = 0 :=
      liftBlock_comm_disjoint _ _ _ _ (Or.inl (by omega)) _ _
    have hdisjE : comm (liftBlock (m := m + 3) 0 (by omega) h0)
        (liftBlock (m := m + 3) (1 + (l + 1)) (by omega) (deltaK n lam (m - l - 1))) = 0 :=
      liftBlock_comm_disjoint _ _ _ _ (Or.inl (by omega)) _ _
    have hpull : ∀ (A X Y : BlockOp n (m + 3)), comm A Y = 0 →
        comm A (comm X Y) = comm (comm A X) Y := fun A X Y hAY =>
      (comm_assoc_of_comm_zero A X Y hAY).symm
    rw [hpull _ _ _ hdisjE, hpull _ _ _ hdisjC, hpull _ _ _ hdisjC]
    have hL : comm (liftBlock (m := m + 3) 0 (by omega) h0)
        (liftBlock (m := m + 3) (1 + 0) (by omega) (deltaK n lam (l - 1))) =
        liftBlock (m := m + 3) 0 (by omega) (deltaK n lam l) := by
      cases l with
      | zero => omega
      | succ l' =>
        rw [← deltaK_left_eq_right n lam l']
        simp only [opL, liftBlock_comm, liftBlock_comp]
        rw [liftBlock_congr_offset (hr₂ := by omega) (show 0 + 0 = 0 by omega),
            liftBlock_congr_offset (hr₂ := by omega) (show 0 + 1 = 1 + 0 by omega)]
        rfl
    rw [hL, liftBlock_congr_offset (hr₂ := by omega) (show 1 + l = l + 1 by omega),
        liftBlock_deltaK_congr lam (h2 := by omega) (show 1 + (l + 1) = l + 1 + 1 by omega)
          (show m - l - 1 = m + 1 - (l + 1) - 1 by omega)]
    rfl
  · have hle : l = m := by omega
    subst hle
    have hneg1 : ¬(1 ≤ l ∧ l < l) := by omega
    have hneg2 : ¬(1 ≤ l + 1 ∧ l + 1 < l + 1) := by omega
    simp only [F_L, dif_neg hneg1, dif_neg hneg2, F_term, opL, liftBlock_comm, liftBlock_comp]
    have hdisj : comm (liftBlock (m := l + 3) 0 (by omega) h0)
        (liftBlock (m := l + 3) (1 + l) (by omega) h0) = 0 :=
      liftBlock_comm_disjoint _ _ _ _ (Or.inl (by omega)) _ _
    rw [← comm_assoc_of_comm_zero _ _ _ hdisj]
    rw [liftBlock_congr_offset (show 1 + l = l + 1 by omega)]
    change comm (opL n lam (deltaK n lam l)) _ = _
    rw [deltaK_left_eq_right]

/-- Spatial reversal of `deltaK`: `revBlock (deltaK m) = (-1)^m • deltaK m`. -/
lemma revBlock_deltaK (n : ℕ) (lam : Fin (n + 1) → ℝ) (m : ℕ) :
    revBlock (deltaK n lam m) = ((-1 : ℂ) ^ m) • deltaK n lam m := by
  induction m with
  | zero => simp [deltaK, revBlock_hTraceless]
  | succ m ih =>
    change revBlock (opR n lam (deltaK n lam m)) = _
    rw [revBlock_opR, ih, opL_smul, deltaK_left_eq_right, pow_succ, mul_neg_one, neg_smul]

/-- Spatial reversal swaps `F_L` and `F_R` with sign `(-1)^m`:
`revBlock (F_L m l) = (-1)^m • F_R m (m - l)`. -/
lemma revBlock_F_L (n : ℕ) (lam : Fin (n + 1) → ℝ) (m l : ℕ) (hl : l ≤ m) :
    revBlock (F_L n lam m l hl) = ((-1 : ℂ) ^ m) • F_R n lam m (m - l) (by omega) := by
  set h0 := mat2ToBlock2 (hTraceless n lam)
  by_cases h : 1 ≤ l ∧ l < m
  · have h' : 1 ≤ m - l ∧ m - l < m := ⟨by omega, by omega⟩
    simp only [F_L, F_R, dif_pos h, dif_pos h', revBlock_comm, revBlock_liftBlock,
      revBlock_deltaK, revBlock_hTraceless]
    have hpull : ∀ (a b : ℂ) (X Y Z : BlockOp n (m + 2)),
        comm (comm (comm (a • X) Y) Y) (b • Z) = (a * b) • comm Z (comm (comm Y X) Y) := by
      intro a b X Y Z
      have hsmulL : ∀ (c : ℂ) (P Q : BlockOp n (m + 2)), comm (c • P) Q = c • comm P Q := fun c P Q => by
        simp only [comm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      have hsmulR : ∀ (c : ℂ) (P Q : BlockOp n (m + 2)), comm P (c • Q) = c • comm P Q := fun c P Q => by
        simp only [comm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rw [hsmulL, hsmulL, hsmulL, hsmulR, smul_smul]
      congr 1; simp only [comm]; noncomm_ring
    have hsign : (-1 : ℂ) ^ (l - 1) * (-1 : ℂ) ^ (m - l - 1) = (-1 : ℂ) ^ m := by
      have hexp : l - 1 + (m - l - 1) + 2 = m := by omega
      rw [← pow_add]
      conv_rhs => rw [← hexp, pow_add]
      norm_num
    rw [liftBlock_smul, liftBlock_smul, hpull, hsign]
    congr 1
    have hA : liftBlock (m := m + 2) (m + 2 - (l + 1 + (m - l - 1 + 2))) (by omega) (deltaK n lam (m - l - 1)) =
        liftBlock (m := m + 2) 0 (by omega) (deltaK n lam (m - l - 1)) :=
      liftBlock_congr_offset (show m + 2 - (l + 1 + (m - l - 1 + 2)) = 0 by omega) _
    have hB : liftBlock (m := m + 2) (m + 2 - (l + 2)) (by omega) h0 =
        liftBlock (m := m + 2) (m - l) (by omega) h0 :=
      liftBlock_congr_offset (show m + 2 - (l + 2) = m - l by omega) _
    have hC : liftBlock (m := m + 2) (m + 2 - (0 + (l - 1 + 2))) (by omega) (deltaK n lam (l - 1)) =
        liftBlock (m := m + 2) (m - l + 1) (by omega) (deltaK n lam (m - (m - l) - 1)) :=
      liftBlock_deltaK_congr lam (show m + 2 - (0 + (l - 1 + 2)) = m - l + 1 by omega)
        (show l - 1 = m - (m - l) - 1 by omega)
    rw [hA, hB, hC]
  · have h' : ¬(1 ≤ m - l ∧ m - l < m) := by omega
    simp only [F_L, F_R, dif_neg h, dif_neg h', F_term, revBlock_comm, revBlock_deltaK,
      revBlock_liftBlock, revBlock_hTraceless]
    have hsmul : ∀ (a : ℂ) (X Y : BlockOp n (m + 2)), comm (a • X) Y = a • comm X Y := by
      intro a X Y; simp only [comm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    have hB : liftBlock (m := m + 2) (m + 2 - (l + 2)) (by omega) h0 =
        liftBlock (m := m + 2) (m - l) (by omega) h0 :=
      liftBlock_congr_offset (show m + 2 - (l + 2) = m - l by omega) _
    rw [hsmul, hB]

/-- Eq. (121): `opL (F_R m l) = F_R (m + 1) (l + 1)` for `1 ≤ m` and `l ≤ m` (via `revBlock`). -/
lemma opL_F_R (n : ℕ) (lam : Fin (n + 1) → ℝ) (m l : ℕ) (hm : 1 ≤ m) (hl : l ≤ m) :
    opL n lam (F_R n lam m l hl) = F_R n lam (m + 1) (l + 1) (by omega) := by
  have h1 := revBlock_F_L n lam m (m - l) (by omega)
  have hFR_eq : ∀ {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m), a = b → F_R n lam m a ha = F_R n lam m b hb := by
    intro a b ha hb hab; subst hab; rfl
  have hFR : F_R n lam m l hl = ((-1 : ℂ) ^ m) • revBlock (F_L n lam m (m - l) (by omega)) := by
    have h2 : revBlock (F_L n lam m (m - l) (by omega)) = ((-1 : ℂ) ^ m) • F_R n lam m l hl := by
      rw [h1, hFR_eq (by omega) hl (by omega : m - (m - l) = l)]
    rw [h2, smul_smul, ← pow_add, ← two_mul, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_smul]
  rw [hFR, opL_smul]
  have hop' : opL n lam (revBlock (F_L n lam m (m - l) (by omega))) =
      -revBlock (opR n lam (F_L n lam m (m - l) (by omega))) := by
    have h := revBlock_opR n lam (F_L n lam m (m - l) (by omega))
    rw [h, neg_neg]
  rw [hop', opR_F_L n lam m (m - l) hm (by omega), revBlock_F_L n lam (m + 1) (m - l) (by omega)]
  have hFR_eq2 : ∀ {a b : ℕ} (ha : a ≤ m + 1) (hb : b ≤ m + 1), a = b →
      F_R n lam (m + 1) a ha = F_R n lam (m + 1) b hb := by
    intro a b ha hb hab; subst hab; rfl
  rw [hFR_eq2 _ _ (by omega : m + 1 - (m - l) = l + 1), smul_neg, smul_smul, pow_succ,
      ← mul_assoc, ← pow_add, ← two_mul, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow,
      one_mul, neg_one_smul, neg_neg]

/-- Eq. (123): `opR (F_R m l) = F_R (m + 1) l` for `l < m` (via `revBlock`). -/
lemma opR_F_R (n : ℕ) (lam : Fin (n + 1) → ℝ) (m l : ℕ) (hl : l < m) :
    opR n lam (F_R n lam m l (by omega)) = F_R n lam (m + 1) l (by omega) := by
  have h1 := revBlock_F_L n lam m (m - l) (by omega)
  have hFR : F_R n lam m l (by omega) = ((-1 : ℂ) ^ m) • revBlock (F_L n lam m (m - l) (by omega)) := by
    have h2 : revBlock (F_L n lam m (m - l) (by omega)) = ((-1 : ℂ) ^ m) • F_R n lam m l (by omega) := by
      have hFR_eq : ∀ {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m), a = b → F_R n lam m a ha = F_R n lam m b hb := by
        intro a b ha hb hab; subst hab; rfl
      rw [h1, hFR_eq _ _ (by omega : m - (m - l) = l)]
    rw [h2, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hFR, opR_smul]
  have hop' : opR n lam (revBlock (F_L n lam m (m - l) (by omega))) =
      -revBlock (opL n lam (F_L n lam m (m - l) (by omega))) := by
    have h := congrArg revBlock (revBlock_opR n lam (revBlock (F_L n lam m (m - l) (by omega))))
    rw [revBlock_invol, revBlock_neg, revBlock_invol] at h
    exact h
  rw [hop', opL_F_L n lam m (m - l) (by omega) (by omega),
      revBlock_F_L n lam (m + 1) (m - l + 1) (by omega)]
  have heq : F_R n lam (m + 1) (m + 1 - (m - l + 1)) (by omega) = F_R n lam (m + 1) l (by omega) := by
    congr 1; omega
  rw [heq, smul_neg, smul_smul, pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Hokkyo Eq. (124) operator `A_L^{(m+2)}` (for `1 ≤ m`). -/
noncomputable def A_L (n : ℕ) (lam : Fin (n + 1) → ℝ) (m : ℕ) : BlockOp n (m + 2) :=
  (1 / ((m + 1 : ℕ) : ℂ)) •
    ∑ j : Fin (m + 1),
      ((((m + 2 - j.val : ℕ) : ℂ) / 2) • F_L n lam m j.val (by omega) +
       (((m - j.val : ℕ) : ℂ) / 2) • F_R n lam m j.val (by omega))

/-- Hokkyo Eq. (125) operator `A_R^{(m+2)}` (for `1 ≤ m`). -/
noncomputable def A_R (n : ℕ) (lam : Fin (n + 1) → ℝ) (m : ℕ) : BlockOp n (m + 2) :=
  (1 / ((m + 1 : ℕ) : ℂ)) •
    ∑ j : Fin (m + 1),
      (((j.val : ℂ) / 2) • F_L n lam m j.val (by omega) +
       ((((j.val + 2 : ℕ) : ℂ) / 2) • F_R n lam m j.val (by omega)))

/-- Hokkyo Lemma 13 Eq. (108): `A_L m + A_R m = ((m + 2) / (m + 1)) • F_sum m`. -/
lemma A_L_add_A_R (n : ℕ) (lam : Fin (n + 1) → ℝ) (m : ℕ) :
    A_L n lam m + A_R n lam m = (((m + 2 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) • F_sum n lam m := by
  simp only [A_L, A_R, F_sum, ← smul_add, ← Finset.sum_add_distrib]
  rw [one_div, div_eq_mul_inv, mul_comm, ← smul_smul]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro j _
  have h1 : (((m + 2 - j.val : ℕ) : ℂ) / 2) + ((j.val : ℂ) / 2) = ((m + 2 : ℕ) : ℂ) / 2 := by
    have hj : j.val ≤ m + 2 := by omega
    rw [← add_div, ← Nat.cast_add, Nat.sub_add_cancel hj]
  have h2 : (((m - j.val : ℕ) : ℂ) / 2) + (((j.val + 2 : ℕ) : ℂ) / 2) = ((m + 2 : ℕ) : ℂ) / 2 := by
    have hj : j.val ≤ m := by omega
    rw [← add_div, ← Nat.cast_add]
    congr 1; exact congrArg Nat.cast (by omega : m - j.val + (j.val + 2) = m + 2)
  calc ((((m + 2 - j.val : ℕ) : ℂ) / 2) • F_L n lam m j.val (by omega) +
        (((m - j.val : ℕ) : ℂ) / 2) • F_R n lam m j.val (by omega)) +
       (((j.val : ℂ) / 2) • F_L n lam m j.val (by omega) +
        (((j.val + 2 : ℕ) : ℂ) / 2) • F_R n lam m j.val (by omega))
      = ((((m + 2 - j.val : ℕ) : ℂ) / 2) + ((j.val : ℂ) / 2)) • F_L n lam m j.val (by omega) +
        ((((m - j.val : ℕ) : ℂ) / 2) + (((j.val + 2 : ℕ) : ℂ) / 2)) • F_R n lam m j.val (by omega) := by
          simp only [add_smul]; abel
    _ = (((m + 2 : ℕ) : ℂ) / 2) • (F_L n lam m j.val (by omega) + F_R n lam m j.val (by omega)) := by
          rw [h1, h2, smul_add]
    _ = (((m + 2 : ℕ) : ℂ) / 2) • ((2 : ℂ) • F_term n lam m j.val (by omega)) := by
          rw [F_L_add_F_R]
    _ = ((m + 2 : ℕ) : ℂ) • F_term n lam m j.val (by omega) := by
          rw [smul_smul]; congr 1; ring

/-- Hokkyo Lemma 13 Eq. (107): `opR (A_L m) + opL (A_R m) = F_sum (m + 1)` for `1 ≤ m`. -/
lemma opR_A_L_add_opL_A_R (n : ℕ) (lam : Fin (n + 1) → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    opR n lam (A_L n lam m) + opL n lam (A_R n lam m) = F_sum n lam (m + 1) := by
  simp only [A_L, A_R, opR_smul, opL_smul, opR_sum, opL_sum, opR_add, opL_add, ← smul_add]
  have htermR : ∀ j : Fin (m + 1),
      (((m + 2 - j.val : ℕ) : ℂ) / 2) • opR n lam (F_L n lam m j.val (by omega)) +
      (((m - j.val : ℕ) : ℂ) / 2) • opR n lam (F_R n lam m j.val (by omega)) =
      (((m + 2 - j.val : ℕ) : ℂ) / 2) • F_L n lam (m + 1) j.val (by omega) +
      (((m - j.val : ℕ) : ℂ) / 2) • F_R n lam (m + 1) j.val (by omega) := by
    intro j
    rw [opR_F_L n lam m j.val hm (by omega)]
    congr 1
    by_cases hlt : j.val < m
    · rw [opR_F_R n lam m j.val hlt]
    · have hje : j.val = m := by omega
      simp [hje]
  have htermL : ∀ j : Fin (m + 1),
      ((j.val : ℂ) / 2) • opL n lam (F_L n lam m j.val (by omega)) +
      (((j.val + 2 : ℕ) : ℂ) / 2) • opL n lam (F_R n lam m j.val (by omega)) =
      ((j.val : ℂ) / 2) • F_L n lam (m + 1) (j.val + 1) (by omega) +
      (((j.val + 2 : ℕ) : ℂ) / 2) • F_R n lam (m + 1) (j.val + 1) (by omega) := by
    intro j
    rw [opL_F_R n lam m j.val hm (by omega)]
    congr 1
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · rw [opL_F_L n lam m j.val (by omega) (by omega)]
  rw [Finset.sum_congr rfl (fun j _ => htermR j), Finset.sum_congr rfl (fun j _ => htermL j)]
  -- Extend both sums from `Fin (m + 1)` to `Fin (m + 2)`:
  let gR : Fin (m + 2) → BlockOp n (m + 3) := fun t =>
    if h : t.val < m + 1 then
      (((m + 2 - t.val : ℕ) : ℂ) / 2) • F_L n lam (m + 1) t.val (by omega) +
      (((m - t.val : ℕ) : ℂ) / 2) • F_R n lam (m + 1) t.val (by omega)
    else 0
  let gL : Fin (m + 2) → BlockOp n (m + 3) := fun t =>
    if h : 1 ≤ t.val then
      (((t.val - 1 : ℕ) : ℂ) / 2) • F_L n lam (m + 1) t.val (by omega) +
      (((t.val + 1 : ℕ) : ℂ) / 2) • F_R n lam (m + 1) t.val (by omega)
    else 0
  have hsumR : (∑ j : Fin (m + 1),
      ((((m + 2 - j.val : ℕ) : ℂ) / 2) • F_L n lam (m + 1) j.val (by omega) +
       (((m - j.val : ℕ) : ℂ) / 2) • F_R n lam (m + 1) j.val (by omega))) =
      ∑ t : Fin (m + 2), gR t := by
    symm; rw [Fin.sum_univ_castSucc]
    have hlast : gR (Fin.last (m + 1)) = 0 := by simp [gR]
    rw [hlast, add_zero]
    apply Finset.sum_congr rfl; intro j _
    simp only [gR, Fin.val_castSucc, j.isLt, dite_true]
  have hsumL : (∑ j : Fin (m + 1),
      (((j.val : ℂ) / 2) • F_L n lam (m + 1) (j.val + 1) (by omega) +
       (((j.val + 2 : ℕ) : ℂ) / 2) • F_R n lam (m + 1) (j.val + 1) (by omega))) =
      ∑ t : Fin (m + 2), gL t := by
    symm; rw [Fin.sum_univ_succ]
    have hzero : gL 0 = 0 := by simp [gL]
    rw [hzero, zero_add]
    apply Finset.sum_congr rfl; intro j _
    simp only [gL, Fin.val_succ, show 1 ≤ j.val + 1 by omega, dite_true, Nat.add_sub_cancel]
  rw [hsumR, hsumL, ← Finset.sum_add_distrib]
  have hpt : ∀ t : Fin (m + 2), gR t + gL t = ((m + 1 : ℕ) : ℂ) • F_term n lam (m + 1) t.val (by omega) := by
    intro t
    by_cases ht0 : t.val = 0
    · have hlt : t.val < m + 1 := by omega
      have hge : ¬(1 ≤ t.val) := by omega
      simp only [gR, gL, dif_pos hlt, dif_neg hge, add_zero]
      have hneg : ¬(1 ≤ t.val ∧ t.val < m + 1) := by omega
      simp only [F_L, F_R, dif_neg hneg, ← add_smul]
      congr 1
      rw [ht0, Nat.sub_zero, Nat.sub_zero]; push_cast; ring
    · by_cases htm : t.val < m + 1
      · have hge : 1 ≤ t.val := by omega
        simp only [gR, gL, dif_pos htm, dif_pos hge]
        have hc1 : (((m + 2 - t.val : ℕ) : ℂ) / 2) + (((t.val - 1 : ℕ) : ℂ) / 2) = ((m + 1 : ℕ) : ℂ) / 2 := by
          rw [← add_div, ← Nat.cast_add]; congr 1; exact congrArg Nat.cast (by omega)
        have hc2 : (((m - t.val : ℕ) : ℂ) / 2) + (((t.val + 1 : ℕ) : ℂ) / 2) = ((m + 1 : ℕ) : ℂ) / 2 := by
          rw [← add_div, ← Nat.cast_add]; congr 1; exact congrArg Nat.cast (by omega)
        calc ((((m + 2 - t.val : ℕ) : ℂ) / 2) • F_L n lam (m + 1) t.val (by omega) +
              (((m - t.val : ℕ) : ℂ) / 2) • F_R n lam (m + 1) t.val (by omega)) +
             ((((t.val - 1 : ℕ) : ℂ) / 2) • F_L n lam (m + 1) t.val (by omega) +
              (((t.val + 1 : ℕ) : ℂ) / 2) • F_R n lam (m + 1) t.val (by omega))
            = ((((m + 2 - t.val : ℕ) : ℂ) / 2) + (((t.val - 1 : ℕ) : ℂ) / 2)) • F_L n lam (m + 1) t.val (by omega) +
              ((((m - t.val : ℕ) : ℂ) / 2) + (((t.val + 1 : ℕ) : ℂ) / 2)) • F_R n lam (m + 1) t.val (by omega) := by
                simp only [add_smul]; abel
          _ = (((m + 1 : ℕ) : ℂ) / 2) • (F_L n lam (m + 1) t.val (by omega) + F_R n lam (m + 1) t.val (by omega)) := by
                rw [hc1, hc2, smul_add]
          _ = (((m + 1 : ℕ) : ℂ) / 2) • ((2 : ℂ) • F_term n lam (m + 1) t.val (by omega)) := by
                rw [F_L_add_F_R]
          _ = ((m + 1 : ℕ) : ℂ) • F_term n lam (m + 1) t.val (by omega) := by
                rw [smul_smul]; congr 1; ring
      · have hte : t.val = m + 1 := by omega
        have hge : 1 ≤ t.val := by omega
        simp only [gR, gL, dif_neg htm, dif_pos hge, zero_add]
        have hneg : ¬(1 ≤ t.val ∧ t.val < m + 1) := by omega
        simp only [F_L, F_R, dif_neg hneg, ← add_smul]
        congr 1
        have : (((t.val - 1 : ℕ) : ℂ) / 2) + (((t.val + 1 : ℕ) : ℂ) / 2) = ((m + 1 : ℕ) : ℂ) := by
          rw [hte]; push_cast; ring
        exact this
  rw [Finset.sum_congr rfl (fun t _ => hpt t), ← Finset.smul_sum, smul_smul]
  have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [one_div, inv_mul_cancel₀ hne, one_smul]
  rfl

/-- `projExactBlock` commutes with `opR`: `projExactBlock (k + 2) (opR X) = opR (projExactBlock (k + 1) X)`. -/
lemma projExactBlock_opR {n k : ℕ} (hk : 1 ≤ k) (lam : Fin (n + 1) → ℝ) (X : BlockOp n (k + 1)) :
    projExactBlock (k + 2) (opR n lam X) = opR n lam (projExactBlock (k + 1) X) := by
  cases k with
  | zero => omega
  | succ k' =>
    -- Write `X = projExactBlock (k' + 2) X + liftBlock 1 A + liftBlock 0 B`
    set c : ℂ := (((n + 1 : ℕ) : ℂ))⁻¹
    set A : BlockOp n (k' + 1) := c • trLeft (stripRight X)
    set B : BlockOp n (k' + 1) := c • trRight X
    have hdecomp : X = projExactBlock (k' + 2) X +
        liftBlock (m := k' + 2) 1 (by omega) A + liftBlock (m := k' + 2) 0 (by omega) B := by
      simp only [projExactBlock, stripRight, stripLeft, A, B, c, liftBlock_smul, one_div]; abel
    have hopR_B : opR n lam (liftBlock (m := k' + 2) 0 (by omega) B) = 0 := by
      simp only [opR, liftBlock_comp]
      exact liftBlock_comm_disjoint _ _ _ _ (Or.inl (by omega)) _ _
    have hopR_A : projExactBlock (k' + 3) (opR n lam (liftBlock (m := k' + 2) 1 (by omega) A)) = 0 := by
      have hlift : opR n lam (liftBlock (m := k' + 2) 1 (by omega) A) =
          liftBlock (m := k' + 3) 1 (by omega) (opR n lam A) := by
        simp only [opR, liftBlock_comm, liftBlock_comp]
        rw [liftBlock_congr_offset (hr₂ := by omega) (show 0 + 1 = 1 + 0 by omega),
            liftBlock_congr_offset (hr₂ := by omega) (show 1 + k' = k' + 1 by omega)]
      rw [hlift]
      exact projExactBlock_liftBlock_one _
    conv_lhs => rw [hdecomp]
    rw [opR_add, opR_add, hopR_B, add_zero, projExactBlock_add, hopR_A, add_zero]
    exact projExactBlock_eq_self (k' + 3) _
      (isTracelessBlock_opR (by omega) lam _ (projExactBlock_isTraceless (k' + 2) X))

/-- `projExactBlock` commutes with `revBlock`. -/
lemma projExactBlock_revBlock {n k : ℕ} (hk : 2 ≤ k) (A : BlockOp n k) :
    projExactBlock k (revBlock A) = revBlock (projExactBlock k A) := by
  cases k with
  | zero => omega
  | succ k1 =>
    cases k1 with
    | zero => omega
    | succ k' =>
      set c : ℂ := (((n + 1 : ℕ) : ℂ))⁻¹
      set X : BlockOp n (k' + 1) := c • trLeft (stripRight A)
      set Y : BlockOp n (k' + 1) := c • trRight A
      have hdecomp : A = projExactBlock (k' + 2) A +
          liftBlock (m := k' + 2) 1 (by omega) X + liftBlock (m := k' + 2) 0 (by omega) Y := by
        simp only [projExactBlock, stripRight, stripLeft, X, Y, c, liftBlock_smul, one_div]; abel
      conv_lhs => rw [hdecomp]
      rw [revBlock_add, revBlock_add, revBlock_liftBlock, revBlock_liftBlock,
          projExactBlock_add, projExactBlock_add]
      rw [liftBlock_congr_offset (hr₂ := by omega) (show k' + 2 - (1 + (k' + 1)) = 0 by omega),
          liftBlock_congr_offset (hr₂ := by omega) (show k' + 2 - (0 + (k' + 1)) = 1 by omega),
          projExactBlock_liftBlock_zero (k := k') _, projExactBlock_liftBlock_one (k := k') _,
          add_zero, add_zero]
      exact projExactBlock_eq_self (k' + 2) _
        (isTracelessBlock_revBlock _ (projExactBlock_isTraceless (k' + 2) A))

/-- `projExactBlock` commutes with `opL`: `projExactBlock (k + 2) (opL X) = opL (projExactBlock (k + 1) X)`. -/
lemma projExactBlock_opL {n k : ℕ} (hk : 1 ≤ k) (lam : Fin (n + 1) → ℝ) (X : BlockOp n (k + 1)) :
    projExactBlock (k + 2) (opL n lam X) = opL n lam (projExactBlock (k + 1) X) := by
  have h := congrArg revBlock (projExactBlock_opR hk lam (revBlock X))
  rw [← projExactBlock_revBlock (by omega), revBlock_opR, revBlock_invol, projExactBlock_neg,
      revBlock_opR, ← projExactBlock_revBlock (by omega), revBlock_invol, neg_inj] at h
  exact h

/-- **Hokkyo `2501.18400v3` Proposition 12 (One-Step Descent `m + 1 → m` for `1 ≤ m`)**:
if `q : ℤ → BlockOp n (m + 2)` satisfies `IsTracelessBlock (m + 2) (q i)` and
`opL (q (i + 1)) - opR (q i) = projExactBlock (m + 3) (F_sum (m + 1))` for all `i : ℤ`,
then there exists `q' : ℤ → BlockOp n (m + 1)` with `IsTracelessBlock (m + 1) (q' i)` and
`opL (q' (i + 1)) - opR (q' i) = projExactBlock (m + 2) (F_sum m)` for all `i : ℤ`. -/
theorem hokkyo_prop12_descent_step {n : ℕ} (hn : 1 ≤ n) (lam : Fin (n + 1) → ℝ)
    (hnc : NonconstantSpec lam) (m : ℕ) (hm : 1 ≤ m)
    (q : ℤ → BlockOp n (m + 2))
    (hq_tr : ∀ i : ℤ, IsTracelessBlock (m + 2) (q i))
    (hq_eq : ∀ i : ℤ, opL n lam (q (i + 1)) - opR n lam (q i) =
      projExactBlock (m + 3) (F_sum n lam (m + 1))) :
    ∃ q' : ℤ → BlockOp n (m + 1),
      (∀ i : ℤ, IsTracelessBlock (m + 1) (q' i)) ∧
      (∀ i : ℤ, opL n lam (q' (i + 1)) - opR n lam (q' i) =
        projExactBlock (m + 2) (F_sum n lam m)) := by
  set aL : BlockOp n (m + 2) := projExactBlock (m + 2) (A_L n lam m)
  set aR : BlockOp n (m + 2) := projExactBlock (m + 2) (A_R n lam m)
  have hsplit : projExactBlock (m + 3) (F_sum n lam (m + 1)) = opR n lam aL + opL n lam aR := by
    rw [← opR_A_L_add_opL_A_R n lam m hm, projExactBlock_add,
        projExactBlock_opR (by omega), projExactBlock_opL (by omega)]
  let qL : ℤ → BlockOp n (m + 2) := fun i => q i + aL
  let qR : ℤ → BlockOp n (m + 2) := fun i => q i - aR
  have hqL_tr : ∀ i : ℤ, IsTracelessBlock (m + 2) (qL i) := fun i =>
    ⟨by rw [trLeft_add, (hq_tr i).1, (projExactBlock_isTraceless (m + 2) _).1, add_zero],
     by rw [trRight_add, (hq_tr i).2, (projExactBlock_isTraceless (m + 2) _).2, add_zero]⟩
  have hqR_tr : ∀ i : ℤ, IsTracelessBlock (m + 2) (qR i) := fun i =>
    ⟨by rw [trLeft_sub, (hq_tr i).1, (projExactBlock_isTraceless (m + 2) _).1, sub_zero],
     by rw [trRight_sub, (hq_tr i).2, (projExactBlock_isTraceless (m + 2) _).2, sub_zero]⟩
  have hRL : ∀ i : ℤ, opR n lam (qL i) = opL n lam (qR (i + 1)) := by
    intro i
    simp only [qL, qR, opR_add, opL_sub]
    have h1 := hq_eq i
    rw [hsplit] at h1
    -- `opL (q (i+1)) - opR (q i) = opR aL + opL aR ⟹ opR (q i) + opR aL = opL (q (i+1)) - opL aR`
    have h2 : opL n lam (q (i + 1)) - opL n lam aR = opR n lam (q i) + opR n lam aL := by
      calc opL n lam (q (i + 1)) - opL n lam aR
          = (opL n lam (q (i + 1)) - opR n lam (q i)) + opR n lam (q i) - opL n lam aR := by abel
        _ = (opR n lam aL + opL n lam aR) + opR n lam (q i) - opL n lam aR := by rw [h1]
        _ = opR n lam (q i) + opR n lam aL := by abel
    exact h2.symm
  rcases opR_eq_opL_step_down hn hm lam hnc qL qR hqL_tr hqR_tr hRL with ⟨p, hp_tr, hqL_eq, hqR_eq⟩
  set c : ℂ := ((m + 1 : ℕ) : ℂ) / ((m + 2 : ℕ) : ℂ)
  refine ⟨fun i => c • p i, fun i => ?_, fun i => ?_⟩
  · cases m with
    | zero => omega
    | succ m' =>
      exact ⟨by rw [trLeft_smul, (hp_tr i).1, smul_zero],
             by rw [trRight_smul, (hp_tr i).2, smul_zero]⟩
  · rw [opL_smul, opR_smul, ← smul_sub, ← hqL_eq i, ← hqR_eq i]
    have hdiff : qL i - qR i = aL + aR := by simp only [qL, qR]; abel
    rw [hdiff, show aL + aR = projExactBlock (m + 2) (A_L n lam m + A_R n lam m) from
        (projExactBlock_add (m + 2) _ _).symm, A_L_add_A_R, projExactBlock_smul, smul_smul]
    have hne1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : c * (((m + 2 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) = 1 := by
      simp only [c]; field_simp
    rw [hmul, one_smul]

/-- **Full Hokkyo Descent to Range 3 (`m ≥ 1 → m = 1`)**. -/
theorem hokkyo_descent_to_range3 {n : ℕ} (hn : 1 ≤ n) (lam : Fin (n + 1) → ℝ)
    (hnc : NonconstantSpec lam) :
    ∀ (m : ℕ), 1 ≤ m →
      (∃ q : ℤ → BlockOp n (m + 1),
        (∀ i : ℤ, IsTracelessBlock (m + 1) (q i)) ∧
        (∀ i : ℤ, opL n lam (q (i + 1)) - opR n lam (q i) =
          projExactBlock (m + 2) (F_sum n lam m))) →
      ∃ q3 : ℤ → BlockOp n 2,
        (∀ i : ℤ, IsTracelessBlock 2 (q3 i)) ∧
        (∀ i : ℤ, opL n lam (q3 (i + 1)) - opR n lam (q3 i) =
          projExactBlock 3 (F_sum n lam 1)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact id
  | succ m hm ih =>
    rintro ⟨q, hq_tr, hq_eq⟩
    exact ih (hokkyo_prop12_descent_step hn lam hnc m hm q hq_tr hq_eq)




/-! ### Section 4: The 9-Step `k = 3` Closure (`range3_eq_implies_inFiveFamilies`) -/

/-- Convert a single-site operator `G : Mat1 n` to `BlockOp n 1`. -/
def mat1ToBlock1 {n : ℕ} (G : Mat1 n) : BlockOp n 1 :=
  Matrix.of fun σ τ => G (σ 0) (τ 0)

/-- Diagonal action of a single-site generator `G : Mat1 n` on `k` sites:
`diagGen k G = ∑ a : Fin k, liftBlock a (mat1ToBlock1 G)`. -/
def diagGen {n : ℕ} (k : ℕ) (G : Mat1 n) : BlockOp n k :=
  ∑ a : Fin k, liftBlock (m := k) a.val (by omega) (mat1ToBlock1 G)

lemma revBlock_mat1ToBlock1 {n : ℕ} (G : Mat1 n) :
    revBlock (mat1ToBlock1 G) = mat1ToBlock1 G := by
  ext σ τ; simp [revBlock, mat1ToBlock1, revState]

lemma revBlock_sum {n k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BlockOp n k) :
    revBlock (∑ i ∈ s, f i) = ∑ i ∈ s, revBlock (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [revBlock_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, revBlock_add, ih, Finset.sum_insert ha]

lemma revBlock_diagGen {n k : ℕ} (G : Mat1 n) :
    revBlock (diagGen k G) = diagGen k G := by
  simp only [diagGen, revBlock_sum, revBlock_liftBlock, revBlock_mat1ToBlock1]
  rw [← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl; intro a _
  exact liftBlock_congr_offset (show k - ((Fin.revPerm a).val + 1) = a.val by simp [Fin.revPerm, Fin.val_rev]; omega) _

lemma diagGen_two_eq {n : ℕ} (G : Mat1 n) :
    diagGen 2 G = mat2ToBlock2 (kron G (1 : Mat1 n) + kron (1 : Mat1 n) G) := by
  ext σ τ
  simp only [diagGen, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Matrix.add_apply,
    liftBlock, mat1ToBlock1, mat2ToBlock2, kron, Matrix.of_apply, Matrix.one_apply]
  have h0 : (∀ j : Fin 2, ¬(0 ≤ j.val ∧ j.val < 0 + 1) → σ j = τ j) ↔ σ 1 = τ 1 := by
    constructor
    · intro h; exact h 1 (by simp)
    · intro h j hj; fin_cases j <;> simp at hj; exact h
  have h1 : (∀ j : Fin 2, ¬(1 ≤ j.val ∧ j.val < 1 + 1) → σ j = τ j) ↔ σ 0 = τ 0 := by
    constructor
    · intro h; exact h 0 (by simp)
    · intro h j hj; fin_cases j <;> simp at hj; exact h
  by_cases hs1 : σ 1 = τ 1 <;> by_cases hs0 : σ 0 = τ 0 <;> simp [h0, h1, hs0, hs1]

lemma mat2ToBlock2_mul {n : ℕ} (A B : Mat2 n) :
    mat2ToBlock2 (A * B) = mat2ToBlock2 A * mat2ToBlock2 B := by
  ext σ τ
  let e : Site2 n ≃ BlockState n 2 :=
    { toFun := fun p => Fin.cons p.1 (fun _ => p.2)
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by funext j; fin_cases j <;> rfl }
  simp only [mat2ToBlock2, Matrix.mul_apply, Matrix.of_apply]
  rw [← e.sum_comp]
  rfl

lemma mat2ToBlock2_sub {n : ℕ} (A B : Mat2 n) :
    mat2ToBlock2 (A - B) = mat2ToBlock2 A - mat2ToBlock2 B := rfl

lemma mat2ToBlock2_comm {n : ℕ} (A B : Mat2 n) :
    mat2ToBlock2 (comm A B) = comm (mat2ToBlock2 A) (mat2ToBlock2 B) := by
  simp only [comm, mat2ToBlock2_sub, mat2ToBlock2_mul]

lemma comm_diagGen_two_hTraceless (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (G : Mat1 n) (hG : comm (kron G (1 : Mat1 n) + kron (1 : Mat1 n) G) (hTraceless n lam) = 0) :
    comm (diagGen 2 G) (mat2ToBlock2 (hTraceless n lam)) = 0 := by
  rw [diagGen_two_eq, ← mat2ToBlock2_comm, hG]; ext σ τ; rfl

lemma diagGen_three_comm_lift0 {n : ℕ} (G : Mat1 n) (M : BlockOp n 2) :
    comm (diagGen 3 G) (liftBlock (m := 3) 0 (by omega) M) =
    liftBlock (m := 3) 0 (by omega) (comm (diagGen 2 G) M) := by
  have hsplit : diagGen 3 G =
      liftBlock (m := 3) 0 (by omega) (diagGen 2 G) +
      liftBlock (m := 3) 2 (by omega) (mat1ToBlock1 G) := by
    simp only [diagGen, Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two,
      liftBlock_add, liftBlock_comp]
  rw [hsplit]
  have h2 : comm (liftBlock (m := 3) 2 (by omega) (mat1ToBlock1 G)) (liftBlock (m := 3) 0 (by omega) M) = 0 :=
    liftBlock_comm_disjoint _ _ _ _ (Or.inr (by omega)) _ _
  have hadd : ∀ (A B C : BlockOp n 3), comm B C = 0 → comm (A + B) C = comm A C := by
    intro A B C hBC; simp only [comm, add_mul, mul_add] at hBC ⊢
    calc (A * C + B * C) - (C * A + C * B) = (A * C - C * A) + (B * C - C * B) := by abel
      _ = A * C - C * A := by rw [hBC, add_zero]
  rw [hadd _ _ _ h2, ← liftBlock_comm]

lemma diagGen_three_comm_lift1 {n : ℕ} (G : Mat1 n) (M : BlockOp n 2) :
    comm (diagGen 3 G) (liftBlock (m := 3) 1 (by omega) M) =
    liftBlock (m := 3) 1 (by omega) (comm (diagGen 2 G) M) := by
  have hsplit : diagGen 3 G =
      liftBlock (m := 3) 0 (by omega) (mat1ToBlock1 G) +
      liftBlock (m := 3) 1 (by omega) (diagGen 2 G) := by
    simp only [diagGen, Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two,
      liftBlock_add, liftBlock_comp, add_assoc]
  rw [hsplit]
  have h0 : comm (liftBlock (m := 3) 0 (by omega) (mat1ToBlock1 G)) (liftBlock (m := 3) 1 (by omega) M) = 0 :=
    liftBlock_comm_disjoint _ _ _ _ (Or.inl (by omega)) _ _
  have hadd : ∀ (A B C : BlockOp n 3), comm A C = 0 → comm (A + B) C = comm B C := by
    intro A B C hAC; simp only [comm, add_mul, mul_add] at hAC ⊢
    calc (A * C + B * C) - (C * A + C * B) = (A * C - C * A) + (B * C - C * B) := by abel
      _ = B * C - C * B := by rw [hAC, zero_add]
  rw [hadd _ _ _ h0, ← liftBlock_comm]

lemma diagGen_three_comm_opL {n : ℕ} (lam : Fin (n + 1) → ℝ) (G : Mat1 n)
    (hG : comm (diagGen 2 G) (mat2ToBlock2 (hTraceless n lam)) = 0) (X : BlockOp n 2) :
    comm (diagGen 3 G) (opL n lam X) = opL n lam (comm (diagGen 2 G) X) := by
  simp only [opL]
  have h0 : comm (diagGen 3 G) (liftBlock (m := 3) 0 (by omega) (mat2ToBlock2 (hTraceless n lam))) = 0 := by
    rw [diagGen_three_comm_lift0, hG, liftBlock_zero]
  have hJ : ∀ (A B C : BlockOp n 3), comm A B = 0 → comm A (comm B C) = comm B (comm A C) := by
    intro A B C hAB
    have h1 : A * B = B * A := sub_eq_zero.mp hAB
    simp only [comm]
    calc A * (B * C - C * B) - (B * C - C * B) * A
        = (A * B) * C - A * C * B - B * C * A + C * (B * A) := by noncomm_ring
      _ = (B * A) * C - A * C * B - B * C * A + C * (A * B) := by rw [h1]
      _ = B * (A * C - C * A) - (A * C - C * A) * B := by noncomm_ring
  rw [hJ _ _ _ h0, diagGen_three_comm_lift1]

lemma diagGen_three_comm_opR {n : ℕ} (lam : Fin (n + 1) → ℝ) (G : Mat1 n)
    (hG : comm (diagGen 2 G) (mat2ToBlock2 (hTraceless n lam)) = 0) (X : BlockOp n 2) :
    comm (diagGen 3 G) (opR n lam X) = opR n lam (comm (diagGen 2 G) X) := by
  simp only [opR]
  have h1 : comm (diagGen 3 G) (liftBlock (m := 3) 1 (by omega) (mat2ToBlock2 (hTraceless n lam))) = 0 := by
    rw [diagGen_three_comm_lift1, hG, liftBlock_zero]
  rw [← comm_assoc_of_comm_zero _ _ _ h1, diagGen_three_comm_lift0]

lemma trLeft_comm_diagGen {n k : ℕ} (G : Mat1 n) (A : BlockOp n (k + 1)) :
    trLeft (comm (diagGen (k + 1) G) A) = comm (diagGen k G) (trLeft A) := by
  have hsplit : diagGen (k + 1) G =
      liftBlock (m := k + 1) 0 (by omega) (mat1ToBlock1 G) +
      liftBlock (m := k + 1) 1 (by omega) (diagGen k G) := by
    simp only [diagGen, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, liftBlock_sum, liftBlock_comp]
    congr 1; apply Finset.sum_congr rfl; intro j _
    exact (liftBlock_congr_offset (show 1 + j.val = j.val + 1 by omega) _).symm
  rw [hsplit]
  have hadd : comm (liftBlock (m := k + 1) 0 (by omega) (mat1ToBlock1 G) +
      liftBlock (m := k + 1) 1 (by omega) (diagGen k G)) A =
      comm (liftBlock (m := k + 1) 0 (by omega) (mat1ToBlock1 G)) A +
      comm (liftBlock (m := k + 1) 1 (by omega) (diagGen k G)) A := by
    simp only [comm, add_mul, mul_add]; abel
  rw [hadd, trLeft_add]
  have h0 : trLeft (comm (liftBlock (m := k + 1) 0 (by omega) (mat1ToBlock1 G)) A) = 0 := by
    ext σ τ
    simp only [trLeft, comm, Matrix.sub_apply, Matrix.mul_apply, liftBlock, mat1ToBlock1,
      Matrix.of_apply, Matrix.zero_apply]
    have hmul1 : ∀ x : Fin (n + 1),
        (∑ μ : BlockState n (k + 1),
          (if ∀ j : Fin (k + 1), ¬(0 ≤ j.val ∧ j.val < 0 + 1) → (Fin.cons x σ : BlockState n (k + 1)) j = μ j then
            G x (μ 0) else 0) * A μ (Fin.cons x τ)) =
        ∑ y : Fin (n + 1), G x y * A (Fin.cons y σ) (Fin.cons x τ) := by
      intro x
      let f : Fin (n + 1) → BlockState n (k + 1) := fun y => Fin.cons y σ
      have hterm : ∀ μ : BlockState n (k + 1),
          (if ∀ j : Fin (k + 1), ¬(0 ≤ j.val ∧ j.val < 0 + 1) → (Fin.cons x σ : BlockState n (k + 1)) j = μ j then
            G x (μ 0) else 0) * A μ (Fin.cons x τ) =
          if μ = f (μ 0) then G x (μ 0) * A (Fin.cons (μ 0) σ) (Fin.cons x τ) else 0 := by
        intro μ
        by_cases hc : ∀ j : Fin (k + 1), ¬(0 ≤ j.val ∧ j.val < 0 + 1) → (Fin.cons x σ : BlockState n (k + 1)) j = μ j
        · have hμ : μ = f (μ 0) := by
            funext j; cases j using Fin.cases with
            | zero => rfl
            | succ j' => simpa [f] using (hc j'.succ (by simp)).symm
          rw [if_pos hc, if_pos hμ]; congr 1; exact congrArg (fun u => A u (Fin.cons x τ)) hμ
        · have hne : μ ≠ f (μ 0) := by
            intro hμ; apply hc; intro j hj; cases j using Fin.cases with
            | zero => simp at hj
            | succ j' => rw [hμ]; rfl
          rw [if_neg hc, zero_mul, if_neg hne]
      rw [Finset.sum_congr rfl (fun μ _ => hterm μ)]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro y _; simp [f]
        · intro y₁ _ y₂ _ h; have := congrFun h 0; simpa [f] using this
      · intro μ _ hnot; rw [if_neg]; intro hμ; apply hnot
        exact Finset.mem_image.mpr ⟨μ 0, Finset.mem_univ _, hμ.symm⟩
    have hmul2 : ∀ x : Fin (n + 1),
        (∑ μ : BlockState n (k + 1),
          A (Fin.cons x σ) μ *
          (if ∀ j : Fin (k + 1), ¬(0 ≤ j.val ∧ j.val < 0 + 1) → μ j = (Fin.cons x τ : BlockState n (k + 1)) j then
            G (μ 0) x else 0)) =
        ∑ y : Fin (n + 1), A (Fin.cons x σ) (Fin.cons y τ) * G y x := by
      intro x
      let f : Fin (n + 1) → BlockState n (k + 1) := fun y => Fin.cons y τ
      have hterm : ∀ μ : BlockState n (k + 1),
          A (Fin.cons x σ) μ *
          (if ∀ j : Fin (k + 1), ¬(0 ≤ j.val ∧ j.val < 0 + 1) → μ j = (Fin.cons x τ : BlockState n (k + 1)) j then
            G (μ 0) x else 0) =
          if μ = f (μ 0) then A (Fin.cons x σ) (Fin.cons (μ 0) τ) * G (μ 0) x else 0 := by
        intro μ
        by_cases hc : ∀ j : Fin (k + 1), ¬(0 ≤ j.val ∧ j.val < 0 + 1) → μ j = (Fin.cons x τ : BlockState n (k + 1)) j
        · have hμ : μ = f (μ 0) := by
            funext j; cases j using Fin.cases with
            | zero => rfl
            | succ j' => simpa [f] using hc j'.succ (by simp)
          rw [if_pos hc, if_pos hμ]; congr 1; exact congrArg (fun u => A (Fin.cons x σ) u) hμ
        · have hne : μ ≠ f (μ 0) := by
            intro hμ; apply hc; intro j hj; cases j using Fin.cases with
            | zero => simp at hj
            | succ j' => rw [hμ]; rfl
          rw [if_neg hc, mul_zero, if_neg hne]
      rw [Finset.sum_congr rfl (fun μ _ => hterm μ)]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro y _; simp [f]
        · intro y₁ _ y₂ _ h; have := congrFun h 0; simpa [f] using this
      · intro μ _ hnot; rw [if_neg]; intro hμ; apply hnot
        exact Finset.mem_image.mpr ⟨μ 0, Finset.mem_univ _, hμ.symm⟩
    have hmul1' : ∀ x : Fin (n + 1),
        (∑ μ : BlockState n (k + 1),
          (if ∀ j : Fin (k + 1), ¬(0 ≤ j.val ∧ j.val < 0 + 1) → (Fin.cons x σ : BlockState n (k + 1)) j = μ j then
            G ((Fin.cons x σ : BlockState n (k + 1)) ⟨0 + (0 : Fin 1).val, by omega⟩) (μ ⟨0 + (0 : Fin 1).val, by omega⟩) else 0) * A μ (Fin.cons x τ)) =
        ∑ y : Fin (n + 1), G x y * A (Fin.cons y σ) (Fin.cons x τ) := fun x => by simpa using hmul1 x
    have hmul2' : ∀ x : Fin (n + 1),
        (∑ μ : BlockState n (k + 1),
          A (Fin.cons x σ) μ *
          (if ∀ j : Fin (k + 1), ¬(0 ≤ j.val ∧ j.val < 0 + 1) → μ j = (Fin.cons x τ : BlockState n (k + 1)) j then
            G (μ ⟨0 + (0 : Fin 1).val, by omega⟩) ((Fin.cons x τ : BlockState n (k + 1)) ⟨0 + (0 : Fin 1).val, by omega⟩) else 0)) =
        ∑ y : Fin (n + 1), A (Fin.cons x σ) (Fin.cons y τ) * G y x := fun x => by simpa using hmul2 x
    rw [Finset.sum_sub_distrib, Finset.sum_congr rfl (fun x _ => hmul1' x),
        Finset.sum_congr rfl (fun x _ => hmul2' x)]
    have hswap : (∑ x : Fin (n + 1), ∑ y : Fin (n + 1), G x y * A (Fin.cons y σ) (Fin.cons x τ)) =
        ∑ x : Fin (n + 1), ∑ y : Fin (n + 1), A (Fin.cons x σ) (Fin.cons y τ) * G y x := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      ring
    rw [hswap, sub_self]
  have h1 : trLeft (comm (liftBlock (m := k + 1) 1 (by omega) (diagGen k G)) A) =
      comm (diagGen k G) (trLeft A) := by
    ext σ τ
    simp only [trLeft, comm, Matrix.sub_apply, Matrix.mul_apply, liftBlock, Matrix.of_apply]
    rw [Finset.sum_sub_distrib]
    have hL : ∀ x : Fin (n + 1),
        (∑ μ : BlockState n (k + 1),
          (if ∀ j : Fin (k + 1), ¬(1 ≤ j.val ∧ j.val < 1 + k) → (Fin.cons x σ : BlockState n (k + 1)) j = μ j then
            diagGen k G (fun t : Fin k => (Fin.cons x σ : BlockState n (k + 1)) ⟨1 + t.val, by omega⟩)
              (fun t : Fin k => μ ⟨1 + t.val, by omega⟩) else 0) * A μ (Fin.cons x τ)) =
        ∑ μ' : BlockState n k, diagGen k G σ μ' * A (Fin.cons x μ') (Fin.cons x τ) := by
      intro x
      let f : BlockState n k → BlockState n (k + 1) := fun μ' => Fin.cons x μ'
      have hterm : ∀ μ : BlockState n (k + 1),
          (if ∀ j : Fin (k + 1), ¬(1 ≤ j.val ∧ j.val < 1 + k) → (Fin.cons x σ : BlockState n (k + 1)) j = μ j then
            diagGen k G (fun t : Fin k => (Fin.cons x σ : BlockState n (k + 1)) ⟨1 + t.val, by omega⟩)
              (fun t : Fin k => μ ⟨1 + t.val, by omega⟩) else 0) * A μ (Fin.cons x τ) =
          if μ = f (fun t : Fin k => μ t.succ) then
            diagGen k G σ (fun t : Fin k => μ t.succ) * A (Fin.cons x (fun t : Fin k => μ t.succ)) (Fin.cons x τ)
          else 0 := by
        intro μ
        by_cases hc : ∀ j : Fin (k + 1), ¬(1 ≤ j.val ∧ j.val < 1 + k) → (Fin.cons x σ : BlockState n (k + 1)) j = μ j
        · have hμ : μ = f (fun t : Fin k => μ t.succ) := by
            funext j; cases j using Fin.cases with
            | zero => simpa [f] using (hc 0 (by simp)).symm
            | succ j' => rfl
          rw [if_pos hc, if_pos hμ]
          conv_lhs => rw [hμ]
          congr 1; congr 1
          · funext t
            have ht : (⟨1 + t.val, by omega⟩ : Fin (k + 1)) = t.succ := Fin.ext (by simp; omega)
            try dsimp only [f]
            rw [ht, Fin.cons_succ]
          · funext t
            have ht : (⟨1 + t.val, by omega⟩ : Fin (k + 1)) = t.succ := Fin.ext (by simp; omega)
            try dsimp only [f]
            rw [ht, Fin.cons_succ]
        · have hne : μ ≠ f (fun t : Fin k => μ t.succ) := by
            intro hμ; apply hc; intro j hj
            have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [hj0, hμ]; rfl
          rw [if_neg hc, zero_mul, if_neg hne]
      rw [Finset.sum_congr rfl (fun μ _ => hterm μ)]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro μ' _
          have hf : (fun t : Fin k => f μ' t.succ) = μ' := by funext t; rfl
          rw [hf, if_pos rfl]
        · intro u₁ _ u₂ _ h; funext t; have := congrFun h t.succ; simpa [f] using this
      · intro μ _ hnot; rw [if_neg]; intro hμ; apply hnot
        exact Finset.mem_image.mpr ⟨fun t : Fin k => μ t.succ, Finset.mem_univ _, hμ.symm⟩
    have hR : ∀ x : Fin (n + 1),
        (∑ μ : BlockState n (k + 1),
          A (Fin.cons x σ) μ *
          (if ∀ j : Fin (k + 1), ¬(1 ≤ j.val ∧ j.val < 1 + k) → μ j = (Fin.cons x τ : BlockState n (k + 1)) j then
            diagGen k G (fun t : Fin k => μ ⟨1 + t.val, by omega⟩)
              (fun t : Fin k => (Fin.cons x τ : BlockState n (k + 1)) ⟨1 + t.val, by omega⟩) else 0)) =
        ∑ μ' : BlockState n k, A (Fin.cons x σ) (Fin.cons x μ') * diagGen k G μ' τ := by
      intro x
      let f : BlockState n k → BlockState n (k + 1) := fun μ' => Fin.cons x μ'
      have hterm : ∀ μ : BlockState n (k + 1),
          A (Fin.cons x σ) μ *
          (if ∀ j : Fin (k + 1), ¬(1 ≤ j.val ∧ j.val < 1 + k) → μ j = (Fin.cons x τ : BlockState n (k + 1)) j then
            diagGen k G (fun t : Fin k => μ ⟨1 + t.val, by omega⟩)
              (fun t : Fin k => (Fin.cons x τ : BlockState n (k + 1)) ⟨1 + t.val, by omega⟩) else 0) =
          if μ = f (fun t : Fin k => μ t.succ) then
            A (Fin.cons x σ) (Fin.cons x (fun t : Fin k => μ t.succ)) * diagGen k G (fun t : Fin k => μ t.succ) τ
          else 0 := by
        intro μ
        by_cases hc : ∀ j : Fin (k + 1), ¬(1 ≤ j.val ∧ j.val < 1 + k) → μ j = (Fin.cons x τ : BlockState n (k + 1)) j
        · have hμ : μ = f (fun t : Fin k => μ t.succ) := by
            funext j; cases j using Fin.cases with
            | zero => simpa [f] using hc 0 (by simp)
            | succ j' => rfl
          rw [if_pos hc, if_pos hμ]
          conv_lhs => rw [hμ]
          congr 1; congr 1
          · funext t
            have ht : (⟨1 + t.val, by omega⟩ : Fin (k + 1)) = t.succ := Fin.ext (by simp; omega)
            try dsimp only [f]
            rw [ht, Fin.cons_succ]
          · funext t
            have ht : (⟨1 + t.val, by omega⟩ : Fin (k + 1)) = t.succ := Fin.ext (by simp; omega)
            try dsimp only [f]
            rw [ht, Fin.cons_succ]
        · have hne : μ ≠ f (fun t : Fin k => μ t.succ) := by
            intro hμ; apply hc; intro j hj
            have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [hj0, hμ]; rfl
          rw [if_neg hc, mul_zero, if_neg hne]
      rw [Finset.sum_congr rfl (fun μ _ => hterm μ)]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro μ' _
          have hf : (fun t : Fin k => f μ' t.succ) = μ' := by funext t; rfl
          rw [hf, if_pos rfl]
        · intro u₁ _ u₂ _ h; funext t; have := congrFun h t.succ; simpa [f] using this
      · intro μ _ hnot; rw [if_neg]; intro hμ; apply hnot
        exact Finset.mem_image.mpr ⟨fun t : Fin k => μ t.succ, Finset.mem_univ _, hμ.symm⟩
    rw [Finset.sum_congr rfl (fun x _ => hL x), Finset.sum_congr rfl (fun x _ => hR x)]
    congr 1
    · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro μ' _; rw [← Finset.mul_sum]
    · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro μ' _; rw [← Finset.sum_mul]
  rw [h0, zero_add, h1]

lemma trRight_comm_diagGen {n k : ℕ} (G : Mat1 n) (A : BlockOp n (k + 1)) :
    trRight (comm (diagGen (k + 1) G) A) = comm (diagGen k G) (trRight A) := by
  have h := congrArg revBlock (trLeft_comm_diagGen G (revBlock A))
  rw [← revBlock_diagGen (k := k + 1) G, ← revBlock_comm, trLeft_revBlock, revBlock_invol,
      revBlock_comm, revBlock_diagGen, trLeft_revBlock, revBlock_invol] at h
  exact h

lemma projExactBlock_three_comm_diagGen {n : ℕ} (G : Mat1 n) (A : BlockOp n 3) :
    projExactBlock 3 (comm (diagGen 3 G) A) = comm (diagGen 3 G) (projExactBlock 3 A) := by
  set c : ℂ := (((n + 1 : ℕ) : ℂ))⁻¹
  have hstripR : stripRight (comm (diagGen 3 G) A) = comm (diagGen 3 G) (stripRight A) := by
    simp only [stripRight, trRight_comm_diagGen, ← diagGen_three_comm_lift0]
    simp only [comm, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, smul_sub]; abel
  have hstripL : ∀ B : BlockOp n 3, stripLeft (comm (diagGen 3 G) B) = comm (diagGen 3 G) (stripLeft B) := by
    intro B
    simp only [stripLeft, trLeft_comm_diagGen, ← diagGen_three_comm_lift1]
    simp only [comm, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, smul_sub]; abel
  change stripLeft (stripRight (comm (diagGen 3 G) A)) = comm (diagGen 3 G) (stripLeft (stripRight A))
  rw [hstripR, hstripL]

lemma comm_diagGen_three_F_sum_one (n : ℕ) (lam : Fin (n + 1) → ℝ) (G : Mat1 n)
    (hG : comm (diagGen 2 G) (mat2ToBlock2 (hTraceless n lam)) = 0) :
    comm (diagGen 3 G) (F_sum n lam 1) = 0 := by
  have h0 : comm (diagGen 3 G) (liftBlock (m := 3) 0 (by omega) (mat2ToBlock2 (hTraceless n lam))) = 0 := by
    rw [diagGen_three_comm_lift0, hG, liftBlock_zero]
  have h1 : comm (diagGen 3 G) (liftBlock (m := 3) 1 (by omega) (mat2ToBlock2 (hTraceless n lam))) = 0 := by
    rw [diagGen_three_comm_lift1, hG, liftBlock_zero]
  have hcomm_of : ∀ (X Y : BlockOp n 3), comm (diagGen 3 G) X = 0 → comm (diagGen 3 G) Y = 0 →
      comm (diagGen 3 G) (comm X Y) = 0 := by
    intro X Y hX hY
    have hx : diagGen 3 G * X = X * diagGen 3 G := sub_eq_zero.mp hX
    have hy : diagGen 3 G * Y = Y * diagGen 3 G := sub_eq_zero.mp hY
    simp only [comm]
    calc diagGen 3 G * (X * Y - Y * X) - (X * Y - Y * X) * diagGen 3 G
        = (diagGen 3 G * X) * Y - (diagGen 3 G * Y) * X - X * (Y * diagGen 3 G) + Y * (X * diagGen 3 G) := by noncomm_ring
      _ = (X * diagGen 3 G) * Y - (Y * diagGen 3 G) * X - X * (diagGen 3 G * Y) + Y * (diagGen 3 G * X) := by rw [hx, hy]
      _ = 0 := by noncomm_ring
  have hd : comm (diagGen 3 G) (deltaK n lam 1) = 0 := hcomm_of _ _ h0 h1
  have hF1 : F_sum n lam 1 = F_term n lam 1 0 (by omega) + F_term n lam 1 1 (by omega) := by
    simp [F_sum, Fin.sum_univ_two]
  rw [hF1]; simp only [F_term]
  have hadd : ∀ (X Y : BlockOp n 3), comm (diagGen 3 G) (X + Y) = comm (diagGen 3 G) X + comm (diagGen 3 G) Y := by
    intro X Y; simp only [comm, mul_add, add_mul]; abel
  rw [hadd, hcomm_of _ _ hd h0, hcomm_of _ _ hd h1, add_zero]

lemma trace_hTraceless_sq_ne_zero (n : ℕ) (lam : Fin (n + 1) → ℝ) (hnc : NonconstantSpec lam) :
    (mat2ToBlock2 (hTraceless n lam) * mat2ToBlock2 (hTraceless n lam)).trace ≠ 0 := by
  set h0 := mat2ToBlock2 (hTraceless n lam)
  have hH : h0ᴴ = h0 := by
    ext σ τ
    have h := congrFun (congrFun (hTraceless_hermitian n lam) (σ 0, σ 1)) (τ 0, τ 1)
    simpa [h0, mat2ToBlock2] using h

  have h0ne : h0 ≠ 0 := by
    intro hzero; apply hTraceless_ne_zero n lam hnc
    ext ⟨a, b⟩ ⟨c, d⟩
    have := congrFun (congrFun hzero (Fin.cons a (fun _ => b))) (Fin.cons c (fun _ => d))
    simpa [h0, mat2ToBlock2] using this
  have hre : ((h0 * h0).trace).re = ∑ σ : BlockState n 2, ∑ τ : BlockState n 2, ‖h0 σ τ‖ ^ 2 := by
    conv_lhs => arg 1; arg 1; arg 1; rw [← hH]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, RCLike.star_def]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro σ _
    apply Finset.sum_congr rfl; intro τ _
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_eq_norm_sq (h0 σ τ)
  intro htr0
  have hsum0 : (∑ σ : BlockState n 2, ∑ τ : BlockState n 2, ‖h0 σ τ‖ ^ 2) = 0 := by
    rw [← hre, htr0, Complex.zero_re]
  apply h0ne; ext σ τ
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg _))).mp hsum0 σ (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp h1 τ (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)

lemma liftBlock_transpose {n k m : ℕ} (r : ℕ) (hr : r + k ≤ m) (A : BlockOp n k) :
    (liftBlock (m := m) r hr A)ᵀ = liftBlock (m := m) r hr Aᵀ := by
  ext σ τ
  simp only [Matrix.transpose_apply, liftBlock, Matrix.of_apply]
  have hiff : (∀ j : Fin m, ¬(r ≤ j.val ∧ j.val < r + k) → τ j = σ j) ↔
      (∀ j : Fin m, ¬(r ≤ j.val ∧ j.val < r + k) → σ j = τ j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases hc : ∀ j : Fin m, ¬(r ≤ j.val ∧ j.val < r + k) → σ j = τ j
  · rw [if_pos (hiff.mpr hc), if_pos hc]
  · rw [if_neg (mt hiff.mp hc), if_neg hc]

lemma comm_transpose {α : Type*} [Fintype α] [DecidableEq α] (A B : Matrix α α ℂ) :
    (comm A B)ᵀ = -comm Aᵀ Bᵀ := by
  simp only [comm, Matrix.transpose_sub, Matrix.transpose_mul]; abel

lemma trLeft_transpose {n k : ℕ} (A : BlockOp n (k + 1)) :
    (trLeft A)ᵀ = trLeft Aᵀ := by
  ext σ τ; simp [trLeft]

lemma trRight_transpose {n k : ℕ} (A : BlockOp n (k + 1)) :
    (trRight A)ᵀ = trRight Aᵀ := by
  ext σ τ; simp [trRight]

lemma projExactBlock_three_transpose {n : ℕ} (A : BlockOp n 3) :
    (projExactBlock 3 A)ᵀ = projExactBlock 3 Aᵀ := by
  simp only [projExactBlock, stripLeft, stripRight, Matrix.transpose_sub, Matrix.transpose_smul,
    liftBlock_transpose, trLeft_transpose, trRight_transpose]

lemma hTraceless_block2_transpose (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    (mat2ToBlock2 (hTraceless n lam))ᵀ = mat2ToBlock2 (hTraceless n lam) := by
  have hsym := su2_invariant2_symmetric n (hTraceless n lam) (hTraceless_su2_inv n lam)
  ext σ τ
  have h := congrFun (congrFun hsym (σ 0, σ 1)) (τ 0, τ 1)
  simpa [mat2ToBlock2] using h

lemma F_sum_one_transpose (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    (F_sum n lam 1)ᵀ = F_sum n lam 1 := by
  have hh := hTraceless_block2_transpose n lam
  have hd : (deltaK n lam 1)ᵀ = -deltaK n lam 1 := by
    change (comm (liftBlock (m := 3) 0 (by omega) (mat2ToBlock2 (hTraceless n lam)))
                 (liftBlock (m := 3) 1 (by omega) (mat2ToBlock2 (hTraceless n lam))))ᵀ =
           -comm (liftBlock (m := 3) 0 (by omega) (mat2ToBlock2 (hTraceless n lam)))
                 (liftBlock (m := 3) 1 (by omega) (mat2ToBlock2 (hTraceless n lam)))
    rw [comm_transpose, liftBlock_transpose, liftBlock_transpose, hh]
  have hF1 : F_sum n lam 1 = F_term n lam 1 0 (by omega) + F_term n lam 1 1 (by omega) := by
    simp [F_sum, Fin.sum_univ_two]
  rw [hF1]
  simp only [F_term, Matrix.transpose_add, comm_transpose, hd, liftBlock_transpose, hh]
  have hneg : ∀ (A B : BlockOp n 3), -comm (-A) B = comm A B := by
    intro A B; simp only [comm, neg_mul, mul_neg]; abel
  rw [hneg, hneg]

/-- **The 9-Step `k = 3` Closure**: if there exists `q : ℤ → BlockOp n 2` traceless at both ends
with `opL (q (i + 1)) - opR (q i) = projExactBlock 3 (F_sum 1)` for all `i : ℤ`, then
`InFiveFamilies n lam`! -/
theorem range3_eq_implies_inFiveFamilies {n : ℕ} (hn : 1 ≤ n) (lam : Fin (n + 1) → ℝ)
    (hnc : NonconstantSpec lam) (q : ℤ → BlockOp n 2)
    (hq_tr : ∀ i : ℤ, IsTracelessBlock 2 (q i))
    (hq_eq : ∀ i : ℤ, opL n lam (q (i + 1)) - opR n lam (q i) =
      projExactBlock 3 (F_sum n lam 1)) :
    InFiveFamilies n lam := by
  set h0 := mat2ToBlock2 (hTraceless n lam)
  -- Step 1–5: Prove `comm (diagGen 2 G) (q i) = 0` for `G ∈ {SzMat n, SpMat n, SmMat n}`
  have hcomm_G : ∀ G : Mat1 n, comm (diagGen 2 G) h0 = 0 → ∀ i : ℤ, comm (diagGen 2 G) (q i) = 0 := by
    intro G hG
    let X : ℤ → BlockOp n 2 := fun i => comm (diagGen 2 G) (q i)
    have hX_tr : ∀ i : ℤ, IsTracelessBlock 2 (X i) := fun i =>
      ⟨by rw [trLeft_comm_diagGen, (hq_tr i).1]; simp [comm],
       by rw [trRight_comm_diagGen, (hq_tr i).2]; simp [comm]⟩
    have hX_eq : ∀ i : ℤ, opR n lam (X i) = opL n lam (X (i + 1)) := by
      intro i
      have h1 := congrArg (comm (diagGen 3 G)) (hq_eq i)
      have hsub : comm (diagGen 3 G) (opL n lam (q (i + 1)) - opR n lam (q i)) =
          comm (diagGen 3 G) (opL n lam (q (i + 1))) - comm (diagGen 3 G) (opR n lam (q i)) := by
        simp only [comm, mul_sub, sub_mul]; abel
      rw [hsub, diagGen_three_comm_opL lam G hG, diagGen_three_comm_opR lam G hG,
          ← projExactBlock_three_comm_diagGen, comm_diagGen_three_F_sum_one n lam G hG,
          projExactBlock_zero] at h1
      exact (sub_eq_zero.mp h1).symm
    rcases top_block_rigidity_int hn lam hnc 0 X hX_tr hX_eq with ⟨b, hb⟩
    have htr0 : (h0 * X 0).trace = 0 := by
      have hcomm0 : h0 * diagGen 2 G = diagGen 2 G * h0 := (sub_eq_zero.mp hG).symm
      change (h0 * (diagGen 2 G * q 0 - q 0 * diagGen 2 G)).trace = 0
      rw [mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, hcomm0, Matrix.mul_assoc,
          Matrix.trace_mul_comm (diagGen 2 G) (h0 * q 0), Matrix.mul_assoc, sub_self]
    rw [hb 0, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at htr0
    have hb0 : b = 0 := (mul_eq_zero.mp htr0).resolve_right (trace_hTraceless_sq_ne_zero n lam hnc)
    intro i; change X i = 0; rw [hb i, hb0, zero_smul]
  have hsu2 := hTraceless_su2_inv n lam
  have hflip0 : ∀ (X Y : Mat2 n), comm X Y = 0 → comm Y X = 0 := fun X Y h => by
    rw [comm_flip, h, neg_zero]
  have hq_su2 : ∀ i : ℤ, IsSU2Invariant2 n (block2ToMat2 (q i)) := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · have h := hcomm_G (SxMat n) (comm_diagGen_two_hTraceless n lam (SxMat n) (hflip0 _ _ hsu2.1)) i
      rw [diagGen_two_eq, ← mat2ToBlock2_block2ToMat2 (q i), ← mat2ToBlock2_comm] at h
      have h' : comm (S2x n) (block2ToMat2 (q i)) = 0 := by
        have := congrArg block2ToMat2 h; simpa [S2x, block2ToMat2_mat2ToBlock2, show block2ToMat2 (0 : BlockOp n 2) = 0 from rfl] using this
      exact hflip0 _ _ h'
    · have h := hcomm_G (SyMat n) (comm_diagGen_two_hTraceless n lam (SyMat n) (hflip0 _ _ hsu2.2.1)) i
      rw [diagGen_two_eq, ← mat2ToBlock2_block2ToMat2 (q i), ← mat2ToBlock2_comm] at h
      have h' : comm (S2y n) (block2ToMat2 (q i)) = 0 := by
        have := congrArg block2ToMat2 h; simpa [S2y, block2ToMat2_mat2ToBlock2, show block2ToMat2 (0 : BlockOp n 2) = 0 from rfl] using this
      exact hflip0 _ _ h'
    · have h := hcomm_G (SzMat n) (comm_diagGen_two_hTraceless n lam (SzMat n) (hflip0 _ _ hsu2.2.2)) i
      rw [diagGen_two_eq, ← mat2ToBlock2_block2ToMat2 (q i), ← mat2ToBlock2_comm] at h
      have h' : comm (S2z n) (block2ToMat2 (q i)) = 0 := by
        have := congrArg block2ToMat2 h; simpa [S2z, block2ToMat2_mat2ToBlock2, show block2ToMat2 (0 : BlockOp n 2) = 0 from rfl] using this
      exact hflip0 _ _ h' 
  -- Step 6: `(q i)ᵀ = q i` by `su2_invariant2_symmetric`!
  have hq_sym : ∀ i : ℤ, (q i)ᵀ = q i := by
    intro i
    have hsym := su2_invariant2_symmetric n (block2ToMat2 (q i)) (hq_su2 i)
    rw [← mat2ToBlock2_block2ToMat2 (q i)]
    ext σ τ
    have h := congrFun (congrFun hsym (σ 0, σ 1)) (τ 0, τ 1)
    simpa [mat2ToBlock2] using h
  -- Step 7: Take transpose of `opL (q 1) - opR (q 0) = projExactBlock 3 (F_sum 1)`!
  have hP0 : projExactBlock 3 (F_sum n lam 1) = 0 := by
    have h0' := hq_eq 0
    have hT := congrArg Matrix.transpose h0'
    rw [Matrix.transpose_sub, projExactBlock_three_transpose, F_sum_one_transpose] at hT
    have hopLT : (opL n lam (q 1))ᵀ = -opL n lam (q 1) := by
      simp only [opL, comm_transpose, liftBlock_transpose, hTraceless_block2_transpose, hq_sym]
    have hopRT : (opR n lam (q 0))ᵀ = -opR n lam (q 0) := by
      simp only [opR, comm_transpose, liftBlock_transpose, hTraceless_block2_transpose, hq_sym]
    rw [zero_add] at h0' hT
    rw [hopLT, hopRT] at hT
    have hneg : -(opL n lam (q 1) - opR n lam (q 0)) = projExactBlock 3 (F_sum n lam 1) := by
      calc -(opL n lam (q 1) - opR n lam (q 0)) = -opL n lam (q 1) - -opR n lam (q 0) := by abel
        _ = projExactBlock 3 (F_sum n lam 1) := hT
    rw [h0'] at hneg
    have h2 : (2 : ℂ) • projExactBlock 3 (F_sum n lam 1) = 0 := by
      rw [two_smul]
      calc projExactBlock 3 (F_sum n lam 1) + projExactBlock 3 (F_sum n lam 1)
          = -projExactBlock 3 (F_sum n lam 1) + projExactBlock 3 (F_sum n lam 1) := by conv_lhs => arg 1; rw [← hneg]
        _ = 0 := by abel
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Step 8–9: Unpack `projExactBlock 3 (F_sum 1) = 0` → `reshetikhinD_split_implies_physicalRC` → `theorem1_physical`!
  set c : ℂ := (((n + 1 : ℕ) : ℂ))⁻¹
  set A : BlockOp n 2 := c • trLeft (stripRight (F_sum n lam 1))
  set B : BlockOp n 2 := c • trRight (F_sum n lam 1)
  have hF_split : F_sum n lam 1 =
      liftBlock (m := 3) 1 (by omega) A + liftBlock (m := 3) 0 (by omega) B := by
    have hdecomp : F_sum n lam 1 = projExactBlock 3 (F_sum n lam 1) +
        liftBlock (m := 3) 1 (by omega) A + liftBlock (m := 3) 0 (by omega) B := by
      change F_sum n lam 1 = stripLeft (stripRight (F_sum n lam 1)) +
        liftBlock (m := 3) 1 (by omega) A + liftBlock (m := 3) 0 (by omega) B
      simp only [stripLeft, stripRight, A, B, c, liftBlock_smul]; abel
    rw [hdecomp, hP0, zero_add]
  -- Translate to `Site3 n` via `equiv3`: `F_sum n lam 1` = `reshetikhinD (embed12 h) (embed23 h)`.
  set h : Mat2 n := ∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j
  have hRC_split : reshetikhinD (embed12 n h) (embed23 n h) =
      embed12 n (block2ToMat2 B) + embed23 n (block2ToMat2 A) := by
    -- First show `reshetikhinD (embed12 h) (embed23 h) = reshetikhinD (embed12 (hTraceless)) (embed23 (hTraceless))`
    have hD_tr : reshetikhinD (embed12 n h) (embed23 n h) =
        reshetikhinD (embed12 n (hTraceless n lam)) (embed23 n (hTraceless n lam)) := by
      set s : ℂ := h.trace / ((n + 1 : ℂ) ^ 2)
      have he12 : embed12 n (hTraceless n lam) = embed12 n h - s • (1 : Matrix (Site3 n) (Site3 n) ℂ) := by
        ext ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
        simp only [hTraceless, embed12, h, s, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, smul_eq_mul, Prod.mk.injEq]
        by_cases h3 : a3 = b3
        · by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h3, h1, h2]
        · simp [h3]
      have he23 : embed23 n (hTraceless n lam) = embed23 n h - s • (1 : Matrix (Site3 n) (Site3 n) ℂ) := by
        ext ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
        simp only [hTraceless, embed23, h, s, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, smul_eq_mul, Prod.mk.injEq]
        by_cases h1 : a1 = b1
        · by_cases h2 : a2 = b2 <;> by_cases h3 : a3 = b3 <;> simp [h1, h2, h3]
        · simp [h1]
      rw [he12, he23]
      simp only [reshetikhinD, comm, sub_mul, mul_sub, add_mul, mul_add,
        Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
      noncomm_ring
    rw [hD_tr]
    -- Now compare entrywise via `equiv3 : Site3 n ≃ BlockState n 3`!
    let equiv3 : Site3 n ≃ BlockState n 3 :=
      { toFun := fun p => Fin.cons p.1 (Fin.cons p.2.1 (fun _ => p.2.2))
        invFun := fun f => (f 0, f 1, f 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun f => by funext j; fin_cases j <;> rfl }
    have hlift0 : ∀ (M : Mat2 n) (p q : Site3 n),
        (liftBlock (m := 3) 0 (by omega) (mat2ToBlock2 M)) (equiv3 p) (equiv3 q) = embed12 n M p q := by
      intro M ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩
      simp only [liftBlock, mat2ToBlock2, embed12, equiv3, Matrix.of_apply, Equiv.coe_fn_mk]
      have hiff : (∀ j : Fin 3, ¬(0 ≤ j.val ∧ j.val < 0 + 2) →
          (Fin.cons p1 (Fin.cons p2 (fun _ : Fin 1 => p3)) : BlockState n 3) j =
          (Fin.cons q1 (Fin.cons q2 (fun _ : Fin 1 => q3)) : BlockState n 3) j) ↔ p3 = q3 := by
        constructor
        · intro hh; exact hh 2 (by simp)
        · intro hp j hj; fin_cases j <;> simp at hj <;> exact hp
      by_cases hp : p3 = q3
      · rw [if_pos (hiff.mpr hp), if_pos hp]; rfl
      · rw [if_neg (mt hiff.mp hp), if_neg hp]
    have hlift1 : ∀ (M : Mat2 n) (p q : Site3 n),
        (liftBlock (m := 3) 1 (by omega) (mat2ToBlock2 M)) (equiv3 p) (equiv3 q) = embed23 n M p q := by
      intro M ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩
      simp only [liftBlock, mat2ToBlock2, embed23, equiv3, Matrix.of_apply, Equiv.coe_fn_mk]
      have hiff : (∀ j : Fin 3, ¬(1 ≤ j.val ∧ j.val < 1 + 2) →
          (Fin.cons p1 (Fin.cons p2 (fun _ : Fin 1 => p3)) : BlockState n 3) j =
          (Fin.cons q1 (Fin.cons q2 (fun _ : Fin 1 => q3)) : BlockState n 3) j) ↔ p1 = q1 := by
        constructor
        · intro hh; exact hh 0 (by simp)
        · intro hp j hj; fin_cases j <;> simp at hj <;> exact hp
      by_cases hp : p1 = q1
      · rw [if_pos (hiff.mpr hp), if_pos hp]; rfl
      · rw [if_neg (mt hiff.mp hp), if_neg hp]
    have hmul : ∀ (P Q : BlockOp n 3) (P' Q' : Matrix (Site3 n) (Site3 n) ℂ),
        (∀ p q, P (equiv3 p) (equiv3 q) = P' p q) →
        (∀ p q, Q (equiv3 p) (equiv3 q) = Q' p q) →
        ∀ p q, (P * Q) (equiv3 p) (equiv3 q) = (P' * Q') p q := by
      intro P Q P' Q' hP hQ p q
      simp only [Matrix.mul_apply]; rw [← equiv3.sum_comp]
      apply Finset.sum_congr rfl; intro x _; rw [hP, hQ]
    have hcomm3 : ∀ (P Q : BlockOp n 3) (P' Q' : Matrix (Site3 n) (Site3 n) ℂ),
        (∀ p q, P (equiv3 p) (equiv3 q) = P' p q) →
        (∀ p q, Q (equiv3 p) (equiv3 q) = Q' p q) →
        ∀ p q, comm P Q (equiv3 p) (equiv3 q) = comm P' Q' p q := by
      intro P Q P' Q' hP hQ p q
      simp only [comm, Matrix.sub_apply, hmul _ _ _ _ hP hQ, hmul _ _ _ _ hQ hP]
    have hadd3 : ∀ (P Q : BlockOp n 3) (P' Q' : Matrix (Site3 n) (Site3 n) ℂ),
        (∀ p q, P (equiv3 p) (equiv3 q) = P' p q) →
        (∀ p q, Q (equiv3 p) (equiv3 q) = Q' p q) →
        ∀ p q, (P + Q) (equiv3 p) (equiv3 q) = (P' + Q') p q := by
      intro P Q P' Q' hP hQ p q; simp only [Matrix.add_apply, hP, hQ]
    have hF_eq : ∀ p q, F_sum n lam 1 (equiv3 p) (equiv3 q) =
        (reshetikhinD (embed12 n (hTraceless n lam)) (embed23 n (hTraceless n lam))) p q := by
      intro p q
      have h0' := hlift0 (hTraceless n lam)
      have h1' := hlift1 (hTraceless n lam)
      have hd' := hcomm3 _ _ _ _ h0' h1'
      have hF' := hadd3 _ _ _ _ (hcomm3 _ _ _ _ hd' h0') (hcomm3 _ _ _ _ hd' h1') p q
      have hF1 : F_sum n lam 1 = F_term n lam 1 0 (by omega) + F_term n lam 1 1 (by omega) := by
        simp [F_sum, Fin.sum_univ_two]
      have hD_alg : comm (comm (embed12 n (hTraceless n lam)) (embed23 n (hTraceless n lam)))
            (embed12 n (hTraceless n lam)) +
          comm (comm (embed12 n (hTraceless n lam)) (embed23 n (hTraceless n lam)))
            (embed23 n (hTraceless n lam)) =
          reshetikhinD (embed12 n (hTraceless n lam)) (embed23 n (hTraceless n lam)) := by
        simp only [reshetikhinD, comm, add_mul, mul_add]; noncomm_ring
      rw [hF1]; exact hF'.trans (by rw [hD_alg])
    ext p q
    have h := congrFun (congrFun hF_split (equiv3 p)) (equiv3 q)
    rw [hF_eq p q, ← mat2ToBlock2_block2ToMat2 A, ← mat2ToBlock2_block2ToMat2 B] at h
    rw [hadd3 _ _ _ _ (hlift1 (block2ToMat2 A)) (hlift0 (block2ToMat2 B)) p q] at h
    simp only [Matrix.add_apply] at h ⊢
    linear_combination h
  have hRC := reshetikhinD_split_implies_physicalRC n lam _ _ hRC_split
  exact (theorem1_physical n hn lam hnc).mp hRC


/-! ### Section 5: Unconditional Physical Corollary 2 on Periodic Rings (`3 ≤ k ≤ N/2 - 1`) -/

/-- Variant of `projExactBlock_extractRing_sum` that does not require `IsTracelessBlock` on the
summands: it directly extracts `projExactBlock r (Φ i r)` whenever `2 * r ≤ N` and `2 ≤ r`. -/
lemma projExactBlock_extractRing_sum_general {n N r : ℕ} [NeZero N] (hN : 2 * r ≤ N) (hr : 2 ≤ r)
    (Φ : ZMod N → (m : ℕ) → BlockOp n m) (i : ZMod N) :
    projExactBlock r (extractRing (n := n) (N := N) i r (by omega)
      (∑ m ∈ Finset.Icc 1 r, ∑ j : ZMod N, embedRing j (Φ j m))) =
    projExactBlock r (Φ i r) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rw [extractRing_sum, projExactBlock_sum, Finset.sum_eq_single (k + 2)]
  · rw [extractRing_sum, projExactBlock_sum, Finset.sum_eq_single i]
    · rw [extractRing_embedRing_self]
    · intro j _ hji
      by_cases hL : ∃ a : Fin (k + 2), i = j + (a.val : ZMod N)
      · by_cases hR : ∃ b : Fin (k + 2), i + ((k + 1 : ℕ) : ZMod N) = j + (b.val : ZMod N)
        · rcases hL with ⟨a, ha⟩; rcases hR with ⟨b, hb⟩
          exfalso
          have hba : ((b.val : ZMod N)) = ((a.val + (k + 1) : ℕ) : ZMod N) := by
            rw [ha] at hb; push_cast at hb ⊢; linear_combination hb.symm
          have hmod := (ZMod.natCast_eq_natCast_iff' b.val (a.val + (k + 1)) N).mp hba
          rw [Nat.mod_eq_of_lt (by omega : b.val < N),
              Nat.mod_eq_of_lt (by omega : a.val + (k + 1) < N)] at hmod
          have ha0 : a.val = 0 := by omega
          apply hji; rw [ha, ha0]; simp
        · push_neg at hR
          exact projExactBlock_extractRing_embedRing_right_miss (by omega) i j _ hR
      · push_neg at hL
        exact projExactBlock_extractRing_embedRing_left_miss (by omega) i j _ hL
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro m hm hne
    have hmlt : m < k + 2 := by rw [Finset.mem_Icc] at hm; omega
    rw [extractRing_sum, projExactBlock_sum]
    apply Finset.sum_eq_zero; intro j _
    by_cases hL : ∃ a : Fin m, i = j + (a.val : ZMod N)
    · by_cases hR : ∃ b : Fin m, i + ((k + 1 : ℕ) : ZMod N) = j + (b.val : ZMod N)
      · rcases hL with ⟨a, ha⟩; rcases hR with ⟨b, hb⟩
        exfalso
        have hba : ((b.val : ZMod N)) = ((a.val + (k + 1) : ℕ) : ZMod N) := by
          rw [ha] at hb; push_cast at hb ⊢; linear_combination hb.symm
        have hmod := (ZMod.natCast_eq_natCast_iff' b.val (a.val + (k + 1)) N).mp hba
        rw [Nat.mod_eq_of_lt (by omega : b.val < N),
            Nat.mod_eq_of_lt (by omega : a.val + (k + 1) < N)] at hmod
        omega
      · push_neg at hR
        exact projExactBlock_extractRing_embedRing_right_miss (by omega) i j _ hR
    · push_neg at hL
      exact projExactBlock_extractRing_embedRing_left_miss (by omega) i j _ hL
  · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hmem

/-- Commutator of `ringHam (hTraceless n lam)` with a single `(r' + 1)`-site block `embedRing j A`
(`r' + 3 ≤ N`): splits into left boundary `embedRing (j - 1) (opL A)`,
right boundary `embedRing j (-opR A)`, and internal bonds `embedRing j (∑ l, [h₀^{(l)}, A])`. -/
lemma comm_ringHam_embedRing {n N r' : ℕ} [NeZero N] (hN : r' + 3 ≤ N)
    (lam : Fin (n + 1) → ℝ) (j : ZMod N) (A : BlockOp n (r' + 1)) :
    comm (ringHam n N (hTraceless n lam)) (embedRing j A) =
    embedRing (j - 1) (opL n lam A) +
    embedRing j (-opR n lam A) +
    embedRing j (∑ l : Fin r',
      comm (liftBlock (m := r' + 1) l.val (by omega) (mat2ToBlock2 (hTraceless n lam))) A) := by
  classical
  set h0 := mat2ToBlock2 (hTraceless n lam)
  have hHam : ringHam n N (hTraceless n lam) = ∑ s : ZMod N, embedRing s h0 := by
    simp only [ringHam]
    apply Finset.sum_congr rfl; intro s _
    exact (embedRing_mat2ToBlock2 s (hTraceless n lam)).symm
  rw [hHam]
  have hcomm_sum : ∀ (S : Finset (ZMod N)) (f : ZMod N → RingOp n N) (B : RingOp n N),
      comm (∑ s ∈ S, f s) B = ∑ s ∈ S, comm (f s) B := by
    intro S f B; simp only [comm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hcomm_sum]
  let act : Finset (ZMod N) := Finset.univ.image (fun t : Fin (r' + 2) => (j - 1) + (t.val : ZMod N))
  have hinj : Function.Injective (fun t : Fin (r' + 2) => (j - 1) + (t.val : ZMod N)) := by
    intro t₁ t₂ h
    have h1 : (t₁.val : ZMod N) = (t₂.val : ZMod N) := add_left_cancel h
    have h2 := (ZMod.natCast_eq_natCast_iff' t₁.val t₂.val N).mp h1
    rw [Nat.mod_eq_of_lt (by omega : t₁.val < N), Nat.mod_eq_of_lt (by omega : t₂.val < N)] at h2
    exact Fin.ext h2
  rw [← Finset.sum_subset (Finset.subset_univ act)]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ, Fin.val_last, Fin.val_castSucc]
    have hleft : comm (embedRing (j - 1) h0) (embedRing j A) = embedRing (j - 1) (opL n lam A) := by
      have hA : embedRing j A = embedRing (j - 1) (liftBlock (m := r' + 2) 1 (by omega) A) := by
        rw [embedRing_liftBlock (by omega) (j - 1) 1 (by omega) A]
        have : j - 1 + ((1 : ℕ) : ZMod N) = j := by push_cast; ring
        rw [this]
      have hB : embedRing (j - 1) h0 = embedRing (j - 1) (liftBlock (m := r' + 2) 0 (by omega) h0) := by
        rw [embedRing_liftBlock (by omega) (j - 1) 0 (by omega) h0]; simp
      rw [hB, hA, ← embedRing_comm (by omega)]; rfl
    have hright : comm (embedRing ((j - 1) + ((r' + 1 : ℕ) : ZMod N)) h0) (embedRing j A) =
        embedRing j (-opR n lam A) := by
      have hs : (j - 1) + ((r' + 1 : ℕ) : ZMod N) = j + (r' : ZMod N) := by push_cast; ring
      rw [hs]
      have hA : embedRing j A = embedRing j (liftBlock (m := r' + 2) 0 (by omega) A) := by
        rw [embedRing_liftBlock (by omega) j 0 (by omega) A]; simp
      have hB : embedRing (j + (r' : ZMod N)) h0 = embedRing j (liftBlock (m := r' + 2) r' (by omega) h0) := by
        rw [embedRing_liftBlock (by omega) j r' (by omega) h0]
      rw [hB, hA, ← embedRing_comm (by omega), comm_flip]; rfl
    have hint : (∑ l : Fin r', comm (embedRing ((j - 1) + ((l.val + 1 : ℕ) : ZMod N)) h0) (embedRing j A)) =
        embedRing j (∑ l : Fin r', comm (liftBlock (m := r' + 1) l.val (by omega) h0) A) := by
      rw [embedRing_sum]
      apply Finset.sum_congr rfl; intro l _
      have hs : (j - 1) + ((l.val + 1 : ℕ) : ZMod N) = j + (l.val : ZMod N) := by push_cast; ring
      rw [hs]
      have hB : embedRing (j + (l.val : ZMod N)) h0 = embedRing j (liftBlock (m := r' + 1) l.val (by omega) h0) := by
        rw [embedRing_liftBlock (by omega) j l.val (by omega) h0]
      rw [hB, ← embedRing_comm (by omega)]
    rw [hleft, hright, hint]; abel
  · intro s _ hs
    apply embedRing_comm_disjoint s j
    intro a b hab
    apply hs
    rw [Finset.mem_image]
    refine ⟨⟨b.val + 1 - a.val, by omega⟩, Finset.mem_univ _, ?_⟩
    have ha : a.val ≤ b.val + 1 := by omega
    have hcast : ((b.val + 1 - a.val : ℕ) : ZMod N) = (b.val : ZMod N) + 1 - (a.val : ZMod N) := by
      have := Nat.cast_sub ha (R := ZMod N); push_cast at this ⊢; exact this
    rw [hcast]
    linear_combination -hab

/-- Helper: `comm (ringHam n N h) Q = comm (ringHam n N (hTraceless n lam)) Q`. -/
lemma comm_ringHam_eq_hTraceless (n N : ℕ) [NeZero N] (lam : Fin (n + 1) → ℝ) (Q : RingOp n N) :
    comm (ringHam n N (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j)) Q =
    comm (ringHam n N (hTraceless n lam)) Q := by
  set h := ∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j
  set c := h.trace / ((n + 1 : ℂ) ^ 2)
  have hHam : ringHam n N (hTraceless n lam) = ringHam n N h - ((N : ℂ) * c) • (1 : RingOp n N) := by
    dsimp only [hTraceless, ringHam]
    have h1 : ∀ i : ZMod N, embedBond n N i (h - c • (1 : Mat2 n)) =
        embedBond n N i h - c • (1 : RingOp n N) := by
      intro i; ext σ τ
      simp only [embedBond, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hσ : σ = τ
      · subst hσ; simp
      · rw [if_neg hσ, mul_zero, sub_zero]
        by_cases hall : ∀ j : ZMod N, j ≠ i → j ≠ i + 1 → σ j = τ j
        · rw [if_pos hall, if_pos hall]
          have hne : (σ i, σ (i + 1)) ≠ (τ i, τ (i + 1)) := by
            intro heq; apply hσ; funext j
            by_cases h1 : j = i
            · subst h1; exact congr_arg Prod.fst heq
            · by_cases h2 : j = i + 1
              · subst h2; exact congr_arg Prod.snd heq
              · exact hall j h1 h2
          simp [hne]
        · rw [if_neg hall, if_neg hall]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [hHam]
  simp only [comm, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]; abel

/-- **Unconditional Physical Necessity on Periodic Rings (Closes `E02-Htest` on `ZMod N`)**:
For any spin `n ≥ 1`, nonconstant real `SU(2)`-invariant `lam`, and periodic ring of length `N`:
if there exists ANY exact-range `k`-local conserved charge `Q = ∑_{r=1}^k ∑_{j : ZMod N} embedRing j (q j r)`
(allowing arbitrary site-dependent coefficients `q j r`, with `IsTracelessBlock r (q j r)` and
`∃ j₀, q j₀ k ≠ 0`) with `3 ≤ k` and `2 * (k + 1) ≤ N` (i.e. `3 ≤ k ≤ N / 2 - 1`),
then `InFiveFamilies n lam`! -/
theorem ring_conserved_charge_implies_inFiveFamilies (n N k : ℕ) [NeZero N]
    (hn : 1 ≤ n) (hk : 3 ≤ k) (hN : 2 * (k + 1) ≤ N)
    (lam : Fin (n + 1) → ℝ) (hnc : NonconstantSpec lam)
    (q : ZMod N → (r : ℕ) → BlockOp n r)
    (hq_tr : ∀ j r, IsTracelessBlock r (q j r))
    (hq_top : ∃ j₀ : ZMod N, q j₀ k ≠ 0)
    (hcomm : comm (ringHam n N (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j))
                  (∑ r ∈ Finset.Icc 1 k, ∑ j : ZMod N, embedRing j (q j r)) = 0) :
    InFiveFamilies n lam := by
  rw [comm_ringHam_eq_hTraceless] at hcomm
  -- Write `k = m + 2` with `1 ≤ m`
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  -- Expand `comm (ringHam h0) Q` into exact-range sums `∑ r ∈ Icc 1 (m + 3), ∑ j, embedRing j (Φ j r)`:
  let q_pad : ZMod N → (r : ℕ) → BlockOp n r := fun j r => if r ≤ m + 2 then q j r else 0
  let Φ : ZMod N → (r : ℕ) → BlockOp n r := fun j r =>
    match r with
    | 0 => 0
    | 1 => 0
    | r' + 2 =>
      (if r' + 1 ≤ m + 2 then opL n lam (q_pad (j + 1) (r' + 1)) - opR n lam (q_pad j (r' + 1)) else 0) +
      (if r' + 2 ≤ m + 2 then ∑ l : Fin (r' + 1), comm (liftBlock (m := r' + 2) l.val (by omega) (mat2ToBlock2 (hTraceless n lam))) (q_pad j (r' + 2)) else 0)
  have hQ_comm_eq : comm (ringHam n N (hTraceless n lam))
      (∑ r ∈ Finset.Icc 1 (m + 2), ∑ j : ZMod N, embedRing j (q j r)) =
      ∑ r ∈ Finset.Icc 1 (m + 3), ∑ j : ZMod N, embedRing j (Φ j r) := by
    have hcomm_sum : ∀ {ι : Type} (S : Finset ι) (f : ι → RingOp n N),
        comm (ringHam n N (hTraceless n lam)) (∑ x ∈ S, f x) =
        ∑ x ∈ S, comm (ringHam n N (hTraceless n lam)) (f x) := by
      intro ι S f; simp only [comm, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
    -- Reindex `r ∈ Icc 1 (m + 2)` to `r' : Fin (m + 2)` with `r = r'.val + 1`:
    have hIcc_fin : (∑ r ∈ Finset.Icc 1 (m + 2), ∑ j : ZMod N, embedRing j (q j r)) =
        ∑ r' : Fin (m + 2), ∑ j : ZMod N, embedRing j (q j (r'.val + 1)) := by
      symm
      refine Finset.sum_bij (fun (r' : Fin (m + 2)) _ => r'.val + 1) ?_ ?_ ?_ ?_
      · intro r' _; have := r'.isLt; rw [Finset.mem_Icc]; omega
      · intro r₁ _ r₂ _ h; exact Fin.ext (by omega)
      · intro r hr; rw [Finset.mem_Icc] at hr; exact ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro r' _; rfl
    rw [hIcc_fin, hcomm_sum]
    have hinner : ∀ r' : Fin (m + 2),
        comm (ringHam n N (hTraceless n lam)) (∑ j : ZMod N, embedRing j (q j (r'.val + 1))) =
        (∑ j : ZMod N, embedRing j (opL n lam (q (j + 1) (r'.val + 1)) - opR n lam (q j (r'.val + 1)))) +
        (∑ j : ZMod N, embedRing j (∑ l : Fin r'.val,
          comm (liftBlock (m := r'.val + 1) l.val (by omega) (mat2ToBlock2 (hTraceless n lam))) (q j (r'.val + 1)))) := by
      intro r'
      rw [hcomm_sum]
      have hterm : ∀ j : ZMod N, comm (ringHam n N (hTraceless n lam)) (embedRing j (q j (r'.val + 1))) =
          embedRing (j - 1) (opL n lam (q j (r'.val + 1))) +
          embedRing j (-opR n lam (q j (r'.val + 1))) +
          embedRing j (∑ l : Fin r'.val,
            comm (liftBlock (m := r'.val + 1) l.val (by omega) (mat2ToBlock2 (hTraceless n lam))) (q j (r'.val + 1))) :=
        fun j => comm_ringHam_embedRing (by omega) lam j (q j (r'.val + 1))
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      have hshift : (∑ j : ZMod N, embedRing (j - 1) (opL n lam (q j (r'.val + 1)))) =
          ∑ j : ZMod N, embedRing j (opL n lam (q (j + 1) (r'.val + 1))) := by
        rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))]
        apply Finset.sum_congr rfl; intro j _; simp
      rw [hshift, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [← embedRing_add, sub_eq_add_neg]
    rw [Finset.sum_congr rfl (fun r' _ => hinner r'), Finset.sum_add_distrib]
    have hS1 : (∑ r' : Fin (m + 2), ∑ j : ZMod N,
        embedRing j (opL n lam (q (j + 1) (r'.val + 1)) - opR n lam (q j (r'.val + 1)))) =
      ∑ r ∈ Finset.Icc 1 (m + 3), ∑ j : ZMod N, embedRing j ((
        match r with
        | 0 => 0
        | 1 => 0
        | r' + 2 => if r' + 1 ≤ m + 2 then opL n lam (q_pad (j + 1) (r' + 1)) - opR n lam (q_pad j (r' + 1)) else 0) : BlockOp n r) := by
      have hsplit : Finset.Icc 1 (m + 3) = insert 1 (Finset.Icc 2 (m + 3)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [embedRing_zero, Finset.sum_const_zero, zero_add]
      refine Finset.sum_bij (fun (r' : Fin (m + 2)) _ => r'.val + 2) ?_ ?_ ?_ ?_
      · intro r' _; have := r'.isLt; rw [Finset.mem_Icc]; omega
      · intro r₁ _ r₂ _ h; exact Fin.ext (by omega)
      · intro r hr; rw [Finset.mem_Icc] at hr; exact ⟨⟨r - 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro r' _
        apply Finset.sum_congr rfl; intro j _
        simp only [q_pad, show r'.val + 1 ≤ m + 2 by omega, ite_true]
    have hS2 : (∑ r' : Fin (m + 2), ∑ j : ZMod N, embedRing j (∑ l : Fin r'.val,
        comm (liftBlock (m := r'.val + 1) l.val (by omega) (mat2ToBlock2 (hTraceless n lam))) (q j (r'.val + 1)))) =
      ∑ r ∈ Finset.Icc 1 (m + 3), ∑ j : ZMod N, embedRing j ((
        match r with
        | 0 => 0
        | 1 => 0
        | r' + 2 => if r' + 2 ≤ m + 2 then ∑ l : Fin (r' + 1), comm (liftBlock (m := r' + 2) l.val (by omega) (mat2ToBlock2 (hTraceless n lam))) (q_pad j (r' + 2)) else 0) : BlockOp n r) := by
      have hsplit : Finset.Icc 1 (m + 3) = insert (m + 3) (Finset.Icc 1 (m + 2)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have htop0 : (∑ j : ZMod N, embedRing j (
          if m + 1 + 2 ≤ m + 2 then ∑ l : Fin (m + 1 + 1), comm (liftBlock (m := m + 1 + 2) l.val (by omega) (mat2ToBlock2 (hTraceless n lam))) (q_pad j (m + 1 + 2)) else 0)) = 0 := by
        simp [embedRing_zero]
      rw [htop0, zero_add]
      refine Finset.sum_bij (fun (r' : Fin (m + 2)) _ => r'.val + 1) ?_ ?_ ?_ ?_
      · intro r' _; have := r'.isLt; rw [Finset.mem_Icc]; omega
      · intro r₁ _ r₂ _ h; exact Fin.ext (by omega)
      · intro r hr; rw [Finset.mem_Icc] at hr; exact ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro r' _
        rcases r' with ⟨rv, hrv⟩
        cases rv with
        | zero => simp [embedRing_zero]
        | succ r'' =>
          apply Finset.sum_congr rfl; intro j _
          simp only [q_pad, show r'' + 2 ≤ m + 2 by omega, ite_true]
    rw [hS1, hS2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← embedRing_add]
    cases r with
    | zero => simp [Φ]
    | succ r1 =>
      cases r1 with
      | zero => simp [Φ]
      | succ r' => rfl
  rw [hQ_comm_eq] at hcomm
  -- Step 1: Extract range `m + 3` via `projExactBlock_extractRing_sum_general`!
  have htop_eq : ∀ j : ZMod N, opR n lam (q j (m + 2)) = opL n lam (q (j + 1) (m + 2)) := by
    intro j
    have h0 := congrArg (fun M => projExactBlock (m + 3) (extractRing (n := n) (N := N) j (m + 3) (by omega) M)) hcomm
    rw [projExactBlock_extractRing_sum_general hN (by omega) Φ j, extractRing_zero, projExactBlock_zero] at h0
    have hΦtop : Φ j (m + 3) = opL n lam (q (j + 1) (m + 2)) - opR n lam (q j (m + 2)) := by
      simp only [Φ, q_pad, show m + 1 + 1 ≤ m + 2 by omega, show ¬(m + 1 + 2 ≤ m + 2) by omega,
        ite_true, ite_false, add_zero]
    rw [hΦtop] at h0
    have htr_top : IsTracelessBlock (m + 3) (opL n lam (q (j + 1) (m + 2)) - opR n lam (q j (m + 2))) :=
      ⟨by rw [trLeft_sub, (isTracelessBlock_opL (by omega) lam _ (hq_tr _ _)).1,
              (isTracelessBlock_opR (by omega) lam _ (hq_tr _ _)).1, sub_self],
       by rw [trRight_sub, (isTracelessBlock_opL (by omega) lam _ (hq_tr _ _)).2,
              (isTracelessBlock_opR (by omega) lam _ (hq_tr _ _)).2, sub_self]⟩
    rw [projExactBlock_eq_self _ _ htr_top] at h0
    exact (sub_eq_zero.mp h0).symm
  -- Step 2: Pull back `ZMod N → ℤ` and apply `top_block_rigidity_int`!
  rcases top_block_rigidity_int hn lam hnc m (fun i : ℤ => q (i : ZMod N) (m + 2))
    (fun i => hq_tr (i : ZMod N) (m + 2))
    (fun i => by simpa using htop_eq (i : ZMod N)) with ⟨c, hc⟩
  have hq_top_eq : ∀ j : ZMod N, q j (m + 2) = c • deltaK n lam m := by
    intro j; have h := hc (j.val : ℤ); simpa [ZMod.natCast_zmod_val] using h
  have hc_ne : c ≠ 0 := by
    rcases hq_top with ⟨j₀, hj₀⟩
    intro hc0; apply hj₀; rw [hq_top_eq j₀, hc0, zero_smul]
  -- Step 3: Since `Φ j (m + 3) = 0`, drop `r = m + 3` from `hcomm` and extract range `m + 2`!
  have hcomm_sub : (∑ r ∈ Finset.Icc 1 (m + 2), ∑ j : ZMod N, embedRing j (Φ j r)) = 0 := by
    have hsplit : Finset.Icc 1 (m + 3) = insert (m + 3) (Finset.Icc 1 (m + 2)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hcomm
    have htop0 : (∑ j : ZMod N, embedRing j (Φ j (m + 3))) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      have hΦ0 : Φ j (m + 3) = 0 := by
        simp only [Φ, q_pad, show m + 1 + 1 ≤ m + 2 by omega, show ¬(m + 1 + 2 ≤ m + 2) by omega,
          ite_true, ite_false, add_zero, ← htop_eq j, sub_self]
      rw [hΦ0, embedRing_zero]
    rw [htop0, zero_add] at hcomm
    exact hcomm
  have hsub_eq : ∀ j : ZMod N,
      opL n lam (c⁻¹ • q (j + 1) (m + 1)) - opR n lam (c⁻¹ • q j (m + 1)) =
      projExactBlock (m + 2) (F_sum n lam m) := by
    intro j
    have h0 := congrArg (fun M => projExactBlock (m + 2) (extractRing (n := n) (N := N) j (m + 2) (by omega) M)) hcomm_sub
    rw [projExactBlock_extractRing_sum_general (by omega) (by omega) Φ j, extractRing_zero, projExactBlock_zero] at h0
    have hΦsub : Φ j (m + 2) =
        (opL n lam (q (j + 1) (m + 1)) - opR n lam (q j (m + 1))) - c • F_sum n lam m := by
      simp only [Φ, q_pad, show m + 1 ≤ m + 2 by omega, show m + 2 ≤ m + 2 by omega, ite_true]
      conv_rhs => rw [sub_eq_add_neg]
      congr 1
      simp only [hq_top_eq j, F_sum, F_term, Finset.smul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro l _
      rw [comm_flip]; simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub, neg_smul, neg_sub]
    rw [hΦsub, projExactBlock_sub, projExactBlock_smul] at h0
    have htr_sub : IsTracelessBlock (m + 2) (opL n lam (q (j + 1) (m + 1)) - opR n lam (q j (m + 1))) :=
      ⟨by rw [trLeft_sub, (isTracelessBlock_opL (by omega) lam _ (hq_tr _ _)).1,
              (isTracelessBlock_opR (by omega) lam _ (hq_tr _ _)).1, sub_self],
       by rw [trRight_sub, (isTracelessBlock_opL (by omega) lam _ (hq_tr _ _)).2,
              (isTracelessBlock_opR (by omega) lam _ (hq_tr _ _)).2, sub_self]⟩
    rw [projExactBlock_eq_self _ _ htr_sub] at h0
    have h1 : opL n lam (q (j + 1) (m + 1)) - opR n lam (q j (m + 1)) =
        c • projExactBlock (m + 2) (F_sum n lam m) := sub_eq_zero.mp h0
    rw [opL_smul, opR_smul, ← smul_sub, h1, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  -- Step 4: Pull back `ZMod N → ℤ`, descend to `k = 3`, and close to `InFiveFamilies n lam`!
  rcases hokkyo_descent_to_range3 hn lam hnc m hm
    ⟨fun i : ℤ => c⁻¹ • q (i : ZMod N) (m + 1),
     fun i => by
       cases m with
       | zero => omega
       | succ m' =>
         exact ⟨by rw [trLeft_smul, (hq_tr (i : ZMod N) (m' + 2)).1, smul_zero],
                by rw [trRight_smul, (hq_tr (i : ZMod N) (m' + 2)).2, smul_zero]⟩,
     fun i => by simpa using hsub_eq (i : ZMod N)⟩ with ⟨q3, hq3_tr, hq3_eq⟩
  exact range3_eq_implies_inFiveFamilies hn lam hnc q3 hq3_tr hq3_eq

/-- **Unconditional Physical Corollary 2 on Periodic Rings `RingOp n N`** (Full Equivalence):
for every spin `n ≥ 1`, every nonconstant real `SU(2)`-invariant `lam`, and any periodic ring
size `N`:
1. **(Necessity, closes `E02-Htest`)**: if there exists ANY exact-range `k`-local conserved charge
   with `3 ≤ k` and `2 * (k + 1) ≤ N` (arbitrary site-dependent coefficients), then `InFiveFamilies n lam`.
2. **(Sufficiency, closes `E02-Hboost`)**: if `InFiveFamilies n lam`, then the concrete boost
   hierarchy `toRing N (physBoostQ n lam m) (m + 2)` yields nonzero (`2*(m+2) ≤ N`), conserved
   (`2*(m+4) < N`), mutually commuting (`2*(m₁+m₂+4) < N`) exact-range `(m+2)`-local charges. -/
theorem corollary2_physical_ring (n N : ℕ) [NeZero N] (hn : 1 ≤ n)
    (lam : Fin (n + 1) → ℝ) (hnc : NonconstantSpec lam) :
    ((∃ (k : ℕ) (q : ZMod N → (r : ℕ) → BlockOp n r),
        3 ≤ k ∧ 2 * (k + 1) ≤ N ∧
        (∀ j r, IsTracelessBlock r (q j r)) ∧
        (∃ j₀ : ZMod N, q j₀ k ≠ 0) ∧
        comm (ringHam n N (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j))
             (∑ r ∈ Finset.Icc 1 k, ∑ j : ZMod N, embedRing j (q j r)) = 0) →
      InFiveFamilies n lam) ∧
    (InFiveFamilies n lam →
      (∀ m, 2 * (m + 2) ≤ N → toRing N (physBoostQ n lam m) (m + 2) ≠ 0) ∧
      (∀ m, 2 * (m + 4) < N →
        comm (ringHam n N (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j))
             (toRing N (physBoostQ n lam m) (m + 2)) = 0) ∧
      (∀ m₁ m₂, 2 * (m₁ + m₂ + 4) < N →
        comm (toRing N (physBoostQ n lam m₁) (m₁ + 2))
             (toRing N (physBoostQ n lam m₂) (m₂ + 2)) = 0)) :=
  ⟨fun ⟨k, q, hk, hN, htr, htop, hcomm⟩ =>
      ring_conserved_charge_implies_inFiveFamilies n N k hn hk hN lam hnc q htr htop hcomm,
   fun hfam => hokkyo_corollary2_physical n N hn lam hnc hfam⟩

/-! ### Section 6: Unconditional Physical Corollary 2 on the Infinite Chain `ℤ` -/

lemma exactSub_congr_offset {n L k : ℕ} {a₁ a₂ : ℕ} (h : a₁ = a₂)
    {h₁ : a₁ + k ≤ L} {h₂ : a₂ + k ≤ L} (M : BlockOp n L) :
    exactSub a₁ k h₁ M = exactSub a₂ k h₂ M := by
  subst h; rfl

/-- Rewrite `winOp A R a W` (when `R ≤ W`) as an outer sum over `r ∈ Icc 1 R` and inner sum
over `t : Fin (W + 1 - r)`, eliminating all `if` branches. -/
lemma winOp_eq_sum_fin {n : ℕ} (A : InfOp n) (R : ℕ) (a : ℤ) (W : ℕ) (hRW : R ≤ W) :
    winOp A R a W = ∑ r ∈ Finset.Icc 1 R, ∑ t : Fin (W + 1 - r),
      liftBlock (m := W) t.val (by omega) (A.blk (a + (t.val : ℤ)) r) := by
  simp only [winOp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r hr
  rw [Finset.mem_Icc] at hr
  let act : Finset ℤ := Finset.univ.image (fun t : Fin (W + 1 - r) => a + (t.val : ℤ))
  have hsub : act ⊆ Finset.Ico a (a + (W : ℤ)) := by
    intro p hp; rw [Finset.mem_image] at hp; rcases hp with ⟨t, _, rfl⟩
    rw [Finset.mem_Ico]; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun t₁ _ t₂ _ h => Fin.ext (by omega))]
    apply Finset.sum_congr rfl; intro t _
    have htlt : t.val < W + 1 - r := t.isLt
    have hto : (a + (t.val : ℤ) - a).toNat = t.val := by omega
    rw [dif_pos (by omega)]
    have hle : t.val + r ≤ W := by omega
    exact liftBlock_congr_offset (hr₂ := hle) hto _
  · intro p hp hnot
    rw [Finset.mem_Ico] at hp
    by_cases hle : (p - a).toNat + r ≤ W
    · exfalso; apply hnot; rw [Finset.mem_image]
      refine ⟨⟨(p - a).toNat, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · rw [dif_neg hle]

/-- Exact-range `(m + 3)` component of `infComm (physInfH n lam) Q` for any `Q : InfOp n` with
`Q.HasRange (m + 2)` (`1 ≤ m`): equals `opL (Q.blk (i + 1) (m + 2)) - opR (Q.blk i (m + 2))`. -/
lemma infComm_physInfH_blk_top {n m : ℕ} (hm : 1 ≤ m) (lam : Fin (n + 1) → ℝ)
    (Q : InfOp n) (hQ : Q.HasRange (m + 2)) (i : ℤ) :
    (infComm (physInfH n lam) Q).blk i (m + 3) =
    opL n lam (Q.blk (i + 1) (m + 2)) - opR n lam (Q.blk i (m + 2)) := by
  set h0 := mat2ToBlock2 (hTraceless n lam)
  set P : ℕ := m + 4
  set a : ℤ := i - (P : ℤ)
  set W : ℕ := P + (m + 3) + P
  rw [infComm_blk_eq_window (physInfH n lam) Q (physInfH_hasRange n lam) hQ i (m + 3) (by omega)
        a W (by omega) (by omega)]
  have hia : (i - a).toNat = P := by omega
  rw [winOp_eq_sum_fin (physInfH n lam) 2 a W (by omega), winOp_eq_sum_fin Q (m + 2) a W (by omega)]
  have hwinH : (∑ r ∈ Finset.Icc 1 2, ∑ s : Fin (W + 1 - r),
      liftBlock (m := W) s.val (by omega) ((physInfH n lam).blk (a + (s.val : ℤ)) r)) =
      ∑ s : Fin (W + 1 - 2), liftBlock (m := W) s.val (by omega) h0 := by
    rw [Finset.sum_eq_single 2]
    · apply Finset.sum_congr rfl; intro s _; rw [physInfH_blk_two]
    · intro r _ hr2; apply Finset.sum_eq_zero; intro s _
      rw [physInfH_blk_ne_two n lam _ hr2, liftBlock_zero]
    · intro h2; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h2
  rw [hwinH]
  have hcomm_sum : ∀ {ι₁ ι₂ : Type} (S₁ : Finset ι₁) (S₂ : Finset ι₂)
      (f : ι₁ → BlockOp n W) (g : ι₂ → BlockOp n W),
      comm (∑ x ∈ S₁, f x) (∑ y ∈ S₂, g y) = ∑ y ∈ S₂, ∑ x ∈ S₁, comm (f x) (g y) := by
    intro ι₁ ι₂ S₁ S₂ f g
    calc comm (∑ x ∈ S₁, f x) (∑ y ∈ S₂, g y)
        = ∑ x ∈ S₁, ∑ y ∈ S₂, comm (f x) (g y) := by
            simp only [comm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_comm
      _ = ∑ y ∈ S₂, ∑ x ∈ S₁, comm (f x) (g y) := Finset.sum_comm
  have hcomm_sumL : ∀ (S : Finset ℕ) (A : BlockOp n W) (g : ℕ → BlockOp n W),
      comm A (∑ x ∈ S, g x) = ∑ x ∈ S, comm A (g x) := by
    intro S A g; simp only [comm, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [hcomm_sumL, exactSub_sum, Finset.sum_eq_single (m + 2)]
  · rw [hcomm_sum, exactSub_sum]
    have hterm : ∀ t : Fin (W + 1 - (m + 2)),
        exactSub (i - a).toNat (m + 3) (by omega)
          (∑ s : Fin (W + 1 - 2),
            comm (liftBlock (m := W) s.val (by omega) h0)
                 (liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) (m + 2)))) =
        (if t.val = P + 1 then opL n lam (Q.blk (i + 1) (m + 2)) else 0) +
        (if t.val = P then -opR n lam (Q.blk i (m + 2)) else 0) := by
      intro t
      rw [exactSub_sum]
      have hst : ∀ s : Fin (W + 1 - 2),
          exactSub (i - a).toNat (m + 3) (by omega)
            (comm (liftBlock (m := W) s.val (by omega) h0)
                  (liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) (m + 2)))) =
          (if t.val = P + 1 ∧ s.val = P then opL n lam (Q.blk (i + 1) (m + 2)) else 0) +
          (if t.val = P ∧ s.val = P + m + 1 then -opR n lam (Q.blk i (m + 2)) else 0) := by
        intro s
        by_cases hdisj : s.val + 2 ≤ t.val ∨ t.val + (m + 2) ≤ s.val
        · rw [liftBlock_comm_disjoint _ _ _ _ hdisj, exactSub_zero]
          have h1 : ¬(t.val = P + 1 ∧ s.val = P) := by omega
          have h2 : ¬(t.val = P ∧ s.val = P + m + 1) := by omega
          simp [h1, h2]
        · push_neg at hdisj
          by_cases hL : s.val + 1 = t.val
          · have hlift : comm (liftBlock (m := W) s.val (by omega) h0)
                (liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) (m + 2))) =
                liftBlock (m := W) s.val (by omega) (opL n lam (Q.blk (a + (t.val : ℤ)) (m + 2))) := by
              simp only [opL, liftBlock_comm, liftBlock_comp]
              rw [liftBlock_congr_offset (show s.val + 0 = s.val by omega),
                  liftBlock_congr_offset (show s.val + 1 = t.val by omega)]
            rw [hlift, exactSub_liftBlock _ _ (by omega)]
            by_cases hsP : s.val = P
            · rw [dif_pos (by omega)]
              have htP : t.val = P + 1 := by omega
              have hsub0 : (i - a).toNat - s.val = 0 := by omega
              have hat : a + (t.val : ℤ) = i + 1 := by omega
              rw [exactSub_congr_offset (h₂ := by omega) hsub0]
              rw [exactSub_self _ (isTracelessBlock_opL (by omega) lam _ (Q.exact _ _)), hat]
              have h2 : ¬(t.val = P ∧ s.val = P + m + 1) := by omega
              simp [htP, hsP, h2]
            · rw [dif_neg (by omega)]
              have h1 : ¬(t.val = P + 1 ∧ s.val = P) := by omega
              have h2 : ¬(t.val = P ∧ s.val = P + m + 1) := by omega
              simp [h1, h2]
          · by_cases hR : s.val = t.val + m + 1
            · have hlift : comm (liftBlock (m := W) s.val (by omega) h0)
                  (liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) (m + 2))) =
                  liftBlock (m := W) t.val (by omega) (-opR n lam (Q.blk (a + (t.val : ℤ)) (m + 2))) := by
                rw [comm_flip, liftBlock_neg]; congr 1
                simp only [opR, liftBlock_comm, liftBlock_comp]
                rw [liftBlock_congr_offset (show t.val + 0 = t.val by omega),
                    liftBlock_congr_offset (show t.val + (m + 1) = s.val by omega)]
              rw [hlift, exactSub_liftBlock _ _ (by omega)]
              by_cases htP : t.val = P
              · rw [dif_pos (by omega)]
                have hsP : s.val = P + m + 1 := by omega
                have hsub0 : (i - a).toNat - t.val = 0 := by omega
                have hat : a + (t.val : ℤ) = i := by omega
                rw [exactSub_congr_offset (h₂ := by omega) hsub0]
                rw [exactSub_neg, exactSub_self _ (isTracelessBlock_opR (by omega) lam _ (Q.exact _ _)), hat]
                have h1 : ¬(t.val = P + 1 ∧ s.val = P) := by omega
                simp [h1, htP, hsP]
              · rw [dif_neg (by omega)]
                have h1 : ¬(t.val = P + 1 ∧ s.val = P) := by omega
                have h2 : ¬(t.val = P ∧ s.val = P + m + 1) := by omega
                simp [h1, h2]
            · have hlift : comm (liftBlock (m := W) s.val (by omega) h0)
                  (liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) (m + 2))) =
                  liftBlock (m := W) t.val (by omega)
                    (comm (liftBlock (m := m + 2) (s.val - t.val) (by omega) h0) (Q.blk (a + (t.val : ℤ)) (m + 2))) := by
                rw [liftBlock_comm, liftBlock_comp]
                rw [liftBlock_congr_offset (show t.val + (s.val - t.val) = s.val by omega)]
              rw [hlift, exactSub_liftBlock _ _ (by omega), dif_neg (by omega)]
              have h1 : ¬(t.val = P + 1 ∧ s.val = P) := by omega
              have h2 : ¬(t.val = P ∧ s.val = P + m + 1) := by omega
              simp [h1, h2]
      rw [Finset.sum_congr rfl (fun s _ => hst s), Finset.sum_add_distrib]
      congr 1
      · by_cases htP1 : t.val = P + 1
        · rw [if_pos htP1, Finset.sum_eq_single (⟨P, by omega⟩ : Fin (W + 1 - 2))]
          · simp [htP1]
          · intro s _ hs; have : s.val ≠ P := fun h => hs (Fin.ext h); simp [this]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [if_neg htP1]; apply Finset.sum_eq_zero; intro s _; simp [htP1]
      · by_cases htP : t.val = P
        · rw [if_pos htP, Finset.sum_eq_single (⟨P + m + 1, by omega⟩ : Fin (W + 1 - 2))]
          · simp [htP]
          · intro s _ hs; have : s.val ≠ P + m + 1 := fun h => hs (Fin.ext h); simp [this]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [if_neg htP]; apply Finset.sum_eq_zero; intro s _; simp [htP]
    rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_add_distrib]
    rw [Finset.sum_eq_single (⟨P + 1, by omega⟩ : Fin (W + 1 - (m + 2))),
        Finset.sum_eq_single (⟨P, by omega⟩ : Fin (W + 1 - (m + 2)))]
    · simp [sub_eq_add_neg]
    · intro t _ ht; have : t.val ≠ P := fun h => ht (Fin.ext h); simp [this]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro t _ ht; have : t.val ≠ P + 1 := fun h => ht (Fin.ext h); simp [this]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro r hr hne
    rw [Finset.mem_Icc] at hr
    rw [hcomm_sum, exactSub_sum]
    apply Finset.sum_eq_zero; intro t _; rw [exactSub_sum]
    apply Finset.sum_eq_zero; intro s _
    by_cases hdisj : s.val + 2 ≤ t.val ∨ t.val + r ≤ s.val
    · rw [liftBlock_comm_disjoint _ _ _ _ hdisj, exactSub_zero]
    · push_neg at hdisj
      let d := min s.val t.val
      let L' := max (s.val + 2) (t.val + r) - d
      have hlift : comm (liftBlock (m := W) s.val (by omega) h0)
          (liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) r)) =
          liftBlock (m := W) d (by omega)
            (comm (liftBlock (m := L') (s.val - d) (by omega) h0)
                  (liftBlock (m := L') (t.val - d) (by omega) (Q.blk (a + (t.val : ℤ)) r))) := by
        rw [liftBlock_comm, liftBlock_comp, liftBlock_comp]
        rw [liftBlock_congr_offset (show d + (s.val - d) = s.val by omega),
            liftBlock_congr_offset (show d + (t.val - d) = t.val by omega)]
      rw [hlift, exactSub_liftBlock _ _ (by omega), dif_neg (by omega)]
  · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hmem

/-- Exact-range `(m + 2)` component of `infComm (physInfH n lam) Q` when `Q.HasRange (m + 2)`
(`1 ≤ m`) and `∀ j : ℤ, Q.blk j (m + 2) = c • deltaK n lam m`. -/
lemma infComm_physInfH_blk_sub {n m : ℕ} (hm : 1 ≤ m) (lam : Fin (n + 1) → ℝ)
    (Q : InfOp n) (hQ : Q.HasRange (m + 2)) (c : ℂ)
    (htop : ∀ j : ℤ, Q.blk j (m + 2) = c • deltaK n lam m) (i : ℤ) :
    (infComm (physInfH n lam) Q).blk i (m + 2) =
    opL n lam (Q.blk (i + 1) (m + 1)) - opR n lam (Q.blk i (m + 1)) -
    c • projExactBlock (m + 2) (F_sum n lam m) := by
  set h0 := mat2ToBlock2 (hTraceless n lam)
  set P : ℕ := m + 4
  set a : ℤ := i - (P : ℤ)
  set W : ℕ := P + (m + 2) + P
  rw [infComm_blk_eq_window (physInfH n lam) Q (physInfH_hasRange n lam) hQ i (m + 2) (by omega)
        a W (by omega) (by omega)]
  have hia : (i - a).toNat = P := by omega
  rw [winOp_eq_sum_fin (physInfH n lam) 2 a W (by omega), winOp_eq_sum_fin Q (m + 2) a W (by omega)]
  have hwinH : (∑ r ∈ Finset.Icc 1 2, ∑ s : Fin (W + 1 - r),
      liftBlock (m := W) s.val (by omega) ((physInfH n lam).blk (a + (s.val : ℤ)) r)) =
      ∑ s : Fin (W + 1 - 2), liftBlock (m := W) s.val (by omega) h0 := by
    rw [Finset.sum_eq_single 2]
    · apply Finset.sum_congr rfl; intro s _; rw [physInfH_blk_two]
    · intro r _ hr2; apply Finset.sum_eq_zero; intro s _
      rw [physInfH_blk_ne_two n lam _ hr2, liftBlock_zero]
    · intro h2; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h2
  rw [hwinH]
  have hcomm_sum : ∀ {ι₁ ι₂ : Type} (S₁ : Finset ι₁) (S₂ : Finset ι₂)
      (f : ι₁ → BlockOp n W) (g : ι₂ → BlockOp n W),
      comm (∑ x ∈ S₁, f x) (∑ y ∈ S₂, g y) = ∑ y ∈ S₂, ∑ x ∈ S₁, comm (f x) (g y) := by
    intro ι₁ ι₂ S₁ S₂ f g
    calc comm (∑ x ∈ S₁, f x) (∑ y ∈ S₂, g y)
        = ∑ x ∈ S₁, ∑ y ∈ S₂, comm (f x) (g y) := by
            simp only [comm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_comm
      _ = ∑ y ∈ S₂, ∑ x ∈ S₁, comm (f x) (g y) := Finset.sum_comm
  have hcomm_sumL : ∀ (S : Finset ℕ) (A : BlockOp n W) (g : ℕ → BlockOp n W),
      comm A (∑ x ∈ S, g x) = ∑ x ∈ S, comm A (g x) := by
    intro S A g; simp only [comm, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  have hexact_sub0 : ∀ M : BlockOp n (m + 3), IsTracelessBlock (m + 3) M →
      exactSub 0 (m + 2) (by omega) M = 0 := by
    intro M hM
    simp only [exactSub]
    have htr : extractSub 0 (m + 2) (by omega) M = 0 := by
      ext σ τ
      simp only [extractSub, Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply, smul_eq_mul]
      have hsum : (∑ env : BlockState n (m + 3),
          if ∀ t : Fin (m + 2), env ⟨0 + t.val, by omega⟩ = 0 then
            M (fun j => if hj : 0 ≤ j.val ∧ j.val < 0 + (m + 2) then σ ⟨j.val - 0, by omega⟩ else env j)
              (fun j => if hj : 0 ≤ j.val ∧ j.val < 0 + (m + 2) then τ ⟨j.val - 0, by omega⟩ else env j)
          else 0) =
        ∑ x : Fin (n + 1), M (Fin.snoc σ x) (Fin.snoc τ x) := by
        let f : Fin (n + 1) → BlockState n (m + 3) := fun x => Fin.snoc (fun _ => 0) x
        have hst : ∀ (u : BlockState n (m + 2)) (env : BlockState n (m + 3)),
            (fun j : Fin (m + 3) => if hj : 0 ≤ j.val ∧ j.val < 0 + (m + 2) then u ⟨j.val - 0, by omega⟩ else env j) =
            Fin.snoc u (env (Fin.last (m + 2))) := by
          intro u env; funext j; by_cases hj : j.val < m + 2
          · simp [hj, Fin.snoc]; rfl
          · have hjl : j = Fin.last (m + 2) := by ext; simp; omega
            rw [hjl]; simp [Fin.snoc]
        have ht : ∀ env : BlockState n (m + 3),
            (if ∀ t : Fin (m + 2), env ⟨0 + t.val, by omega⟩ = 0 then
              M (fun j => if hj : 0 ≤ j.val ∧ j.val < 0 + (m + 2) then σ ⟨j.val - 0, by omega⟩ else env j)
                (fun j => if hj : 0 ≤ j.val ∧ j.val < 0 + (m + 2) then τ ⟨j.val - 0, by omega⟩ else env j)
            else 0) =
            if env = f (env (Fin.last (m + 2))) then
              M (Fin.snoc σ (env (Fin.last (m + 2)))) (Fin.snoc τ (env (Fin.last (m + 2))))
            else 0 := by
          intro env
          by_cases hc : ∀ t : Fin (m + 2), env ⟨0 + t.val, by omega⟩ = 0
          · have he : env = f (env (Fin.last (m + 2))) := by
              funext j; by_cases hj : j.val < m + 2
              · have := hc ⟨j.val, hj⟩; simp only [f, Fin.snoc, dif_pos hj, cast_eq]; convert this using 2; ext; simp
              · have hjl : j = Fin.last (m + 2) := by ext; simp; omega
                rw [hjl]; simp [f, Fin.snoc]
            rw [if_pos hc, if_pos he, hst σ env, hst τ env]
          · have hne : env ≠ f (env (Fin.last (m + 2))) := by
              intro he; apply hc; intro t; rw [he]; simp [f, Fin.snoc]
            rw [if_neg hc, if_neg hne]
        rw [Finset.sum_congr rfl (fun env _ => ht env)]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
        · rw [Finset.sum_image]
          · apply Finset.sum_congr rfl; intro x _; simp [f, Fin.snoc]
          · intro x₁ _ x₂ _ h; have := congrFun h (Fin.last (m + 2)); simpa [f, Fin.snoc] using this
        · intro env _ hnot; rw [if_neg]; intro he; apply hnot
          exact Finset.mem_image.mpr ⟨env (Fin.last (m + 2)), Finset.mem_univ _, he.symm⟩
      rw [hsum]
      have htrR := congrFun (congrFun hM.2 σ) τ
      simp only [trRight, Matrix.of_apply, Matrix.zero_apply] at htrR
      rw [htrR, mul_zero]
    rw [htr, projExactBlock_zero]
  have hexact_sub1 : ∀ M : BlockOp n (m + 3), IsTracelessBlock (m + 3) M →
      exactSub 1 (m + 2) (by omega) M = 0 := by
    intro M hM
    simp only [exactSub]
    have htr : extractSub 1 (m + 2) (by omega) M = 0 := by
      ext σ τ
      simp only [extractSub, Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply, smul_eq_mul]
      have hsum : (∑ env : BlockState n (m + 3),
          if ∀ t : Fin (m + 2), env ⟨1 + t.val, by omega⟩ = 0 then
            M (fun j => if hj : 1 ≤ j.val ∧ j.val < 1 + (m + 2) then σ ⟨j.val - 1, by omega⟩ else env j)
              (fun j => if hj : 1 ≤ j.val ∧ j.val < 1 + (m + 2) then τ ⟨j.val - 1, by omega⟩ else env j)
          else 0) =
        ∑ x : Fin (n + 1), M (Fin.cons x σ) (Fin.cons x τ) := by
        let f : Fin (n + 1) → BlockState n (m + 3) := fun x => Fin.cons x (fun _ => 0)
        have hst : ∀ (u : BlockState n (m + 2)) (env : BlockState n (m + 3)),
            (fun j : Fin (m + 3) => if hj : 1 ≤ j.val ∧ j.val < 1 + (m + 2) then u ⟨j.val - 1, by omega⟩ else env j) =
            Fin.cons (env 0) u := by
          intro u env; funext j; cases j using Fin.cases with
          | zero => simp
          | succ j' =>
            have hj1 : 1 ≤ j'.succ.val ∧ j'.succ.val < 1 + (m + 2) := by simp; omega
            simp [hj1, Fin.cons_succ]; intro h; have := j'.isLt; omega
        have ht : ∀ env : BlockState n (m + 3),
            (if ∀ t : Fin (m + 2), env ⟨1 + t.val, by omega⟩ = 0 then
              M (fun j => if hj : 1 ≤ j.val ∧ j.val < 1 + (m + 2) then σ ⟨j.val - 1, by omega⟩ else env j)
                (fun j => if hj : 1 ≤ j.val ∧ j.val < 1 + (m + 2) then τ ⟨j.val - 1, by omega⟩ else env j)
            else 0) =
            if env = f (env 0) then
              M (Fin.cons (env 0) σ) (Fin.cons (env 0) τ)
            else 0 := by
          intro env
          by_cases hc : ∀ t : Fin (m + 2), env ⟨1 + t.val, by omega⟩ = 0
          · have he : env = f (env 0) := by
              funext j; cases j using Fin.cases with
              | zero => simp [f]
              | succ j' =>
                have := hc j'; simp only [f, Fin.cons_succ]
                convert this using 2; ext; simp; omega
            rw [if_pos hc, if_pos he, hst σ env, hst τ env]
          · have hne : env ≠ f (env 0) := by
              intro he; apply hc; intro t; rw [he]
              have hne0 : (⟨1 + t.val, by omega⟩ : Fin (m + 3)) = t.succ := Fin.ext (by simp; omega)
              rw [hne0]; simp [f]
            rw [if_neg hc, if_neg hne]
        rw [Finset.sum_congr rfl (fun env _ => ht env)]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
        · rw [Finset.sum_image]
          · apply Finset.sum_congr rfl; intro x _; simp [f]
          · intro x₁ _ x₂ _ h; have := congrFun h 0; simpa [f] using this
        · intro env _ hnot; rw [if_neg]; intro he; apply hnot
          exact Finset.mem_image.mpr ⟨env 0, Finset.mem_univ _, he.symm⟩
      rw [hsum]
      have htrL := congrFun (congrFun hM.1 σ) τ
      simp only [trLeft, Matrix.of_apply, Matrix.zero_apply] at htrL
      rw [htrL, mul_zero]
    rw [htr, projExactBlock_zero]
  rw [hcomm_sumL, exactSub_sum]
  have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (insert (m + 1) (Finset.Icc 1 m)) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hlow : (∑ r ∈ Finset.Icc 1 m, exactSub (i - a).toNat (m + 2) (by omega)
      (comm (∑ s : Fin (W + 1 - 2), liftBlock (m := W) s.val (by omega) h0)
            (∑ t : Fin (W + 1 - r), liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) r)))) = 0 := by
    apply Finset.sum_eq_zero; intro r hr; rw [Finset.mem_Icc] at hr
    rw [hcomm_sum, exactSub_sum]
    apply Finset.sum_eq_zero; intro t _; rw [exactSub_sum]
    apply Finset.sum_eq_zero; intro s _
    by_cases hdisj : s.val + 2 ≤ t.val ∨ t.val + r ≤ s.val
    · rw [liftBlock_comm_disjoint _ _ _ _ hdisj, exactSub_zero]
    · push_neg at hdisj
      let d := min s.val t.val
      let L' := max (s.val + 2) (t.val + r) - d
      have hlift : comm (liftBlock (m := W) s.val (by omega) h0)
          (liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) r)) =
          liftBlock (m := W) d (by omega)
            (comm (liftBlock (m := L') (s.val - d) (by omega) h0)
                  (liftBlock (m := L') (t.val - d) (by omega) (Q.blk (a + (t.val : ℤ)) r))) := by
        rw [liftBlock_comm, liftBlock_comp, liftBlock_comp]
        rw [liftBlock_congr_offset (show d + (s.val - d) = s.val by omega),
            liftBlock_congr_offset (show d + (t.val - d) = t.val by omega)]
      rw [hlift, exactSub_liftBlock _ _ (by omega), dif_neg (by omega)]
  have hmid : exactSub (i - a).toNat (m + 2) (by omega)
      (comm (∑ s : Fin (W + 1 - 2), liftBlock (m := W) s.val (by omega) h0)
            (∑ t : Fin (W + 1 - (m + 1)), liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) (m + 1)))) =
      opL n lam (Q.blk (i + 1) (m + 1)) - opR n lam (Q.blk i (m + 1)) := by
    rw [hcomm_sum, exactSub_sum]
    have hterm : ∀ t : Fin (W + 1 - (m + 1)),
        exactSub (i - a).toNat (m + 2) (by omega)
          (∑ s : Fin (W + 1 - 2),
            comm (liftBlock (m := W) s.val (by omega) h0)
                 (liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) (m + 1)))) =
        (if t.val = P + 1 then opL n lam (Q.blk (i + 1) (m + 1)) else 0) +
        (if t.val = P then -opR n lam (Q.blk i (m + 1)) else 0) := by
      intro t; rw [exactSub_sum]
      have hst : ∀ s : Fin (W + 1 - 2),
          exactSub (i - a).toNat (m + 2) (by omega)
            (comm (liftBlock (m := W) s.val (by omega) h0)
                  (liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) (m + 1)))) =
          (if t.val = P + 1 ∧ s.val = P then opL n lam (Q.blk (i + 1) (m + 1)) else 0) +
          (if t.val = P ∧ s.val = P + m then -opR n lam (Q.blk i (m + 1)) else 0) := by
        intro s
        by_cases hdisj : s.val + 2 ≤ t.val ∨ t.val + (m + 1) ≤ s.val
        · rw [liftBlock_comm_disjoint _ _ _ _ hdisj, exactSub_zero]
          have h1 : ¬(t.val = P + 1 ∧ s.val = P) := by omega
          have h2 : ¬(t.val = P ∧ s.val = P + m) := by omega
          simp [h1, h2]
        · push_neg at hdisj
          by_cases hL : s.val + 1 = t.val
          · have hlift : comm (liftBlock (m := W) s.val (by omega) h0)
                (liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) (m + 1))) =
                liftBlock (m := W) s.val (by omega) (opL n lam (Q.blk (a + (t.val : ℤ)) (m + 1))) := by
              simp only [opL, liftBlock_comm, liftBlock_comp]
              rw [liftBlock_congr_offset (show s.val + 0 = s.val by omega),
                  liftBlock_congr_offset (show s.val + 1 = t.val by omega)]
            rw [hlift, exactSub_liftBlock _ _ (by omega)]
            by_cases hsP : s.val = P
            · rw [dif_pos (by omega)]
              have htP : t.val = P + 1 := by omega
              have hsub0 : (i - a).toNat - s.val = 0 := by omega
              have hat : a + (t.val : ℤ) = i + 1 := by omega
              rw [exactSub_congr_offset (h₂ := by omega) hsub0]
              rw [exactSub_self _ (isTracelessBlock_opL (by omega) lam _ (Q.exact _ _)), hat]
              have h2 : ¬(t.val = P ∧ s.val = P + m) := by omega
              simp [htP, hsP, h2]
            · rw [dif_neg (by omega)]
              have h1 : ¬(t.val = P + 1 ∧ s.val = P) := by omega
              have h2 : ¬(t.val = P ∧ s.val = P + m) := by omega
              simp [h1, h2]
          · by_cases hR : s.val = t.val + m
            · have hlift : comm (liftBlock (m := W) s.val (by omega) h0)
                  (liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) (m + 1))) =
                  liftBlock (m := W) t.val (by omega) (-opR n lam (Q.blk (a + (t.val : ℤ)) (m + 1))) := by
                rw [comm_flip, liftBlock_neg]; congr 1
                simp only [opR, liftBlock_comm, liftBlock_comp]
                rw [liftBlock_congr_offset (show t.val + 0 = t.val by omega),
                    liftBlock_congr_offset (show t.val + m = s.val by omega)]
              rw [hlift, exactSub_liftBlock _ _ (by omega)]
              by_cases htP : t.val = P
              · rw [dif_pos (by omega)]
                have hsP : s.val = P + m := by omega
                have hsub0 : (i - a).toNat - t.val = 0 := by omega
                have hat : a + (t.val : ℤ) = i := by omega
                rw [exactSub_congr_offset (h₂ := by omega) hsub0]
                rw [exactSub_neg, exactSub_self _ (isTracelessBlock_opR (by omega) lam _ (Q.exact _ _)), hat]
                have h1 : ¬(t.val = P + 1 ∧ s.val = P) := by omega
                simp [h1, htP, hsP]
              · rw [dif_neg (by omega)]
                have h1 : ¬(t.val = P + 1 ∧ s.val = P) := by omega
                have h2 : ¬(t.val = P ∧ s.val = P + m) := by omega
                simp [h1, h2]
            · have hlift : comm (liftBlock (m := W) s.val (by omega) h0)
                  (liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) (m + 1))) =
                  liftBlock (m := W) t.val (by omega)
                    (comm (liftBlock (m := m + 1) (s.val - t.val) (by omega) h0) (Q.blk (a + (t.val : ℤ)) (m + 1))) := by
                rw [liftBlock_comm, liftBlock_comp]
                rw [liftBlock_congr_offset (show t.val + (s.val - t.val) = s.val by omega)]
              rw [hlift, exactSub_liftBlock _ _ (by omega), dif_neg (by omega)]
              have h1 : ¬(t.val = P + 1 ∧ s.val = P) := by omega
              have h2 : ¬(t.val = P ∧ s.val = P + m) := by omega
              simp [h1, h2]
      rw [Finset.sum_congr rfl (fun s _ => hst s), Finset.sum_add_distrib]
      congr 1
      · by_cases htP1 : t.val = P + 1
        · rw [if_pos htP1, Finset.sum_eq_single (⟨P, by omega⟩ : Fin (W + 1 - 2))]
          · simp [htP1]
          · intro s _ hs; have : s.val ≠ P := fun h => hs (Fin.ext h); simp [this]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [if_neg htP1]; apply Finset.sum_eq_zero; intro s _; simp [htP1]
      · by_cases htP : t.val = P
        · rw [if_pos htP, Finset.sum_eq_single (⟨P + m, by omega⟩ : Fin (W + 1 - 2))]
          · simp [htP]
          · intro s _ hs; have : s.val ≠ P + m := fun h => hs (Fin.ext h); simp [this]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [if_neg htP]; apply Finset.sum_eq_zero; intro s _; simp [htP]
    rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_add_distrib]
    rw [Finset.sum_eq_single (⟨P + 1, by omega⟩ : Fin (W + 1 - (m + 1))),
        Finset.sum_eq_single (⟨P, by omega⟩ : Fin (W + 1 - (m + 1)))]
    · simp [sub_eq_add_neg]
    · intro t _ ht; have : t.val ≠ P := fun h => ht (Fin.ext h); simp [this]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro t _ ht; have : t.val ≠ P + 1 := fun h => ht (Fin.ext h); simp [this]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hhigh : exactSub (i - a).toNat (m + 2) (by omega)
      (comm (∑ s : Fin (W + 1 - 2), liftBlock (m := W) s.val (by omega) h0)
            (∑ t : Fin (W + 1 - (m + 2)), liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) (m + 2)))) =
      -(c • projExactBlock (m + 2) (F_sum n lam m)) := by
    rw [hcomm_sum, exactSub_sum, Finset.sum_eq_single (⟨P, by omega⟩ : Fin (W + 1 - (m + 2)))]
    · rw [exactSub_sum, htop (a + (P : ℤ))]
      let act : Finset (Fin (W + 1 - 2)) := Finset.univ.image (fun l : Fin (m + 1) => ⟨P + l.val, by omega⟩)
      rw [← Finset.sum_subset (Finset.subset_univ act)]
      · rw [Finset.sum_image (fun l₁ _ l₂ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))]
        rw [← projExactBlock_smul, ← projExactBlock_neg, F_sum, Finset.smul_sum, ← Finset.sum_neg_distrib,
            projExactBlock_sum]
        apply Finset.sum_congr rfl; intro l _
        have hlift : comm (liftBlock (m := W) (P + l.val) (by omega) h0)
            (liftBlock (m := W) P (by omega) (c • deltaK n lam m)) =
            liftBlock (m := W) P (by omega) (-(c • F_term n lam m l.val (by omega))) := by
          have h1 : comm (liftBlock (m := m + 2) l.val (by omega) h0) (c • deltaK n lam m) =
              -(c • F_term n lam m l.val (by omega)) := by
            simp only [F_term]; rw [comm_flip]
            simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub, neg_sub]; abel
          rw [← h1, liftBlock_comm, liftBlock_comp]
        rw [hlift, exactSub_liftBlock _ _ (by omega), dif_pos (by omega)]
        have hsub0 : (i - a).toNat - P = 0 := by omega
        rw [exactSub_congr_offset (h₂ := by omega) hsub0]
        rw [exactSub, extractSub_self]
      · intro s _ hnot
        by_cases hdisj : s.val + 2 ≤ P ∨ P + (m + 2) ≤ s.val
        · rw [liftBlock_comm_disjoint _ _ _ _ hdisj, exactSub_zero]
        · push_neg at hdisj
          by_cases hL : s.val + 1 = P
          · have hlift : comm (liftBlock (m := W) s.val (by omega) h0)
                (liftBlock (m := W) P (by omega) (c • deltaK n lam m)) =
                liftBlock (m := W) s.val (by omega) (opL n lam (c • deltaK n lam m)) := by
              simp only [opL, liftBlock_comm, liftBlock_comp]
              rw [liftBlock_congr_offset (show s.val + 0 = s.val by omega),
                  liftBlock_congr_offset (show s.val + 1 = P by omega)]
            rw [hlift, exactSub_liftBlock _ _ (by omega), dif_pos (by omega)]
            have hsub1 : (i - a).toNat - s.val = 1 := by omega
            rw [exactSub_congr_offset (h₂ := by omega) hsub1]
            rw [opL_smul, exactSub_smul, hexact_sub1 _ (isTracelessBlock_opL (by omega) lam _ (deltaK_isTraceless n lam m)), smul_zero]
          · by_cases hR : s.val = P + m + 1
            · have hlift : comm (liftBlock (m := W) s.val (by omega) h0)
                  (liftBlock (m := W) P (by omega) (c • deltaK n lam m)) =
                  liftBlock (m := W) P (by omega) (-opR n lam (c • deltaK n lam m)) := by
                rw [comm_flip, liftBlock_neg]; congr 1
                simp only [opR, liftBlock_comm, liftBlock_comp]
                rw [liftBlock_congr_offset (hr₂ := by omega) (show P + 0 = P by omega),
                    liftBlock_congr_offset (hr₂ := by omega) (show P + (m + 1) = s.val by omega)]
              rw [hlift, exactSub_liftBlock _ _ (by omega), dif_pos (by omega)]
              have hsub0 : (i - a).toNat - P = 0 := by omega
              rw [exactSub_congr_offset (h₂ := by omega) hsub0]
              rw [opR_smul, exactSub_neg, exactSub_smul, hexact_sub0 _ (isTracelessBlock_opR (by omega) lam _ (deltaK_isTraceless n lam m)), smul_zero, neg_zero]
            · exfalso; apply hnot; rw [Finset.mem_image]
              exact ⟨⟨s.val - P, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
    · intro t _ htP
      have htne : t.val ≠ P := fun h => htP (Fin.ext h)
      rw [exactSub_sum]
      apply Finset.sum_eq_zero; intro s _
      by_cases hdisj : s.val + 2 ≤ t.val ∨ t.val + (m + 2) ≤ s.val
      · rw [liftBlock_comm_disjoint _ _ _ _ hdisj, exactSub_zero]
      · push_neg at hdisj
        by_cases hL : s.val + 1 = t.val
        · have hlift : comm (liftBlock (m := W) s.val (by omega) h0)
              (liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) (m + 2))) =
              liftBlock (m := W) s.val (by omega) (opL n lam (Q.blk (a + (t.val : ℤ)) (m + 2))) := by
            simp only [opL, liftBlock_comm, liftBlock_comp]
            rw [liftBlock_congr_offset (show s.val + 0 = s.val by omega),
                liftBlock_congr_offset (show s.val + 1 = t.val by omega)]
          rw [hlift, exactSub_liftBlock _ _ (by omega)]
          by_cases hcond : s.val ≤ (i - a).toNat ∧ (i - a).toNat + (m + 2) ≤ s.val + (m + 3)
          · rw [dif_pos hcond]
            have hsub0 : (i - a).toNat - s.val = 0 := by omega
            rw [exactSub_congr_offset (h₂ := by omega) hsub0]
            exact hexact_sub0 _ (isTracelessBlock_opL (by omega) lam _ (Q.exact _ _))
          · rw [dif_neg hcond]
        · by_cases hR : s.val = t.val + m + 1
          · have hlift : comm (liftBlock (m := W) s.val (by omega) h0)
                (liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) (m + 2))) =
                liftBlock (m := W) t.val (by omega) (-opR n lam (Q.blk (a + (t.val : ℤ)) (m + 2))) := by
              rw [comm_flip, liftBlock_neg]; congr 1
              simp only [opR, liftBlock_comm, liftBlock_comp]
              rw [liftBlock_congr_offset (show t.val + 0 = t.val by omega),
                  liftBlock_congr_offset (show t.val + (m + 1) = s.val by omega)]
            rw [hlift, exactSub_liftBlock _ _ (by omega)]
            by_cases hcond : t.val ≤ (i - a).toNat ∧ (i - a).toNat + (m + 2) ≤ t.val + (m + 3)
            · rw [dif_pos hcond]
              have hsub1 : (i - a).toNat - t.val = 1 := by omega
              rw [exactSub_congr_offset (h₂ := by omega) hsub1]
              rw [exactSub_neg, hexact_sub1 _ (isTracelessBlock_opR (by omega) lam _ (Q.exact _ _)), neg_zero]
            · rw [dif_neg hcond]
          · have hlift : comm (liftBlock (m := W) s.val (by omega) h0)
                (liftBlock (m := W) t.val (by omega) (Q.blk (a + (t.val : ℤ)) (m + 2))) =
                liftBlock (m := W) t.val (by omega)
                  (comm (liftBlock (m := m + 2) (s.val - t.val) (by omega) h0) (Q.blk (a + (t.val : ℤ)) (m + 2))) := by
              rw [liftBlock_comm, liftBlock_comp]
              rw [liftBlock_congr_offset (hr₂ := by omega) (show t.val + (s.val - t.val) = s.val by omega)]
            rw [hlift, exactSub_liftBlock _ _ (by omega), dif_neg (by omega)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hhigh, hmid, hlow, add_zero]; abel

/-- **Unconditional Physical Necessity on the Infinite Chain `ℤ` (Closes `E02-Htest` on `ℤ`)**:
for every spin `n ≥ 1`, nonconstant real `SU(2)`-invariant `lam`, and ANY finite-range `k`-local
conserved charge `Q : InfOp n` (`3 ≤ k`, arbitrary non-periodic site-dependent coefficients,
`∃ i₀ : ℤ, Q.blk i₀ k ≠ 0`, `infComm (physInfH n lam) Q = 0`), we have `InFiveFamilies n lam`! -/
theorem infinite_conserved_charge_implies_inFiveFamilies (n k : ℕ) (hn : 1 ≤ n) (hk : 3 ≤ k)
    (lam : Fin (n + 1) → ℝ) (hnc : NonconstantSpec lam) (Q : InfOp n)
    (hQ_range : Q.HasRange k) (hQ_top : ∃ i₀ : ℤ, Q.blk i₀ k ≠ 0)
    (hcomm : infComm (physInfH n lam) Q = 0) :
    InFiveFamilies n lam := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  have htop_eq : ∀ i : ℤ, opR n lam (Q.blk i (m + 2)) = opL n lam (Q.blk (i + 1) (m + 2)) := by
    intro i
    have h0 : (infComm (physInfH n lam) Q).blk i (m + 3) = 0 := by rw [hcomm]; rfl
    rw [infComm_physInfH_blk_top hm lam Q hQ_range i] at h0
    exact (sub_eq_zero.mp h0).symm
  rcases top_block_rigidity_int hn lam hnc m (fun i => Q.blk i (m + 2))
    (fun i => Q.exact i (m + 2)) htop_eq with ⟨c, hc⟩
  have hc_ne : c ≠ 0 := by
    rcases hQ_top with ⟨i₀, hi₀⟩
    intro hc0; apply hi₀; rw [hc i₀, hc0, zero_smul]
  have hsub_eq : ∀ i : ℤ,
      opL n lam (c⁻¹ • Q.blk (i + 1) (m + 1)) - opR n lam (c⁻¹ • Q.blk i (m + 1)) =
      projExactBlock (m + 2) (F_sum n lam m) := by
    intro i
    have h0 : (infComm (physInfH n lam) Q).blk i (m + 2) = 0 := by rw [hcomm]; rfl
    rw [infComm_physInfH_blk_sub hm lam Q hQ_range c hc i] at h0
    have h1 := sub_eq_zero.mp h0
    rw [opL_smul, opR_smul, ← smul_sub, h1, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  rcases hokkyo_descent_to_range3 hn lam hnc m hm
    ⟨fun i : ℤ => c⁻¹ • Q.blk i (m + 1),
     fun i => by
       cases m with
       | zero => omega
       | succ m' =>
         exact ⟨by rw [trLeft_smul, (Q.exact i (m' + 2)).1, smul_zero],
                by rw [trRight_smul, (Q.exact i (m' + 2)).2, smul_zero]⟩,
     hsub_eq⟩ with ⟨q3, hq3_tr, hq3_eq⟩
  exact range3_eq_implies_inFiveFamilies hn lam hnc q3 hq3_tr hq3_eq

/-- **Unconditional Physical Corollary 2 on the Infinite Chain `ℤ`** (Full Equivalence):
for every spin `n ≥ 1` and every nonconstant real `SU(2)`-invariant `lam`:
1. **(Necessity, closes `E02-Htest` on `ℤ`)**: existence of ANY exact-range `k`-local (`k ≥ 3`)
   conserved charge `Q : InfOp n` (arbitrary site dependence) implies `InFiveFamilies n lam`.
2. **(Sufficiency, closes `E02-Hboost` on `ℤ`)**: `InFiveFamilies n lam` implies the infinite
   hierarchy `physBoostQ n lam m` of translation-invariant, strictly range-`(m+2)`, conserved,
   mutually commuting charges on `ℤ`. -/
theorem corollary2_physical_infinite (n : ℕ) (hn : 1 ≤ n)
    (lam : Fin (n + 1) → ℝ) (hnc : NonconstantSpec lam) :
    ((∃ (k : ℕ) (Q : InfOp n),
        3 ≤ k ∧ Q.HasRange k ∧ (∃ i₀ : ℤ, Q.blk i₀ k ≠ 0) ∧
        infComm (physInfH n lam) Q = 0) →
      InFiveFamilies n lam) ∧
    (InFiveFamilies n lam →
      (∀ m, IsTransInv (physBoostQ n lam m)) ∧
      (∀ m, (physBoostQ n lam m).HasRange (m + 2)) ∧
      (∀ m, (physBoostQ n lam m).blk 0 (m + 2) ≠ 0) ∧
      (∀ m, infComm (physInfH n lam) (physBoostQ n lam m) = 0) ∧
      (∀ m₁ m₂, infComm (physBoostQ n lam m₁) (physBoostQ n lam m₂) = 0)) :=
  ⟨fun ⟨k, Q, hk, hR, htop, hcomm⟩ =>
      infinite_conserved_charge_implies_inFiveFamilies n k hn hk lam hnc Q hR htop hcomm,
   fun hfam => hokkyo_theorem1_physical n hn lam hnc hfam⟩

end AllSpin
