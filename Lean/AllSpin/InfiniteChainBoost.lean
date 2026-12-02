import AllSpin.EndpointInjectivity

/-!
# Infinite-Chain Local Operator Algebra, Boost Operator, and Hokkyo's Theorem 1 (E02-Hboost)

This module constructs the concrete physical spin-`S` (`n = 2S`) contiguous-block local
operator algebra on `ℤ` and on periodic rings `ZMod N`, proves the canonical endpoint-traceless
decomposition and finite-ring correspondence (Hokkyo `arXiv:2508.20713v5`, Section III &
Appendix A), and proves Hokkyo's Theorem 1, Corollary 2, and Proposition 10 unconditionally
for every Hamiltonian in `InFiveFamilies n lam`:

* `block_canon_decomp`: every finite-window operator `M : BlockOp n L` decomposes canonically
  into its scalar part plus a sum of endpoint-traceless contiguous-block operators.
* `ring_exact_range_unique`: on a periodic ring `ZMod N` with `2 * r ≤ N`, a sum of
  endpoint-traceless operators of range `≤ r` vanishes iff every term vanishes.
* `InfOp n`, `infComm`, `boostOp`: the concrete infinite-chain local operator algebra on `ℤ`
  with its Lie bracket (antisymmetry, Jacobi identity, range bound) and physical boost
  operator `B[Φ] = ∑_{i ∈ ℤ} i · Φ_i`.
* `toRing_infComm`, `toRing_injective`: exact finite-ring correspondence `[Φ, Ψ]_[N] = [Φ_[N], Ψ_[N]]`
  for `N ≥ 2 * (r(Φ) + r(Ψ)) + 2`.
* `hokkyo_theorem1_physical`, `hokkyo_corollary2_physical`: for every `lam` in
  `InFiveFamilies n lam`, the boost hierarchy `physBoostQ n lam m` (`m ≥ 0`) on `ℤ` and on
  every periodic ring `N ≥ 2 * (m + 2) + 2` is conserved, mutually commuting, and has exact
  range `m + 2` (nonzero leading `(m + 2)`-site block `Δ_{m+2}`).
-/

open Matrix BigOperators

namespace AllSpin

/-! ### 1. Contiguous-Block Local Operator Algebra `BlockOp n k` -/

/-- Basis states on a contiguous block of `k` spin-`S` (`n = 2S`) sites. -/
abbrev BlockState (n k : ℕ) := Fin k → Fin (n + 1)

/-- Matrix algebra on a contiguous block of `k` spin-`S` sites. -/
abbrev BlockOp (n k : ℕ) := Matrix (BlockState n k) (BlockState n k) ℂ

/-- Embed a `k`-site block operator `A` at offset `r` inside an `m`-site block (`r + k ≤ m`). -/
def liftBlock {n k m : ℕ} (r : ℕ) (hr : r + k ≤ m) (A : BlockOp n k) : BlockOp n m :=
  Matrix.of fun σ τ =>
    if ∀ j : Fin m, ¬ (r ≤ j.val ∧ j.val < r + k) → σ j = τ j then
      A (fun t : Fin k => σ ⟨r + t.val, by omega⟩) (fun t : Fin k => τ ⟨r + t.val, by omega⟩)
    else 0

lemma liftBlock_zero {n k m : ℕ} (r : ℕ) (hr : r + k ≤ m) :
    liftBlock r hr (0 : BlockOp n k) = 0 := by
  ext σ τ; simp [liftBlock]

lemma liftBlock_add {n k m : ℕ} (r : ℕ) (hr : r + k ≤ m) (A B : BlockOp n k) :
    liftBlock r hr (A + B) = liftBlock r hr A + liftBlock r hr B := by
  ext σ τ; simp only [liftBlock, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

lemma liftBlock_sub {n k m : ℕ} (r : ℕ) (hr : r + k ≤ m) (A B : BlockOp n k) :
    liftBlock r hr (A - B) = liftBlock r hr A - liftBlock r hr B := by
  ext σ τ; simp only [liftBlock, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma liftBlock_neg {n k m : ℕ} (r : ℕ) (hr : r + k ≤ m) (A : BlockOp n k) :
    liftBlock r hr (-A) = -liftBlock r hr A := by
  ext σ τ; simp only [liftBlock, Matrix.of_apply, Matrix.neg_apply]; split_ifs <;> simp

lemma liftBlock_smul {n k m : ℕ} (r : ℕ) (hr : r + k ≤ m) (c : ℂ) (A : BlockOp n k) :
    liftBlock r hr (c • A) = c • liftBlock r hr A := by
  ext σ τ; simp only [liftBlock, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma liftBlock_sum {n k m : ℕ} {ι : Type*} (s : Finset ι) (r : ℕ) (hr : r + k ≤ m)
    (f : ι → BlockOp n k) :
    liftBlock r hr (∑ x ∈ s, f x) = ∑ x ∈ s, liftBlock r hr (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftBlock_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, liftBlock_add, ih, Finset.sum_insert ha]

lemma liftBlock_one {n k m : ℕ} (r : ℕ) (hr : r + k ≤ m) :
    liftBlock r hr (1 : BlockOp n k) = (1 : BlockOp n m) := by
  ext σ τ
  simp only [liftBlock, Matrix.of_apply, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h; simp
  · rw [if_neg h]
    by_cases hout : ∀ j : Fin m, ¬ (r ≤ j.val ∧ j.val < r + k) → σ j = τ j
    · rw [if_pos hout, if_neg]
      intro hin; apply h; funext j
      by_cases hj : r ≤ j.val ∧ j.val < r + k
      · have := congr_fun hin ⟨j.val - r, by omega⟩
        have hmk : (⟨r + (j.val - r), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        simpa [hmk] using this
      · exact hout j hj
    · rw [if_neg hout]

lemma liftBlock_self {n m : ℕ} (A : BlockOp n m) :
    liftBlock 0 (by omega : 0 + m ≤ m) A = A := by
  ext σ τ
  simp only [liftBlock, Matrix.of_apply, Nat.zero_add]
  have hout : ∀ j : Fin m, ¬ (0 ≤ j.val ∧ j.val < m) → σ j = τ j := fun j hj => by
    exfalso; exact hj ⟨Nat.zero_le _, j.isLt⟩
  rw [if_pos hout]

lemma liftBlock_comp {n k m p : ℕ} (r1 : ℕ) (hr1 : r1 + k ≤ m) (r2 : ℕ) (hr2 : r2 + m ≤ p)
    (A : BlockOp n k) :
    liftBlock r2 hr2 (liftBlock r1 hr1 A) = liftBlock (r2 + r1) (by omega) A := by
  ext σ τ
  simp only [liftBlock, Matrix.of_apply]
  by_cases h1 : ∀ j : Fin p, ¬ (r2 ≤ j.val ∧ j.val < r2 + m) → σ j = τ j
  · rw [if_pos h1]
    by_cases h2 : ∀ j : Fin m, ¬ (r1 ≤ j.val ∧ j.val < r1 + k) →
        σ ⟨r2 + j.val, by omega⟩ = τ ⟨r2 + j.val, by omega⟩
    · rw [if_pos h2, if_pos]
      · congr 1 <;> (funext t; congr 1; exact Fin.ext (by dsimp; omega))
      · intro j hj
        by_cases hm : r2 ≤ j.val ∧ j.val < r2 + m
        · have := h2 ⟨j.val - r2, by omega⟩ (by dsimp; omega)
          have hmk : (⟨r2 + (j.val - r2), by omega⟩ : Fin p) = j := Fin.ext (by dsimp; omega)
          simpa [hmk] using this
        · exact h1 j hm
    · rw [if_neg h2, if_neg]
      intro hall; apply h2; intro j hj
      exact hall ⟨r2 + j.val, by omega⟩ (by dsimp; omega)
  · rw [if_neg h1, if_neg]
    intro hall; apply h1; intro j hj
    exact hall j (by omega)

lemma liftBlock_mul {n k m : ℕ} (r : ℕ) (hr : r + k ≤ m) (A B : BlockOp n k) :
    liftBlock r hr (A * B) = liftBlock r hr A * liftBlock r hr B := by
  ext σ τ
  simp only [liftBlock, Matrix.of_apply, Matrix.mul_apply]
  by_cases hout : ∀ j : Fin m, ¬ (r ≤ j.val ∧ j.val < r + k) → σ j = τ j
  · rw [if_pos hout]
    let emb : BlockState n k → BlockState n m := fun u j =>
      if h : r ≤ j.val ∧ j.val < r + k then u ⟨j.val - r, by omega⟩ else σ j
    have hemb_inj : Function.Injective emb := by
      intro u v huv; funext t
      have := congr_fun huv ⟨r + t.val, by omega⟩
      dsimp [emb] at this
      rw [dif_pos (by omega), dif_pos (by omega)] at this
      have hmk : (⟨r + t.val - r, by omega⟩ : Fin k) = t := Fin.ext (by dsimp; omega)
      simpa [hmk] using this
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun x _ y _ h => hemb_inj h)]
      apply Finset.sum_congr rfl; intro u _
      have h1 : ∀ j : Fin m, ¬ (r ≤ j.val ∧ j.val < r + k) → σ j = emb u j := fun j hj => by
        dsimp [emb]; rw [dif_neg hj]
      have h2 : ∀ j : Fin m, ¬ (r ≤ j.val ∧ j.val < r + k) → emb u j = τ j := fun j hj => by
        dsimp [emb]; rw [dif_neg hj]; exact hout j hj
      rw [if_pos h1, if_pos h2]
      have hrestrict : (fun t : Fin k => emb u ⟨r + t.val, by omega⟩) = u := by
        funext t; dsimp [emb]; rw [dif_pos (by omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [hrestrict]
    · intro ρ _ hρ
      by_cases h1 : ∀ j : Fin m, ¬ (r ≤ j.val ∧ j.val < r + k) → σ j = ρ j
      · exfalso; apply hρ; rw [Finset.mem_image]
        refine ⟨fun t => ρ ⟨r + t.val, by omega⟩, Finset.mem_univ _, ?_⟩
        funext j; dsimp [emb]
        by_cases hj : r ≤ j.val ∧ j.val < r + k
        · rw [dif_pos hj]; congr 1; exact Fin.ext (by dsimp; omega)
        · rw [dif_neg hj]; exact h1 j hj
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hout]
    symm; apply Finset.sum_eq_zero; intro ρ _
    by_cases h1 : ∀ j : Fin m, ¬ (r ≤ j.val ∧ j.val < r + k) → σ j = ρ j
    · rw [if_pos h1, if_neg]
      · simp
      · intro h2; apply hout; intro j hj; exact (h1 j hj).trans (h2 j hj)
    · rw [if_neg h1, zero_mul]

lemma liftBlock_comm_disjoint {n k1 k2 m : ℕ} (r1 r2 : ℕ) (hr1 : r1 + k1 ≤ m) (hr2 : r2 + k2 ≤ m)
    (hdisj : r1 + k1 ≤ r2 ∨ r2 + k2 ≤ r1) (A : BlockOp n k1) (B : BlockOp n k2) :
    comm (liftBlock r1 hr1 A) (liftBlock r2 hr2 B) = 0 := by
  have hmul : liftBlock r1 hr1 A * liftBlock r2 hr2 B = liftBlock r2 hr2 B * liftBlock r1 hr1 A := by
    ext σ τ
    simp only [Matrix.mul_apply, liftBlock, Matrix.of_apply]
    let mid1 : BlockState n m := fun j =>
      if r1 ≤ j.val ∧ j.val < r1 + k1 then τ j else σ j
    let mid2 : BlockState n m := fun j =>
      if r2 ≤ j.val ∧ j.val < r2 + k2 then τ j else σ j
    have hdisj_pt : ∀ j : Fin m, ¬ ((r1 ≤ j.val ∧ j.val < r1 + k1) ∧ (r2 ≤ j.val ∧ j.val < r2 + k2)) := by
      intro j ⟨h1, h2⟩; omega
    have hL : ∀ ρ : BlockState n m, ρ ≠ mid1 →
        (if ∀ j : Fin m, ¬ (r1 ≤ j.val ∧ j.val < r1 + k1) → σ j = ρ j then
          A (fun t => σ ⟨r1 + t.val, by omega⟩) (fun t => ρ ⟨r1 + t.val, by omega⟩) else 0) *
        (if ∀ j : Fin m, ¬ (r2 ≤ j.val ∧ j.val < r2 + k2) → ρ j = τ j then
          B (fun t => ρ ⟨r2 + t.val, by omega⟩) (fun t => τ ⟨r2 + t.val, by omega⟩) else 0) = 0 := by
      intro ρ hρ
      by_cases h1 : ∀ j : Fin m, ¬ (r1 ≤ j.val ∧ j.val < r1 + k1) → σ j = ρ j
      · by_cases h2 : ∀ j : Fin m, ¬ (r2 ≤ j.val ∧ j.val < r2 + k2) → ρ j = τ j
        · exfalso; apply hρ; funext j; dsimp [mid1]
          by_cases hj1 : r1 ≤ j.val ∧ j.val < r1 + k1
          · rw [if_pos hj1]; exact h2 j (fun hj2 => hdisj_pt j ⟨hj1, hj2⟩)
          · rw [if_neg hj1]; exact (h1 j hj1).symm
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    have hR : ∀ ρ : BlockState n m, ρ ≠ mid2 →
        (if ∀ j : Fin m, ¬ (r2 ≤ j.val ∧ j.val < r2 + k2) → σ j = ρ j then
          B (fun t => σ ⟨r2 + t.val, by omega⟩) (fun t => ρ ⟨r2 + t.val, by omega⟩) else 0) *
        (if ∀ j : Fin m, ¬ (r1 ≤ j.val ∧ j.val < r1 + k1) → ρ j = τ j then
          A (fun t => ρ ⟨r1 + t.val, by omega⟩) (fun t => τ ⟨r1 + t.val, by omega⟩) else 0) = 0 := by
      intro ρ hρ
      by_cases h1 : ∀ j : Fin m, ¬ (r2 ≤ j.val ∧ j.val < r2 + k2) → σ j = ρ j
      · by_cases h2 : ∀ j : Fin m, ¬ (r1 ≤ j.val ∧ j.val < r1 + k1) → ρ j = τ j
        · exfalso; apply hρ; funext j; dsimp [mid2]
          by_cases hj2 : r2 ≤ j.val ∧ j.val < r2 + k2
          · rw [if_pos hj2]; exact h2 j (fun hj1 => hdisj_pt j ⟨hj1, hj2⟩)
          · rw [if_neg hj2]; exact (h1 j hj2).symm
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    rw [Finset.sum_eq_single mid1 (fun ρ _ hρ => hL ρ hρ) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single mid2 (fun ρ _ hρ => hR ρ hρ) (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hout : ∀ j : Fin m, ¬ (r1 ≤ j.val ∧ j.val < r1 + k1) → ¬ (r2 ≤ j.val ∧ j.val < r2 + k2) → σ j = τ j
    · have hm1_1 : ∀ j : Fin m, ¬ (r1 ≤ j.val ∧ j.val < r1 + k1) → σ j = mid1 j := fun j hj => by
        dsimp [mid1]; rw [if_neg hj]
      have hm1_2 : ∀ j : Fin m, ¬ (r2 ≤ j.val ∧ j.val < r2 + k2) → mid1 j = τ j := fun j hj => by
        dsimp [mid1]; split_ifs with hj1
        · rfl
        · exact hout j hj1 hj
      have hm2_1 : ∀ j : Fin m, ¬ (r2 ≤ j.val ∧ j.val < r2 + k2) → σ j = mid2 j := fun j hj => by
        dsimp [mid2]; rw [if_neg hj]
      have hm2_2 : ∀ j : Fin m, ¬ (r1 ≤ j.val ∧ j.val < r1 + k1) → mid2 j = τ j := fun j hj => by
        dsimp [mid2]; split_ifs with hj2
        · rfl
        · exact hout j hj hj2
      rw [if_pos hm1_1, if_pos hm1_2, if_pos hm2_1, if_pos hm2_2]
      have hA1 : (fun t : Fin k1 => mid1 ⟨r1 + t.val, by omega⟩) = (fun t => τ ⟨r1 + t.val, by omega⟩) := by
        ext t; dsimp [mid1]; rw [if_pos (by omega)]
      have hB1 : (fun t : Fin k2 => mid1 ⟨r2 + t.val, by omega⟩) = (fun t => σ ⟨r2 + t.val, by omega⟩) := by
        ext t; dsimp [mid1]; rw [if_neg (by omega)]
      have hB2 : (fun t : Fin k2 => mid2 ⟨r2 + t.val, by omega⟩) = (fun t => τ ⟨r2 + t.val, by omega⟩) := by
        ext t; dsimp [mid2]; rw [if_pos (by omega)]
      have hA2 : (fun t : Fin k1 => mid2 ⟨r1 + t.val, by omega⟩) = (fun t => σ ⟨r1 + t.val, by omega⟩) := by
        ext t; dsimp [mid2]; rw [if_neg (by omega)]
      rw [hA1, hB1, hB2, hA2, mul_comm]
    · have hex : ∃ j : Fin m, ¬ (r1 ≤ j.val ∧ j.val < r1 + k1) ∧ ¬ (r2 ≤ j.val ∧ j.val < r2 + k2) ∧ σ j ≠ τ j := by
        by_contra h; apply hout; intro j hj1 hj2; by_contra hne; exact h ⟨j, hj1, hj2, hne⟩
      rcases hex with ⟨j, hj1, hj2, hne⟩
      have hn1 : ¬ ∀ j : Fin m, ¬ (r2 ≤ j.val ∧ j.val < r2 + k2) → mid1 j = τ j := by
        intro h; apply hne; have := h j hj2; dsimp [mid1] at this; rwa [if_neg hj1] at this
      have hn2 : ¬ ∀ j : Fin m, ¬ (r1 ≤ j.val ∧ j.val < r1 + k1) → mid2 j = τ j := by
        intro h; apply hne; have := h j hj1; dsimp [mid2] at this; rwa [if_neg hj2] at this
      rw [if_neg hn1, if_neg hn2, mul_zero, mul_zero]
  simp [comm, hmul]

/-! ### 2. Partial Traces, Conditional Expectations, and 2D Telescoping Canonical Decomposition -/

/-- Partial trace of `A : BlockOp n (k + 1)` over the leftmost site `0`. -/
def trLeft {n k : ℕ} (A : BlockOp n (k + 1)) : BlockOp n k :=
  Matrix.of fun σ τ => ∑ a : Fin (n + 1), A (Fin.cons a σ) (Fin.cons a τ)

/-- Partial trace of `A : BlockOp n (k + 1)` over the rightmost site `k`. -/
def trRight {n k : ℕ} (A : BlockOp n (k + 1)) : BlockOp n k :=
  Matrix.of fun σ τ => ∑ a : Fin (n + 1), A (Fin.snoc σ a) (Fin.snoc τ a)

/-- Normalized partial trace of `M : BlockOp n L` over all sites outside `[a, a + k - 1]`. -/
noncomputable def extractSub {n L : ℕ} (a k : ℕ) (h : a + k ≤ L) (M : BlockOp n L) : BlockOp n k :=
  let d : ℂ := ((n + 1 : ℕ) : ℂ)
  (d ^ (L - k))⁻¹ • Matrix.of fun σ τ =>
    ∑ env : BlockState n L,
      if (∀ t : Fin k, env ⟨a + t.val, by omega⟩ = 0) then
        M (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + k then σ ⟨j.val - a, by omega⟩ else env j)
          (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + k then τ ⟨j.val - a, by omega⟩ else env j)
      else 0

/-- Conditional expectation `P_{a, a+k-1}(M) = liftBlock a (extractSub a k h M)` on `BlockOp n L`. -/
noncomputable def condExpSub {n L : ℕ} (a k : ℕ) (h : a + k ≤ L) (M : BlockOp n L) : BlockOp n L :=
  liftBlock a h (extractSub a k h M)

/-- Scalar conditional expectation `P_∅(M) = (tr M / (n + 1)^L) • 1`. -/
noncomputable def condExpEmpty {n L : ℕ} (M : BlockOp n L) : BlockOp n L :=
  (((n + 1 : ℕ) : ℂ) ^ L)⁻¹ • (M.trace • (1 : BlockOp n L))

/-- Endpoint-traceless predicate for a `k`-site block operator:
* `k = 0`: `A = 0`;
* `k = 1`: `A.trace = 0`;
* `k ≥ 2`: `trLeft A = 0 ∧ trRight A = 0`. -/
def IsTracelessBlock {n : ℕ} : (k : ℕ) → BlockOp n k → Prop
  | 0, A => A = 0
  | 1, A => A.trace = 0
  | _ + 2, A => trLeft A = 0 ∧ trRight A = 0

/-- Strip left endpoint trace from a `(k + 1)`-site operator. -/
noncomputable def stripLeft {n k : ℕ} (A : BlockOp n (k + 1)) : BlockOp n (k + 1) :=
  A - (((n + 1 : ℕ) : ℂ))⁻¹ • liftBlock 1 (by omega) (trLeft A)

/-- Strip right endpoint trace from a `(k + 1)`-site operator. -/
noncomputable def stripRight {n k : ℕ} (A : BlockOp n (k + 1)) : BlockOp n (k + 1) :=
  A - (((n + 1 : ℕ) : ℂ))⁻¹ • liftBlock 0 (by omega) (trRight A)

/-- Canonical projection onto endpoint-traceless `k`-site operators. -/
noncomputable def projExactBlock {n : ℕ} : (k : ℕ) → BlockOp n k → BlockOp n k
  | 0, _ => 0
  | 1, A => A - (((n + 1 : ℕ) : ℂ))⁻¹ • (A.trace • (1 : BlockOp n 1))
  | _ + 2, A => stripLeft (stripRight A)

/-- Exact-range component of `M : BlockOp n L` on subblock `[a, a + k - 1]`. -/
noncomputable def exactSub {n L : ℕ} (a k : ℕ) (h : a + k ≤ L) (M : BlockOp n L) : BlockOp n k :=
  projExactBlock k (extractSub a k h M)

private lemma nat_succ_cast_ne_zero (n : ℕ) : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n

lemma trLeft_zero {n k : ℕ} : trLeft (0 : BlockOp n (k + 1)) = 0 := by
  ext σ τ; simp [trLeft]

lemma trRight_zero {n k : ℕ} : trRight (0 : BlockOp n (k + 1)) = 0 := by
  ext σ τ; simp [trRight]

lemma trLeft_add {n k : ℕ} (A B : BlockOp n (k + 1)) :
    trLeft (A + B) = trLeft A + trLeft B := by
  ext σ τ; simp [trLeft, Finset.sum_add_distrib]

lemma trRight_add {n k : ℕ} (A B : BlockOp n (k + 1)) :
    trRight (A + B) = trRight A + trRight B := by
  ext σ τ; simp [trRight, Finset.sum_add_distrib]

lemma trLeft_sub {n k : ℕ} (A B : BlockOp n (k + 1)) :
    trLeft (A - B) = trLeft A - trLeft B := by
  ext σ τ; simp [trLeft, Finset.sum_sub_distrib]

lemma trRight_sub {n k : ℕ} (A B : BlockOp n (k + 1)) :
    trRight (A - B) = trRight A - trRight B := by
  ext σ τ; simp [trRight, Finset.sum_sub_distrib]

lemma trLeft_smul {n k : ℕ} (c : ℂ) (A : BlockOp n (k + 1)) :
    trLeft (c • A) = c • trLeft A := by
  ext σ τ; simp [trLeft, Finset.mul_sum]

lemma trRight_smul {n k : ℕ} (c : ℂ) (A : BlockOp n (k + 1)) :
    trRight (c • A) = c • trRight A := by
  ext σ τ; simp [trRight, Finset.mul_sum]

lemma trLeft_liftBlock_one {n k : ℕ} (B : BlockOp n k) :
    trLeft (liftBlock 1 (by omega : 1 + k ≤ k + 1) B) = ((n + 1 : ℕ) : ℂ) • B := by
  ext σ τ
  simp only [trLeft, liftBlock, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ a : Fin (n + 1),
      (if ∀ j : Fin (k + 1), ¬ (1 ≤ j.val ∧ j.val < 1 + k) → (Fin.cons a σ : BlockState n (k + 1)) j = (Fin.cons a τ : BlockState n (k + 1)) j then
        B (fun t : Fin k => (Fin.cons a σ : BlockState n (k + 1)) ⟨1 + t.val, by omega⟩)
          (fun t : Fin k => (Fin.cons a τ : BlockState n (k + 1)) ⟨1 + t.val, by omega⟩) else 0) = B σ τ := by
    intro a
    rw [if_pos]
    · have hfn : ∀ (u : BlockState n k),
          (fun t : Fin k => (Fin.cons a u : BlockState n (k + 1)) ⟨1 + t.val, by omega⟩) = u := by
        intro u; funext t
        have hidx : (⟨1 + t.val, by omega⟩ : Fin (k + 1)) = t.succ := Fin.ext (by simp; omega)
        rw [hidx, Fin.cons_succ]
      rw [hfn σ, hfn τ]
    · intro j hj
      have hj0 : j = 0 := Fin.ext (by change j.val = 0; have := j.isLt; omega)
      subst hj0; simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma trRight_liftBlock_zero {n k : ℕ} (B : BlockOp n k) :
    trRight (liftBlock 0 (by omega : 0 + k ≤ k + 1) B) = ((n + 1 : ℕ) : ℂ) • B := by
  ext σ τ
  simp only [trRight, liftBlock, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ a : Fin (n + 1),
      (if ∀ j : Fin (k + 1), ¬ (0 ≤ j.val ∧ j.val < 0 + k) → (Fin.snoc σ a : BlockState n (k + 1)) j = (Fin.snoc τ a : BlockState n (k + 1)) j then
        B (fun t : Fin k => (Fin.snoc σ a : BlockState n (k + 1)) ⟨0 + t.val, by omega⟩)
          (fun t : Fin k => (Fin.snoc τ a : BlockState n (k + 1)) ⟨0 + t.val, by omega⟩) else 0) = B σ τ := by
    intro a
    rw [if_pos]
    · have hfn : ∀ (u : BlockState n k),
          (fun t : Fin k => (Fin.snoc u a : BlockState n (k + 1)) ⟨0 + t.val, by omega⟩) = u := by
        intro u; funext t
        have hidx : (⟨0 + t.val, by omega⟩ : Fin (k + 1)) = t.castSucc := Fin.ext (by simp)
        rw [hidx, Fin.snoc_castSucc]
      rw [hfn σ, hfn τ]
    · intro j hj
      have hjk : j = Fin.last k := by ext; simp; omega
      subst hjk; simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma trLeft_stripLeft {n k : ℕ} (A : BlockOp n (k + 1)) :
    trLeft (stripLeft A) = 0 := by
  simp only [stripLeft, trLeft_sub, trLeft_smul, trLeft_liftBlock_one, smul_smul,
    inv_mul_cancel₀ (nat_succ_cast_ne_zero n), one_smul, sub_self]

lemma trRight_stripRight {n k : ℕ} (A : BlockOp n (k + 1)) :
    trRight (stripRight A) = 0 := by
  simp only [stripRight, trRight_sub, trRight_smul, trRight_liftBlock_zero, smul_smul,
    inv_mul_cancel₀ (nat_succ_cast_ne_zero n), one_smul, sub_self]

lemma stripLeft_liftBlock_one {n k : ℕ} (B : BlockOp n k) :
    stripLeft (liftBlock 1 (by omega : 1 + k ≤ k + 1) B) = 0 := by
  simp only [stripLeft, trLeft_liftBlock_one, liftBlock_smul, smul_smul,
    inv_mul_cancel₀ (nat_succ_cast_ne_zero n), one_smul, sub_self]

lemma stripRight_liftBlock_zero {n k : ℕ} (B : BlockOp n k) :
    stripRight (liftBlock 0 (by omega : 0 + k ≤ k + 1) B) = 0 := by
  simp only [stripRight, trRight_liftBlock_zero, liftBlock_smul, smul_smul,
    inv_mul_cancel₀ (nat_succ_cast_ne_zero n), one_smul, sub_self]

lemma trRight_liftBlock_one {n k : ℕ} (B : BlockOp n (k + 1)) :
    trRight (liftBlock 1 (by omega : 1 + (k + 1) ≤ k + 2) B) =
    liftBlock 1 (by omega : 1 + k ≤ k + 1) (trRight B) := by
  ext σ τ
  simp only [trRight, liftBlock, Matrix.of_apply]
  by_cases h0 : σ 0 = τ 0
  · rw [if_pos]
    · apply Finset.sum_congr rfl; intro a _
      rw [if_pos]
      · have hfn : ∀ (u : BlockState n (k + 1)),
            (fun t : Fin (k + 1) => (Fin.snoc u a : BlockState n (k + 2)) ⟨1 + t.val, by omega⟩) =
            Fin.snoc (fun t : Fin k => u ⟨1 + t.val, by omega⟩) a := by
          intro u; funext t
          cases t using Fin.lastCases with
          | last =>
            have h1 : (⟨1 + (Fin.last k).val, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) :=
              Fin.ext (by simp; omega)
            rw [h1, Fin.snoc_last, Fin.snoc_last]
          | cast i =>
            have h1 : (⟨1 + i.castSucc.val, by omega⟩ : Fin (k + 2)) = Fin.castSucc ⟨1 + i.val, by omega⟩ := rfl
            rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
        rw [hfn σ, hfn τ]
      · intro j hj
        have hj0 : j = 0 := Fin.ext (by dsimp; omega)
        subst hj0
        have : (0 : Fin (k + 2)) = Fin.castSucc 0 := rfl
        rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, h0]
    · intro j hj
      have hj0 : j = 0 := Fin.ext (by dsimp; omega)
      subst hj0; exact h0
  · rw [if_neg]
    · apply Finset.sum_eq_zero; intro a _
      rw [if_neg]; intro hall; apply h0
      have h1 := hall 0 (by simp)
      have h0c : (0 : Fin (k + 2)) = Fin.castSucc 0 := rfl
      rw [h0c, Fin.snoc_castSucc, Fin.snoc_castSucc] at h1
      exact h1
    · intro hall; exact h0 (hall 0 (by simp))

lemma trRight_stripLeft {n k : ℕ} (A : BlockOp n (k + 2)) :
    trRight (stripLeft A) = stripLeft (trRight A) := by
  simp only [stripLeft, trRight_sub, trRight_smul, trRight_liftBlock_one]
  congr 2; congr 1
  ext σ τ
  simp only [trRight, trLeft, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  have hcs : ∀ (u : BlockState n k),
      (Fin.cons a (Fin.snoc u b : BlockState n (k + 1)) : BlockState n (k + 2)) =
      Fin.snoc (Fin.cons a u : BlockState n (k + 1)) b := by
    intro u; funext j; cases j using Fin.cases with
    | zero =>
      have : (0 : Fin (k + 2)) = Fin.castSucc 0 := rfl
      rw [this, Fin.snoc_castSucc]; simp
    | succ i =>
      cases i using Fin.lastCases with
      | last =>
        have h1 : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
        rw [Fin.cons_succ, Fin.snoc_last, h1, Fin.snoc_last]
      | cast t =>
        have h1 : t.castSucc.succ = t.succ.castSucc := rfl
        rw [Fin.cons_succ, Fin.snoc_castSucc, h1, Fin.snoc_castSucc, Fin.cons_succ]
  rw [hcs σ, hcs τ]

lemma projExactBlock_isTraceless {n : ℕ} (k : ℕ) (A : BlockOp n k) :
    IsTracelessBlock k (projExactBlock k A) := by
  match k with
  | 0 => rfl
  | 1 =>
    simp only [IsTracelessBlock, projExactBlock, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, pow_one]
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := nat_succ_cast_ne_zero n
    field_simp [hne]; ring
  | m + 2 =>
    refine ⟨trLeft_stripLeft _, ?_⟩
    change trRight (stripLeft (stripRight A)) = 0
    rw [trRight_stripLeft, trRight_stripRight]
    simp [stripLeft, trLeft_zero, liftBlock_zero]

lemma projExactBlock_eq_self {n : ℕ} (k : ℕ) (A : BlockOp n k) (hA : IsTracelessBlock k A) :
    projExactBlock k A = A := by
  match k with
  | 0 => exact hA.symm
  | 1 =>
    change A - (((n + 1 : ℕ) : ℂ))⁻¹ • (A.trace • (1 : BlockOp n 1)) = A
    have htr : A.trace = 0 := hA
    rw [htr, zero_smul, smul_zero, sub_zero]
  | m + 2 =>
    rcases hA with ⟨hL, hR⟩
    simp only [projExactBlock, stripRight, hR, liftBlock_zero, smul_zero, sub_zero,
      stripLeft, hL]

lemma projExactBlock_zero {n : ℕ} (k : ℕ) : projExactBlock k (0 : BlockOp n k) = 0 := by
  match k with
  | 0 => rfl
  | 1 => simp [projExactBlock]
  | m + 2 => simp [projExactBlock, stripLeft, stripRight, trLeft_zero, trRight_zero, liftBlock_zero]

lemma projExactBlock_add {n : ℕ} (k : ℕ) (A B : BlockOp n k) :
    projExactBlock k (A + B) = projExactBlock k A + projExactBlock k B := by
  match k with
  | 0 => simp [projExactBlock]
  | 1 =>
    simp only [projExactBlock, Matrix.trace_add, add_smul, smul_add]
    abel
  | m + 2 =>
    simp only [projExactBlock, stripLeft, stripRight, trLeft_add, trRight_add, trLeft_sub,
      trLeft_smul, liftBlock_add, liftBlock_sub, liftBlock_smul, smul_add, smul_sub]
    abel

lemma projExactBlock_sub {n : ℕ} (k : ℕ) (A B : BlockOp n k) :
    projExactBlock k (A - B) = projExactBlock k A - projExactBlock k B := by
  match k with
  | 0 => simp [projExactBlock]
  | 1 =>
    simp only [projExactBlock, Matrix.trace_sub, sub_smul, smul_sub]
    abel
  | m + 2 =>
    simp only [projExactBlock, stripLeft, stripRight, trLeft_sub, trRight_sub,
      trLeft_smul, liftBlock_sub, liftBlock_smul, smul_sub]
    abel

lemma projExactBlock_smul {n : ℕ} (k : ℕ) (c : ℂ) (A : BlockOp n k) :
    projExactBlock k (c • A) = c • projExactBlock k A := by
  match k with
  | 0 => simp [projExactBlock]
  | 1 =>
    simp only [projExactBlock, Matrix.trace_smul, smul_eq_mul, smul_sub, smul_smul]
    congr 2; ring
  | m + 2 =>
    simp only [projExactBlock, stripLeft, stripRight, trRight_smul, liftBlock_smul,
      smul_sub, trLeft_sub, trLeft_smul, liftBlock_sub, smul_smul]
    congr 1
    · congr 1; congr 1; ring
    · congr 1 <;> (congr 1; ring)

lemma projExactBlock_liftBlock_one {n k : ℕ} (B : BlockOp n (k + 1)) :
    projExactBlock (k + 2) (liftBlock 1 (by omega : 1 + (k + 1) ≤ k + 2) B) = 0 := by
  have h1 : stripRight (liftBlock 1 (by omega : 1 + (k + 1) ≤ k + 2) B) =
      liftBlock 1 (by omega : 1 + (k + 1) ≤ k + 2) (stripRight B) := by
    simp only [stripRight, trRight_liftBlock_one, liftBlock_sub, liftBlock_smul, liftBlock_comp]
  change stripLeft (stripRight (liftBlock 1 (by omega : 1 + (k + 1) ≤ k + 2) B)) = 0
  rw [h1]
  exact stripLeft_liftBlock_one _

lemma projExactBlock_liftBlock_zero {n k : ℕ} (B : BlockOp n (k + 1)) :
    projExactBlock (k + 2) (liftBlock 0 (by omega : 0 + (k + 1) ≤ k + 2) B) = 0 := by
  simp only [projExactBlock, stripRight_liftBlock_zero, stripLeft, trLeft_zero, liftBlock_zero,
    smul_zero, sub_zero]

/-! #### Conditional expectation identities and 2D telescoping decomposition -/

lemma extractSub_zero {n L : ℕ} (a k : ℕ) (h : a + k ≤ L) :
    extractSub a k h (0 : BlockOp n L) = 0 := by
  ext σ τ; simp [extractSub]

lemma extractSub_add {n L : ℕ} (a k : ℕ) (h : a + k ≤ L) (M N : BlockOp n L) :
    extractSub a k h (M + N) = extractSub a k h M + extractSub a k h N := by
  ext σ τ
  simp only [extractSub, Matrix.smul_apply, Matrix.of_apply, Matrix.add_apply, smul_eq_mul]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro env _
  split_ifs <;> simp

lemma extractSub_sub {n L : ℕ} (a k : ℕ) (h : a + k ≤ L) (M N : BlockOp n L) :
    extractSub a k h (M - N) = extractSub a k h M - extractSub a k h N := by
  ext σ τ
  simp only [extractSub, Matrix.smul_apply, Matrix.of_apply, Matrix.sub_apply, smul_eq_mul]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; apply Finset.sum_congr rfl; intro env _
  split_ifs <;> simp

lemma extractSub_smul {n L : ℕ} (a k : ℕ) (h : a + k ≤ L) (c : ℂ) (M : BlockOp n L) :
    extractSub a k h (c • M) = c • extractSub a k h M := by
  ext σ τ
  simp only [extractSub, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hmul : (∑ env : BlockState n L,
      if ∀ t : Fin k, env ⟨a + t.val, by omega⟩ = 0 then
        c * M (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + k then σ ⟨j.val - a, by omega⟩ else env j)
              (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + k then τ ⟨j.val - a, by omega⟩ else env j)
      else 0) =
      c * ∑ env : BlockState n L,
      if ∀ t : Fin k, env ⟨a + t.val, by omega⟩ = 0 then
        M (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + k then σ ⟨j.val - a, by omega⟩ else env j)
          (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + k then τ ⟨j.val - a, by omega⟩ else env j)
      else 0 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro env _; split_ifs <;> simp
  rw [hmul]; ring

lemma extractSub_self {n L : ℕ} (M : BlockOp n L) :
    extractSub 0 L (by omega : 0 + L ≤ L) M = M := by
  ext σ τ
  simp only [extractSub, Nat.sub_self, pow_zero, inv_one, one_smul, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun _ => 0)]
  · rw [if_pos (fun _ => rfl)]
    have hfn : ∀ (u : BlockState n L),
        (fun j : Fin L => if hj : 0 ≤ j.val ∧ j.val < 0 + L then u ⟨j.val - 0, by omega⟩ else (0 : Fin (n + 1))) = u := by
      intro u; funext j; rw [dif_pos (by omega)]; rfl
    rw [hfn σ, hfn τ]
  · intro env _ hne
    rw [if_neg]; intro hall; apply hne; funext j
    have h0 := hall j
    have hmk : (⟨0 + j.val, by omega⟩ : Fin L) = j := Fin.ext (by simp)
    rw [hmk] at h0; exact h0
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma trLeft_extractSub {n L : ℕ} (a k : ℕ) (h : a + (k + 1) ≤ L) (M : BlockOp n L) :
    trLeft (extractSub a (k + 1) h M) =
    ((n + 1 : ℕ) : ℂ) • extractSub (a + 1) k (by omega) M := by
  ext σ τ
  simp only [trLeft, extractSub, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  have hpow : (((n + 1 : ℕ) : ℂ) ^ (L - (k + 1)))⁻¹ =
      ((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) ^ (L - k))⁻¹ := by
    have hk : L - k = (L - (k + 1)) + 1 := by omega
    rw [hk, pow_succ, mul_inv]
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := nat_succ_cast_ne_zero n
    field_simp [hne]
  rw [hpow, mul_assoc]; congr 1
  -- Bijection between (a : Fin (n+1), env with env[a..a+k] = 0) and (env' with env'[a+1..a+k] = 0)
  let put : Fin (n + 1) → BlockState n L → BlockState n L := fun x env j =>
    if j.val = a then x else env j
  let S0 : Finset (BlockState n L) := Finset.univ.filter (fun env => ∀ t : Fin (k + 1), env ⟨a + t.val, by omega⟩ = 0)
  let S1 : Finset (BlockState n L) := Finset.univ.filter (fun env => ∀ t : Fin k, env ⟨a + 1 + t.val, by omega⟩ = 0)
  have hLHS : (∑ x : Fin (n + 1), ∑ env : BlockState n L,
      if ∀ t : Fin (k + 1), env ⟨a + t.val, by omega⟩ = 0 then
        M (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + (k + 1) then (Fin.cons x σ : BlockState n (k + 1)) ⟨j.val - a, by omega⟩ else env j)
          (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + (k + 1) then (Fin.cons x τ : BlockState n (k + 1)) ⟨j.val - a, by omega⟩ else env j)
      else 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 1))) ×ˢ S0,
        M (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + (k + 1) then (Fin.cons p.1 σ : BlockState n (k + 1)) ⟨j.val - a, by omega⟩ else p.2 j)
          (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + (k + 1) then (Fin.cons p.1 τ : BlockState n (k + 1)) ⟨j.val - a, by omega⟩ else p.2 j) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_filter]
  have hRHS : (∑ env : BlockState n L,
      if ∀ t : Fin k, env ⟨a + 1 + t.val, by omega⟩ = 0 then
        M (fun j => if hj : a + 1 ≤ j.val ∧ j.val < a + 1 + k then σ ⟨j.val - (a + 1), by omega⟩ else env j)
          (fun j => if hj : a + 1 ≤ j.val ∧ j.val < a + 1 + k then τ ⟨j.val - (a + 1), by omega⟩ else env j)
      else 0) =
      ∑ env ∈ S1,
        M (fun j => if hj : a + 1 ≤ j.val ∧ j.val < a + 1 + k then σ ⟨j.val - (a + 1), by omega⟩ else env j)
          (fun j => if hj : a + 1 ≤ j.val ∧ j.val < a + 1 + k then τ ⟨j.val - (a + 1), by omega⟩ else env j) := by
    rw [← Finset.sum_filter]
  rw [hLHS, hRHS]
  congr 1
  refine Finset.sum_bij (fun p _ => put p.1 p.2) ?_ ?_ ?_ ?_
  · intro ⟨x, env⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, S0, S1, Finset.mem_filter] at hp ⊢
    intro t; dsimp [put]; rw [if_neg (by omega)]
    have hmk : (⟨a + 1 + t.val, by omega⟩ : Fin L) = ⟨a + (t.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hmk]; exact hp ⟨t.val + 1, by omega⟩
  · intro ⟨x1, env1⟩ hp1 ⟨x2, env2⟩ hp2 heq
    simp only [Finset.mem_product, Finset.mem_univ, true_and, S0, Finset.mem_filter] at hp1 hp2
    have hx : x1 = x2 := by
      have := congr_fun heq ⟨a, by omega⟩; dsimp [put] at this; simpa using this
    subst hx; congr 1; funext j
    by_cases hja : j.val = a
    · have hj : j = ⟨a + (0 : Fin (k + 1)).val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj, hp1 0, hp2 0]
    · have := congr_fun heq j; dsimp [put] at this; rwa [if_neg hja, if_neg hja] at this
  · intro env' henv'
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at henv'
    refine ⟨(env' ⟨a, by omega⟩, fun j => if j.val = a then 0 else env' j), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_univ, true_and, S0, Finset.mem_filter]
      intro t
      by_cases ht : t.val = 0
      · rw [if_pos (by omega)]
      · rw [if_neg (by omega)]
        have := henv' ⟨t.val - 1, by omega⟩
        have hmk : (⟨a + 1 + (t.val - 1), by omega⟩ : Fin L) = ⟨a + t.val, by omega⟩ := Fin.ext (by dsimp; omega)
        simpa [hmk] using this
    · funext j; dsimp [put]
      by_cases hja : j.val = a
      · rw [if_pos hja]; congr 1; exact Fin.ext (by dsimp; omega)
      · rw [if_neg hja, if_neg hja]
  · intro ⟨x, env⟩ _
    have hst : ∀ (u : BlockState n k),
        (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + (k + 1) then (Fin.cons x u : BlockState n (k + 1)) ⟨j.val - a, by omega⟩ else env j) =
        (fun j : Fin L => if hj : a + 1 ≤ j.val ∧ j.val < a + 1 + k then u ⟨j.val - (a + 1), by omega⟩ else put x env j) := by
      intro u; funext j; dsimp [put]
      by_cases hja : j.val = a
      · rw [dif_pos (by omega), dif_neg (by omega), if_pos hja]
        have hz : (⟨j.val - a, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by dsimp; omega)
        rw [hz, Fin.cons_zero]
      · by_cases hj : a + 1 ≤ j.val ∧ j.val < a + 1 + k
        · rw [dif_pos (by omega), dif_pos hj]
          have hs : (⟨j.val - a, by omega⟩ : Fin (k + 1)) = Fin.succ ⟨j.val - (a + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hs, Fin.cons_succ]
        · rw [dif_neg (by omega), dif_neg hj, if_neg hja]
    rw [hst σ, hst τ]

lemma trRight_extractSub {n L : ℕ} (a k : ℕ) (h : a + (k + 1) ≤ L) (M : BlockOp n L) :
    trRight (extractSub a (k + 1) h M) =
    ((n + 1 : ℕ) : ℂ) • extractSub a k (by omega) M := by
  ext σ τ
  simp only [trRight, extractSub, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  have hpow : (((n + 1 : ℕ) : ℂ) ^ (L - (k + 1)))⁻¹ =
      ((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) ^ (L - k))⁻¹ := by
    have hk : L - k = (L - (k + 1)) + 1 := by omega
    rw [hk, pow_succ, mul_inv]
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := nat_succ_cast_ne_zero n
    field_simp [hne]
  rw [hpow, mul_assoc]; congr 1
  let put : Fin (n + 1) → BlockState n L → BlockState n L := fun x env j =>
    if j.val = a + k then x else env j
  let S0 : Finset (BlockState n L) := Finset.univ.filter (fun env => ∀ t : Fin (k + 1), env ⟨a + t.val, by omega⟩ = 0)
  let S1 : Finset (BlockState n L) := Finset.univ.filter (fun env => ∀ t : Fin k, env ⟨a + t.val, by omega⟩ = 0)
  have hLHS : (∑ x : Fin (n + 1), ∑ env : BlockState n L,
      if ∀ t : Fin (k + 1), env ⟨a + t.val, by omega⟩ = 0 then
        M (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + (k + 1) then (Fin.snoc σ x : BlockState n (k + 1)) ⟨j.val - a, by omega⟩ else env j)
          (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + (k + 1) then (Fin.snoc τ x : BlockState n (k + 1)) ⟨j.val - a, by omega⟩ else env j)
      else 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 1))) ×ˢ S0,
        M (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + (k + 1) then (Fin.snoc σ p.1 : BlockState n (k + 1)) ⟨j.val - a, by omega⟩ else p.2 j)
          (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + (k + 1) then (Fin.snoc τ p.1 : BlockState n (k + 1)) ⟨j.val - a, by omega⟩ else p.2 j) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_filter]
  have hRHS : (∑ env : BlockState n L,
      if ∀ t : Fin k, env ⟨a + t.val, by omega⟩ = 0 then
        M (fun j => if hj : a ≤ j.val ∧ j.val < a + k then σ ⟨j.val - a, by omega⟩ else env j)
          (fun j => if hj : a ≤ j.val ∧ j.val < a + k then τ ⟨j.val - a, by omega⟩ else env j)
      else 0) =
      ∑ env ∈ S1,
        M (fun j => if hj : a ≤ j.val ∧ j.val < a + k then σ ⟨j.val - a, by omega⟩ else env j)
          (fun j => if hj : a ≤ j.val ∧ j.val < a + k then τ ⟨j.val - a, by omega⟩ else env j) := by
    rw [← Finset.sum_filter]
  rw [hLHS, hRHS]
  congr 1
  refine Finset.sum_bij (fun p _ => put p.1 p.2) ?_ ?_ ?_ ?_
  · intro ⟨x, env⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, S0, S1, Finset.mem_filter] at hp ⊢
    intro t; dsimp [put]; rw [if_neg (by omega)]
    exact hp ⟨t.val, by omega⟩
  · intro ⟨x1, env1⟩ hp1 ⟨x2, env2⟩ hp2 heq
    simp only [Finset.mem_product, Finset.mem_univ, true_and, S0, Finset.mem_filter] at hp1 hp2
    have hx : x1 = x2 := by
      have := congr_fun heq ⟨a + k, by omega⟩; dsimp [put] at this; simpa using this
    subst hx; congr 1; funext j
    by_cases hjak : j.val = a + k
    · have hj : j = ⟨a + k, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj, hp1 ⟨k, by omega⟩, hp2 ⟨k, by omega⟩]
    · have := congr_fun heq j; dsimp [put] at this; rwa [if_neg hjak, if_neg hjak] at this
  · intro env' henv'
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at henv'
    refine ⟨(env' ⟨a + k, by omega⟩, fun j => if j.val = a + k then 0 else env' j), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_univ, true_and, S0, Finset.mem_filter]
      intro t
      by_cases ht : t.val = k
      · rw [if_pos (by omega)]
      · rw [if_neg (by omega)]
        exact henv' ⟨t.val, by omega⟩
    · funext j; dsimp [put]
      by_cases hjak : j.val = a + k
      · rw [if_pos hjak]; congr 1; exact Fin.ext (by dsimp; omega)
      · rw [if_neg hjak, if_neg hjak]
  · intro ⟨x, env⟩ _
    have hst : ∀ (u : BlockState n k),
        (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + (k + 1) then (Fin.snoc u x : BlockState n (k + 1)) ⟨j.val - a, by omega⟩ else env j) =
        (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + k then u ⟨j.val - a, by omega⟩ else put x env j) := by
      intro u; funext j; dsimp [put]
      by_cases hjak : j.val = a + k
      · rw [dif_pos (by omega), dif_neg (by omega), if_pos hjak]
        have hl : (⟨j.val - a, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp; omega)
        rw [hl, Fin.snoc_last]
      · by_cases hj : a ≤ j.val ∧ j.val < a + k
        · rw [dif_pos (by omega), dif_pos hj]
          have hc : (⟨j.val - a, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨j.val - a, by omega⟩ := rfl
          rw [hc, Fin.snoc_castSucc]
        · rw [dif_neg (by omega), dif_neg hj, if_neg hjak]
    rw [hst σ, hst τ]

lemma trace_extractSub_one {n L : ℕ} (a : ℕ) (h : a + 1 ≤ L) (M : BlockOp n L) :
    (extractSub a 1 h M).trace = (((n + 1 : ℕ) : ℂ) ^ (L - 1))⁻¹ * M.trace := by
  simp only [Matrix.trace, Matrix.diag, extractSub, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [← Finset.mul_sum]; congr 1
  let put : Fin (n + 1) → BlockState n L → BlockState n L := fun x env j =>
    if j.val = a then x else env j
  let S0 : Finset (BlockState n L) := Finset.univ.filter (fun env => ∀ t : Fin 1, env ⟨a + t.val, by omega⟩ = 0)
  have hLHS : (∑ σ : BlockState n 1, ∑ env : BlockState n L,
      if ∀ t : Fin 1, env ⟨a + t.val, by omega⟩ = 0 then
        M (fun j => if hj : a ≤ j.val ∧ j.val < a + 1 then σ ⟨j.val - a, by omega⟩ else env j)
          (fun j => if hj : a ≤ j.val ∧ j.val < a + 1 then σ ⟨j.val - a, by omega⟩ else env j)
      else 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 1))) ×ˢ S0,
        M (put p.1 p.2) (put p.1 p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_bij (fun σ _ => σ 0) (fun _ _ => Finset.mem_univ _)
      (fun σ τ _ _ h => by funext i; fin_cases i; exact h)
      (fun x _ => ⟨fun _ => x, Finset.mem_univ _, rfl⟩) ?_
    intro σ _
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl; intro env _
    have hst : (fun j : Fin L => if hj : a ≤ j.val ∧ j.val < a + 1 then σ ⟨j.val - a, by omega⟩ else env j) =
        put (σ 0) env := by
      funext j; dsimp [put]; by_cases hja : j.val = a
      · rw [dif_pos (by omega), if_pos hja]; congr 1; exact Fin.ext (by dsimp; omega)
      · rw [dif_neg (by omega), if_neg hja]
    rw [hst]
  rw [hLHS]
  refine Finset.sum_bij (fun p _ => put p.1 p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro ⟨x1, env1⟩ hp1 ⟨x2, env2⟩ hp2 heq
    simp only [Finset.mem_product, Finset.mem_univ, true_and, S0, Finset.mem_filter] at hp1 hp2
    have hx : x1 = x2 := by
      have := congr_fun heq ⟨a, by omega⟩; dsimp [put] at this; simpa using this
    subst hx; congr 1; funext j
    by_cases hja : j.val = a
    · have hj : j = ⟨a + (0 : Fin 1).val, by omega⟩ := Fin.ext (by simp; omega)
      rw [hj, hp1 0, hp2 0]
    · have := congr_fun heq j; dsimp [put] at this; rwa [if_neg hja, if_neg hja] at this
  · intro env' _
    refine ⟨(env' ⟨a, by omega⟩, fun j => if j.val = a then 0 else env' j), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_univ, true_and, S0, Finset.mem_filter]
      intro t; fin_cases t; simp
    · funext j; dsimp [put]; by_cases hja : j.val = a
      · rw [if_pos hja]; congr 1; exact Fin.ext (by dsimp; omega)
      · rw [if_neg hja, if_neg hja]

lemma liftBlock_exactSub_one {n L : ℕ} (a : ℕ) (h : a + 1 ≤ L) (M : BlockOp n L) :
    liftBlock a h (exactSub a 1 h M) = condExpSub a 1 h M - condExpEmpty M := by
  simp only [exactSub, projExactBlock, liftBlock_sub, liftBlock_smul, liftBlock_one,
    condExpSub, condExpEmpty, trace_extractSub_one, smul_smul]
  have hpow : (((n + 1 : ℕ) : ℂ))⁻¹ * (((n + 1 : ℕ) : ℂ) ^ (L - 1))⁻¹ =
      (((n + 1 : ℕ) : ℂ) ^ L)⁻¹ := by
    have hL : L = (L - 1) + 1 := by omega
    conv_rhs => rw [hL, pow_succ, mul_inv]
    ring
  rw [← mul_assoc, hpow]

lemma liftBlock_exactSub_succ_succ {n L : ℕ} (a k : ℕ) (h : a + (k + 2) ≤ L) (M : BlockOp n L) :
    liftBlock a h (exactSub a (k + 2) h M) =
      condExpSub a (k + 2) h M - condExpSub (a + 1) (k + 1) (by omega) M
      - condExpSub a (k + 1) (by omega) M + condExpSub (a + 1) k (by omega) M := by
  simp only [exactSub, projExactBlock, stripLeft, stripRight, trLeft_sub, trLeft_smul,
    trLeft_extractSub, trRight_extractSub, liftBlock_sub, liftBlock_smul, liftBlock_comp,
    smul_smul, inv_mul_cancel₀ (nat_succ_cast_ne_zero n), one_smul]
  have htr : trLeft (liftBlock 0 (by omega : 0 + (k + 1) ≤ k + 2) (extractSub a (k + 1) (by omega) M)) =
      liftBlock 0 (by omega : 0 + k ≤ k + 1) (trLeft (extractSub a (k + 1) (by omega) M)) := by
    ext σ τ
    simp only [trLeft, liftBlock, Matrix.of_apply]
    by_cases hlast : σ (Fin.last k) = τ (Fin.last k)
    · rw [if_pos]
      · apply Finset.sum_congr rfl; intro x _
        rw [if_pos]
        · have hfn : ∀ (u : BlockState n (k + 1)),
              (fun t : Fin (k + 1) => (Fin.cons x u : BlockState n (k + 2)) ⟨0 + t.val, by omega⟩) =
              Fin.cons x (fun t : Fin k => u ⟨0 + t.val, by omega⟩) := by
            intro u; funext t; cases t using Fin.cases with
            | zero =>
              have h0 : (⟨0 + (0 : Fin (k + 1)).val, by omega⟩ : Fin (k + 2)) = 0 := Fin.ext (by simp)
              rw [h0, Fin.cons_zero, Fin.cons_zero]
            | succ i =>
              have h1 : (⟨0 + i.succ.val, by omega⟩ : Fin (k + 2)) = (⟨0 + i.val, by omega⟩ : Fin (k + 1)).succ :=
                Fin.ext (by simp)
              rw [h1, Fin.cons_succ, Fin.cons_succ]
          rw [hfn σ, hfn τ]
        · intro j hj
          have hjk : j = Fin.last (k + 1) := Fin.ext (by simp; omega)
          subst hjk; simpa [Fin.cons_succ] using hlast
      · intro j hj
        have hjk : j = Fin.last k := Fin.ext (by simp; omega)
        subst hjk; exact hlast
    · rw [if_neg]
      · apply Finset.sum_eq_zero; intro x _
        rw [if_neg]; intro hall; apply hlast
        have := hall (Fin.last (k + 1)) (by simp)
        simpa [Fin.cons_succ] using this
      · intro hall; exact hlast (hall (Fin.last k) (by simp))
  rw [htr, trLeft_extractSub, liftBlock_smul, liftBlock_smul, liftBlock_comp, smul_sub, smul_smul,
    smul_smul, inv_mul_cancel₀ (nat_succ_cast_ne_zero n), one_smul, one_smul]
  simp only [condExpSub, Nat.add_zero]
  abel

/-- **Canonical 2D Telescoping Decomposition**: every `M : BlockOp n L` (`L ≥ 1`) equals
`condExpEmpty M` plus the sum of `liftBlock a (exactSub a k _ M)` over all nonempty
contiguous subintervals `[a, a + k - 1] ⊆ [0, L - 1]`. -/
private lemma condExpSub_congr {n L a k1 k2 : ℕ} (hk : k1 = k2) (h1 : a + k1 ≤ L) (h2 : a + k2 ≤ L)
    (M : BlockOp n L) : condExpSub a k1 h1 M = condExpSub a k2 h2 M := by
  subst hk; rfl

private lemma liftBlock_exactSub_congr {n L a k1 k2 : ℕ} (hk : k1 = k2) (h1 : a + k1 ≤ L)
    (h2 : a + k2 ≤ L) (M : BlockOp n L) :
    liftBlock a h1 (exactSub a k1 h1 M) = liftBlock a h2 (exactSub a k2 h2 M) := by
  subst hk; rfl

theorem block_canon_decomp {n L : ℕ} (hL : 1 ≤ L) (M : BlockOp n L) :
    M = condExpEmpty M +
      ∑ b : Fin L, ∑ a : Fin (b.val + 1),
        liftBlock a.val (by omega : a.val + (b.val + 1 - a.val) ≤ L)
          (exactSub a.val (b.val + 1 - a.val) (by omega) M) := by
  let F : ℕ → ℕ → BlockOp n L := fun a b =>
    if h : a ≤ b ∧ b < L then condExpSub a (b + 1 - a) (by omega) M else condExpEmpty M
  have hterm : ∀ (b : Fin L) (a : Fin (b.val + 1)),
      liftBlock a.val (by omega : a.val + (b.val + 1 - a.val) ≤ L)
        (exactSub a.val (b.val + 1 - a.val) (by omega) M) =
      (F a.val b.val - F (a.val + 1) b.val) -
      (if hb : 0 < b.val then F a.val (b.val - 1) - F (a.val + 1) (b.val - 1) else 0) := by
    intro b a
    by_cases hab : a.val = b.val
    · have h1 : b.val + 1 - a.val = 1 := by omega
      have hcast := liftBlock_exactSub_congr h1 (by omega : a.val + (b.val + 1 - a.val) ≤ L) (by omega) M
      rw [hcast, liftBlock_exactSub_one]
      have hF1 : F a.val b.val = condExpSub a.val 1 (by omega) M := by
        dsimp [F]; rw [dif_pos ⟨by omega, b.isLt⟩]; exact condExpSub_congr h1 _ _ M
      have hF2 : F (a.val + 1) b.val = condExpEmpty M := by
        dsimp [F]; rw [dif_neg (by omega)]
      rw [hF1, hF2]
      by_cases hb0 : 0 < b.val
      · rw [dif_pos hb0]
        have hF3 : F a.val (b.val - 1) = condExpEmpty M := by dsimp [F]; rw [dif_neg (by omega)]
        have hF4 : F (a.val + 1) (b.val - 1) = condExpEmpty M := by dsimp [F]; rw [dif_neg (by omega)]
        rw [hF3, hF4, sub_self, sub_zero]
      · rw [dif_neg hb0, sub_zero]
    · have hlt : a.val < b.val := by omega
      have hb0 : 0 < b.val := by omega
      have hk : b.val + 1 - a.val = (b.val - 1 - a.val) + 2 := by omega
      have hcast := liftBlock_exactSub_congr hk (by omega : a.val + (b.val + 1 - a.val) ≤ L) (by omega) M
      rw [hcast, liftBlock_exactSub_succ_succ, dif_pos hb0]
      have hF1 : F a.val b.val = condExpSub a.val ((b.val - 1 - a.val) + 2) (by omega) M := by
        dsimp [F]; rw [dif_pos ⟨by omega, b.isLt⟩]; exact condExpSub_congr hk _ _ M
      have hF2 : F (a.val + 1) b.val = condExpSub (a.val + 1) ((b.val - 1 - a.val) + 1) (by omega) M := by
        dsimp [F]; rw [dif_pos ⟨by omega, b.isLt⟩]
        exact condExpSub_congr (by omega) _ _ M
      have hF3 : F a.val (b.val - 1) = condExpSub a.val ((b.val - 1 - a.val) + 1) (by omega) M := by
        dsimp [F]; rw [dif_pos ⟨by omega, by omega⟩]
        exact condExpSub_congr (by omega) _ _ M
      have hF4 : F (a.val + 1) (b.val - 1) = condExpSub (a.val + 1) (b.val - 1 - a.val) (by omega) M := by
        by_cases h2 : a.val + 1 ≤ b.val - 1
        · dsimp [F]; rw [dif_pos ⟨h2, by omega⟩]
          exact condExpSub_congr (by omega) _ _ M
        · have hz : b.val - 1 - a.val = 0 := by omega
          have hcond0 : condExpSub (a.val + 1) (b.val - 1 - a.val) (by omega) M = condExpEmpty M := by
            rw [condExpSub_congr hz _ (by omega : a.val + 1 + 0 ≤ L) M]
            ext σ τ
            simp only [condExpSub, liftBlock, extractSub, condExpEmpty, Matrix.of_apply,
              Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Nat.sub_zero, Matrix.trace, Matrix.diag]
            by_cases hst : σ = τ
            · subst hst; rw [if_pos (fun _ _ => rfl), if_pos rfl, mul_one]
              congr 1; apply Finset.sum_congr rfl; intro env _
              rw [if_pos (fun t => Fin.elim0 t)]
              congr 1 <;> (funext j; rw [dif_neg (by omega)])
            · rw [if_neg hst, if_neg (fun hall => hst (funext fun j => hall j (by omega))), mul_zero, mul_zero]
          rw [hcond0]; dsimp [F]; rw [dif_neg (by omega)]
      rw [hF1, hF2, hF3, hF4]; abel
  -- Telescope inner sum over a : Fin (b.val + 1), then outer sum over b : Fin L
  have hinner : ∀ b : Fin L,
      (∑ a : Fin (b.val + 1),
        liftBlock a.val (by omega : a.val + (b.val + 1 - a.val) ≤ L)
          (exactSub a.val (b.val + 1 - a.val) (by omega) M)) =
      F 0 b.val - (if hb : 0 < b.val then F 0 (b.val - 1) else condExpEmpty M) := by
    intro b
    have htele : ∀ (m : ℕ) (g : ℕ → BlockOp n L),
        (∑ a : Fin m, (g a.val - g (a.val + 1))) = g 0 - g m := by
      intro m g; induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]; abel
    have hsum_eq : (∑ a : Fin (b.val + 1),
        liftBlock a.val (by omega : a.val + (b.val + 1 - a.val) ≤ L)
          (exactSub a.val (b.val + 1 - a.val) (by omega) M)) =
        (∑ a : Fin (b.val + 1), (F a.val b.val - F (a.val + 1) b.val)) -
        (∑ a : Fin (b.val + 1), if hb : 0 < b.val then F a.val (b.val - 1) - F (a.val + 1) (b.val - 1) else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a _; exact hterm b a
    rw [hsum_eq, htele (b.val + 1) (fun a => F a b.val)]
    have hFb : F (b.val + 1) b.val = condExpEmpty M := by dsimp [F]; rw [dif_neg (by omega)]
    rw [hFb]
    by_cases hb0 : 0 < b.val
    · simp_rw [dif_pos hb0]
      rw [htele (b.val + 1) (fun a => F a (b.val - 1))]
      have hFb' : F (b.val + 1) (b.val - 1) = condExpEmpty M := by dsimp [F]; rw [dif_neg (by omega)]
      rw [hFb']; abel
    · simp_rw [dif_neg hb0]
      simp only [Finset.sum_const_zero, sub_zero]
  simp_rw [hinner]
  have houter : ∀ (m : ℕ) (hm : 1 ≤ m) (hmL : m ≤ L),
      (∑ b : Fin m, (F 0 b.val - (if hb : 0 < b.val then F 0 (b.val - 1) else condExpEmpty M))) =
      F 0 (m - 1) - condExpEmpty M := by
    intro m hm hmL
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
        rw [ih (by omega) (by omega), dif_pos (by omega)]; abel
  rw [houter L hL le_rfl]
  have hFL : F 0 (L - 1) = M := by
    dsimp [F]; rw [dif_pos ⟨Nat.zero_le _, by omega⟩]
    change condExpSub 0 (L - 1 + 1) (by omega) M = M
    rw [condExpSub_congr (by omega : L - 1 + 1 = L) _ (by omega : 0 + L ≤ L) M,
      condExpSub, extractSub_self, liftBlock_self]
  rw [hFL]; abel

/-! ### 3. Periodic Ring Embedding `embedRing` and Exact-Range Uniqueness -/

/-- Embed a `k`-site block operator `A` at site `i` of a periodic ring `ZMod N`. -/
def embedRing {n N : ℕ} [NeZero N] {k : ℕ} (i : ZMod N) (A : BlockOp n k) : RingOp n N :=
  Matrix.of fun σ τ =>
    if ∀ j : ZMod N, (∀ t : Fin k, j ≠ i + (t.val : ZMod N)) → σ j = τ j then
      A (fun t : Fin k => σ (i + (t.val : ZMod N))) (fun t : Fin k => τ (i + (t.val : ZMod N)))
    else 0

lemma zmod_cast_fin_inj {N k : ℕ} (hk : k ≤ N) (i : ZMod N) :
    Function.Injective (fun t : Fin k => i + (t.val : ZMod N)) := by
  intro t1 t2 h
  have hdiff : ((t1.val : ZMod N)) = (t2.val : ZMod N) := by linear_combination h
  have h1 : (t1.val : ZMod N).val = t1.val := ZMod.val_natCast_of_lt (by omega)
  have h2 : (t2.val : ZMod N).val = t2.val := ZMod.val_natCast_of_lt (by omega)
  ext; rw [← h1, ← h2, hdiff]

lemma embedRing_zero {n N k : ℕ} [NeZero N] (i : ZMod N) :
    embedRing (n := n) (N := N) i (0 : BlockOp n k) = 0 := by
  ext σ τ; simp [embedRing]

lemma embedRing_add {n N k : ℕ} [NeZero N] (i : ZMod N) (A B : BlockOp n k) :
    embedRing (n := n) (N := N) i (A + B) = embedRing i A + embedRing i B := by
  ext σ τ; simp only [embedRing, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

lemma embedRing_sub {n N k : ℕ} [NeZero N] (i : ZMod N) (A B : BlockOp n k) :
    embedRing (n := n) (N := N) i (A - B) = embedRing i A - embedRing i B := by
  ext σ τ; simp only [embedRing, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma embedRing_smul {n N k : ℕ} [NeZero N] (i : ZMod N) (c : ℂ) (A : BlockOp n k) :
    embedRing (n := n) (N := N) i (c • A) = c • embedRing i A := by
  ext σ τ; simp only [embedRing, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma embedRing_sum {n N k : ℕ} [NeZero N] {ι : Type*} (s : Finset ι) (i : ZMod N)
    (f : ι → BlockOp n k) :
    embedRing (n := n) (N := N) i (∑ x ∈ s, f x) = ∑ x ∈ s, embedRing i (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embedRing_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, embedRing_add, ih, Finset.sum_insert ha]

lemma embedRing_liftBlock {n N k m : ℕ} [NeZero N] (hm : m ≤ N) (i : ZMod N)
    (r : ℕ) (hr : r + k ≤ m) (A : BlockOp n k) :
    embedRing (n := n) (N := N) i (liftBlock r hr A) =
    embedRing (n := n) (N := N) (i + (r : ZMod N)) A := by
  ext σ τ
  simp only [embedRing, liftBlock, Matrix.of_apply]
  have hinj := zmod_cast_fin_inj hm i
  by_cases h1 : ∀ j : ZMod N, (∀ t : Fin m, j ≠ i + (t.val : ZMod N)) → σ j = τ j
  · rw [if_pos h1]
    by_cases h2 : ∀ j : Fin m, ¬ (r ≤ j.val ∧ j.val < r + k) →
        σ (i + (j.val : ZMod N)) = τ (i + (j.val : ZMod N))
    · rw [if_pos h2, if_pos]
      · congr 1 <;> (funext t; congr 1; push_cast; ring)
      · intro j hj
        by_cases hm' : ∃ t : Fin m, j = i + (t.val : ZMod N)
        · rcases hm' with ⟨t, rfl⟩
          apply h2 t; rintro ⟨hge, hlt⟩
          apply hj ⟨t.val - r, by omega⟩
          have : (r : ZMod N) + ((t.val - r : ℕ) : ZMod N) = (t.val : ZMod N) := by
            rw [← Nat.cast_add, Nat.add_sub_of_le hge]
          linear_combination -this
        · push_neg at hm'; exact h1 j hm'
    · rw [if_neg h2, if_neg]
      intro hall; apply h2; intro j hj
      apply hall (i + (j.val : ZMod N)); intro t heq
      have htj : (⟨r + t.val, by omega⟩ : Fin m) = j := by
        apply hinj; dsimp; push_cast; linear_combination -heq
      have : j.val = r + t.val := by rw [← htj]
      omega
  · rw [if_neg h1, if_neg]
    intro hall; apply h1; intro j hj
    apply hall j; intro t heq
    exact hj ⟨r + t.val, by omega⟩ (by dsimp; push_cast; linear_combination heq)

lemma embedRing_mul {n N k : ℕ} [NeZero N] (hk : k ≤ N) (i : ZMod N) (A B : BlockOp n k) :
    embedRing (n := n) (N := N) i (A * B) = embedRing i A * embedRing i B := by
  classical
  ext σ τ
  simp only [embedRing, Matrix.of_apply, Matrix.mul_apply]
  have hinj := zmod_cast_fin_inj hk i
  by_cases hout : ∀ j : ZMod N, (∀ t : Fin k, j ≠ i + (t.val : ZMod N)) → σ j = τ j
  · rw [if_pos hout]
    let emb : BlockState n k → RingState n N := fun u j =>
      if h : ∃ t : Fin k, j = i + (t.val : ZMod N) then u (Classical.choose h) else σ j
    have hemb_apply : ∀ (u : BlockState n k) (t : Fin k), emb u (i + (t.val : ZMod N)) = u t := by
      intro u t; dsimp [emb]
      have hex : ∃ t' : Fin k, i + (t.val : ZMod N) = i + (t'.val : ZMod N) := ⟨t, rfl⟩
      rw [dif_pos hex]
      have := hinj (Classical.choose_spec hex)
      rw [← this]
    have hemb_inj : Function.Injective emb := by
      intro u v huv; funext t
      have := congr_fun huv (i + (t.val : ZMod N))
      rwa [hemb_apply, hemb_apply] at this
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun x _ y _ h => hemb_inj h)]
      apply Finset.sum_congr rfl; intro u _
      have h1 : ∀ j : ZMod N, (∀ t : Fin k, j ≠ i + (t.val : ZMod N)) → σ j = emb u j := by
        intro j hj; dsimp [emb]; rw [dif_neg (by push_neg; exact hj)]
      have h2 : ∀ j : ZMod N, (∀ t : Fin k, j ≠ i + (t.val : ZMod N)) → emb u j = τ j := by
        intro j hj; dsimp [emb]; rw [dif_neg (by push_neg; exact hj)]; exact hout j hj
      rw [if_pos h1, if_pos h2]
      simp_rw [hemb_apply]
    · intro ρ _ hρ
      by_cases h1 : ∀ j : ZMod N, (∀ t : Fin k, j ≠ i + (t.val : ZMod N)) → σ j = ρ j
      · exfalso; apply hρ; rw [Finset.mem_image]
        refine ⟨fun t => ρ (i + (t.val : ZMod N)), Finset.mem_univ _, ?_⟩
        funext j; dsimp [emb]
        by_cases hex : ∃ t : Fin k, j = i + (t.val : ZMod N)
        · rw [dif_pos hex, ← Classical.choose_spec hex]
        · rw [dif_neg hex]; push_neg at hex; exact h1 j hex
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hout]
    symm; apply Finset.sum_eq_zero; intro ρ _
    by_cases h1 : ∀ j : ZMod N, (∀ t : Fin k, j ≠ i + (t.val : ZMod N)) → σ j = ρ j
    · rw [if_pos h1, if_neg]
      · simp
      · intro h2; apply hout; intro j hj; exact (h1 j hj).trans (h2 j hj)
    · rw [if_neg h1, zero_mul]

/-- Normalized partial trace of `X : RingOp n N` over all sites outside `{i, ..., i + k - 1}`. -/
noncomputable def extractRing {n N : ℕ} [NeZero N] (i : ZMod N) (k : ℕ) (hk : k ≤ N)
    (X : RingOp n N) : BlockOp n k :=
  let d : ℂ := ((n + 1 : ℕ) : ℂ)
  (d ^ (N - k))⁻¹ • Matrix.of fun σ τ =>
    ∑ env : RingState n N,
      if (∀ t : Fin k, env (i + (t.val : ZMod N)) = 0) then
        X (fun j => if h : ∃ t : Fin k, j = i + (t.val : ZMod N) then σ (Classical.choose h) else env j)
          (fun j => if h : ∃ t : Fin k, j = i + (t.val : ZMod N) then τ (Classical.choose h) else env j)
      else 0

lemma extractRing_zero {n N : ℕ} [NeZero N] (i : ZMod N) (k : ℕ) (hk : k ≤ N) :
    extractRing (n := n) (N := N) i k hk 0 = 0 := by
  ext σ τ; simp [extractRing]

lemma extractRing_add {n N : ℕ} [NeZero N] (i : ZMod N) (k : ℕ) (hk : k ≤ N)
    (X Y : RingOp n N) :
    extractRing i k hk (X + Y) = extractRing i k hk X + extractRing i k hk Y := by
  ext σ τ
  simp only [extractRing, Matrix.smul_apply, Matrix.of_apply, Matrix.add_apply, smul_eq_mul]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro env _; split_ifs <;> simp

lemma extractRing_sum {n N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι) (i : ZMod N)
    (k : ℕ) (hk : k ≤ N) (f : ι → RingOp n N) :
    extractRing i k hk (∑ x ∈ s, f x) = ∑ x ∈ s, extractRing i k hk (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extractRing_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, extractRing_add, ih, Finset.sum_insert ha]

lemma extractRing_embedRing_self {n N : ℕ} [NeZero N] (i : ZMod N) (k : ℕ) (hk : k ≤ N)
    (A : BlockOp n k) :
    extractRing (n := n) (N := N) i k hk (embedRing i A) = A := by
  classical
  have hinj := zmod_cast_fin_inj hk i
  ext σ τ
  simp only [extractRing, embedRing, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hterm : ∀ env : RingState n N,
      (if ∀ t : Fin k, env (i + (t.val : ZMod N)) = 0 then
        (if ∀ j : ZMod N, (∀ t : Fin k, j ≠ i + (t.val : ZMod N)) →
            (if h : ∃ t : Fin k, j = i + (t.val : ZMod N) then σ (Classical.choose h) else env j) =
            (if h : ∃ t : Fin k, j = i + (t.val : ZMod N) then τ (Classical.choose h) else env j) then
          A (fun t => if h : ∃ t' : Fin k, i + (t.val : ZMod N) = i + (t'.val : ZMod N) then σ (Classical.choose h) else env (i + (t.val : ZMod N)))
            (fun t => if h : ∃ t' : Fin k, i + (t.val : ZMod N) = i + (t'.val : ZMod N) then τ (Classical.choose h) else env (i + (t.val : ZMod N)))
        else 0)
      else 0) =
      if ∀ t : Fin k, env (i + (t.val : ZMod N)) = 0 then A σ τ else 0 := by
    intro env
    by_cases henv : ∀ t : Fin k, env (i + (t.val : ZMod N)) = 0
    · rw [if_pos henv, if_pos henv, if_pos]
      · have hfn : ∀ (u : BlockState n k),
            (fun t : Fin k => if h : ∃ t' : Fin k, i + (t.val : ZMod N) = i + (t'.val : ZMod N) then u (Classical.choose h) else env (i + (t.val : ZMod N))) = u := by
          intro u; funext t
          have hex : ∃ t' : Fin k, i + (t.val : ZMod N) = i + (t'.val : ZMod N) := ⟨t, rfl⟩
          rw [dif_pos hex, ← hinj (Classical.choose_spec hex)]
        rw [hfn σ, hfn τ]
      · intro j hj; rw [dif_neg (by push_neg; exact hj), dif_neg (by push_neg; exact hj)]
    · rw [if_neg henv, if_neg henv]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  -- Count of env : ZMod N → Fin (n+1) that vanish on the k sites {i + t} is (n+1)^(N-k)
  let Iset : Finset (ZMod N) := Finset.univ.image (fun t : Fin k => i + (t.val : ZMod N))
  have hcardI : Iset.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcardCompl : Isetᶜ.card = N - k := by
    rw [Finset.card_compl, ZMod.card N, hcardI]
  let equivEnv : { env : RingState n N // ∀ t : Fin k, env (i + (t.val : ZMod N)) = 0 } ≃
      ((Isetᶜ : Finset (ZMod N)) → Fin (n + 1)) :=
    { toFun := fun e x => e.1 x.1
      invFun := fun f => ⟨fun j => if hj : j ∈ Isetᶜ then f ⟨j, hj⟩ else 0, by
        intro t; dsimp; rw [dif_neg]; simp [Iset]⟩
      left_inv := fun ⟨env, henv⟩ => by
        apply Subtype.ext; funext j; dsimp; by_cases hj : j ∈ Isetᶜ
        · rw [if_pos hj]
        · rw [if_neg hj]; simp only [Finset.mem_compl, not_not, Iset, Finset.mem_image,
            Finset.mem_univ, true_and] at hj
          rcases hj with ⟨t, rfl⟩; exact (henv t).symm
      right_inv := fun f => by ext ⟨j, hj⟩; dsimp; rw [dif_pos hj] }
  have hcardS : (Finset.univ.filter (fun env : RingState n N => ∀ t : Fin k, env (i + (t.val : ZMod N)) = 0)).card =
      (n + 1) ^ (N - k) := by
    rw [← Fintype.card_subtype, Fintype.card_congr equivEnv, Fintype.card_fun,
      Fintype.card_coe, hcardCompl, Fintype.card_fin]
  rw [hcardS, Nat.cast_pow, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (nat_succ_cast_ne_zero n)), one_mul]

/-- If `i ∉ {j, ..., j + m - 1}`, then `extractRing i (k + 2) _ (embedRing j B)` acts as identity
on site `0`, hence `projExactBlock (k + 2)` kills it. -/
lemma projExactBlock_extractRing_embedRing_left_miss {n N k m : ℕ} [NeZero N]
    (hk : k + 2 ≤ N) (i j : ZMod N) (B : BlockOp n m)
    (hmiss : ∀ t : Fin m, i ≠ j + (t.val : ZMod N)) :
    projExactBlock (k + 2) (extractRing (n := n) (N := N) i (k + 2) hk (embedRing j B)) = 0 := by
  classical
  have hinj := zmod_cast_fin_inj hk i
  let C : BlockOp n (k + 1) := Matrix.of fun σ τ =>
    extractRing (n := n) (N := N) i (k + 2) hk (embedRing j B) (Fin.cons 0 σ) (Fin.cons 0 τ)
  have heq : extractRing (n := n) (N := N) i (k + 2) hk (embedRing j B) =
      liftBlock 1 (by omega : 1 + (k + 1) ≤ k + 2) C := by
    ext σ τ
    simp only [liftBlock, C, Matrix.of_apply]
    by_cases h0 : σ 0 = τ 0
    · rw [if_pos]
      · simp only [extractRing, embedRing, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        congr 1; apply Finset.sum_congr rfl; intro env _
        by_cases henv : ∀ t : Fin (k + 2), env (i + (t.val : ZMod N)) = 0
        · rw [if_pos henv, if_pos henv]
          -- Helper: the ring state agrees on every site ≠ i, and at site i both sides have σ 0 = τ 0 vs 0 = 0
          have hσeq : ∀ x : ZMod N, x ≠ i →
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then σ (Classical.choose h) else env x) =
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then
                (Fin.cons (0 : Fin (n + 1)) (fun t : Fin (k + 1) => σ ⟨1 + t.val, by omega⟩) : BlockState n (k + 2)) (Classical.choose h) else env x) := by
            intro x hxi
            by_cases hex : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N)
            · rw [dif_pos hex, dif_pos hex]
              have hne0 : Classical.choose hex ≠ 0 := by
                intro h0'; apply hxi; have := Classical.choose_spec hex; rw [h0'] at this; simpa using this
              cases hc : Classical.choose hex using Fin.cases with
              | zero => exact absurd hc hne0
              | succ t =>
                rw [Fin.cons_succ]
                congr 1; exact Fin.ext (by simp; omega)
            · rw [dif_neg hex, dif_neg hex]
          have hτeq : ∀ x : ZMod N, x ≠ i →
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then τ (Classical.choose h) else env x) =
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then
                (Fin.cons (0 : Fin (n + 1)) (fun t : Fin (k + 1) => τ ⟨1 + t.val, by omega⟩) : BlockState n (k + 2)) (Classical.choose h) else env x) := by
            intro x hxi
            by_cases hex : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N)
            · rw [dif_pos hex, dif_pos hex]
              have hne0 : Classical.choose hex ≠ 0 := by
                intro h0'; apply hxi; have := Classical.choose_spec hex; rw [h0'] at this; simpa using this
              cases hc : Classical.choose hex using Fin.cases with
              | zero => exact absurd hc hne0
              | succ t =>
                rw [Fin.cons_succ]
                congr 1; exact Fin.ext (by simp; omega)
            · rw [dif_neg hex, dif_neg hex]
          have hiff : (∀ x : ZMod N, (∀ t : Fin m, x ≠ j + (t.val : ZMod N)) →
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then σ (Classical.choose h) else env x) =
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then τ (Classical.choose h) else env x)) ↔
            (∀ x : ZMod N, (∀ t : Fin m, x ≠ j + (t.val : ZMod N)) →
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then
                (Fin.cons (0 : Fin (n + 1)) (fun t : Fin (k + 1) => σ ⟨1 + t.val, by omega⟩) : BlockState n (k + 2)) (Classical.choose h) else env x) =
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then
                (Fin.cons (0 : Fin (n + 1)) (fun t : Fin (k + 1) => τ ⟨1 + t.val, by omega⟩) : BlockState n (k + 2)) (Classical.choose h) else env x)) := by
            constructor
            · intro hall x hx; by_cases hxi : x = i
              · rw [hxi]
                have hex : ∃ t : Fin (k + 2), i = i + (t.val : ZMod N) := ⟨0, by simp⟩
                rw [dif_pos hex, dif_pos hex]
                have hc : Classical.choose hex = 0 := hinj (by simpa using (Classical.choose_spec hex).symm)
                rw [hc]; rfl
              · rw [← hσeq x hxi, ← hτeq x hxi]; exact hall x hx
            · intro hall x hx; by_cases hxi : x = i
              · rw [hxi]
                have hex : ∃ t : Fin (k + 2), i = i + (t.val : ZMod N) := ⟨0, by simp⟩
                rw [dif_pos hex, dif_pos hex]
                have hc : Classical.choose hex = 0 := hinj (by simpa using (Classical.choose_spec hex).symm)
                rw [hc]; exact h0
              · rw [hσeq x hxi, hτeq x hxi]; exact hall x hx
          by_cases hc : ∀ x : ZMod N, (∀ t : Fin m, x ≠ j + (t.val : ZMod N)) →
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then σ (Classical.choose h) else env x) =
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then τ (Classical.choose h) else env x)
          · rw [if_pos hc, if_pos (hiff.mp hc)]
            congr 1
            · funext t; exact hσeq _ (Ne.symm (hmiss t))
            · funext t; exact hτeq _ (Ne.symm (hmiss t))
          · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
        · rw [if_neg henv, if_neg henv]
      · intro s hs; have hs0 : s = 0 := Fin.ext (by dsimp; omega)
        subst hs0; exact h0
    · rw [if_neg (fun hall => h0 (hall 0 (by simp)))]
      simp only [extractRing, embedRing, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero, mul_zero]; intro env _
      split_ifs with henv hcond
      · exfalso; apply h0
        have := hcond i hmiss
        have hex : ∃ t : Fin (k + 2), i = i + (t.val : ZMod N) := ⟨0, by simp⟩
        rw [dif_pos hex, dif_pos hex] at this
        have hc : Classical.choose hex = 0 := hinj (by simpa using (Classical.choose_spec hex).symm)
        rwa [hc] at this
      · rfl
      · rfl
  rw [heq]; exact projExactBlock_liftBlock_one C

/-- If `i + (k + 1) ∉ {j, ..., j + m - 1}`, then `extractRing i (k + 2) _ (embedRing j B)` acts as
identity on site `k + 1`, hence `projExactBlock (k + 2)` kills it. -/
lemma projExactBlock_extractRing_embedRing_right_miss {n N k m : ℕ} [NeZero N]
    (hk : k + 2 ≤ N) (i j : ZMod N) (B : BlockOp n m)
    (hmiss : ∀ t : Fin m, i + ((k + 1 : ℕ) : ZMod N) ≠ j + (t.val : ZMod N)) :
    projExactBlock (k + 2) (extractRing (n := n) (N := N) i (k + 2) hk (embedRing j B)) = 0 := by
  classical
  have hinj := zmod_cast_fin_inj hk i
  let iR : ZMod N := i + ((k + 1 : ℕ) : ZMod N)
  let C : BlockOp n (k + 1) := Matrix.of fun σ τ =>
    extractRing (n := n) (N := N) i (k + 2) hk (embedRing j B) (Fin.snoc σ 0) (Fin.snoc τ 0)
  have heq : extractRing (n := n) (N := N) i (k + 2) hk (embedRing j B) =
      liftBlock 0 (by omega : 0 + (k + 1) ≤ k + 2) C := by
    ext σ τ
    simp only [liftBlock, C, Matrix.of_apply]
    by_cases hL : σ (Fin.last (k + 1)) = τ (Fin.last (k + 1))
    · rw [if_pos]
      · simp only [extractRing, embedRing, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        congr 1; apply Finset.sum_congr rfl; intro env _
        by_cases henv : ∀ t : Fin (k + 2), env (i + (t.val : ZMod N)) = 0
        · rw [if_pos henv, if_pos henv]
          have hσeq : ∀ x : ZMod N, x ≠ iR →
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then σ (Classical.choose h) else env x) =
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then
                (Fin.snoc (fun t : Fin (k + 1) => σ ⟨0 + t.val, by omega⟩) (0 : Fin (n + 1)) : BlockState n (k + 2)) (Classical.choose h) else env x) := by
            intro x hxi
            by_cases hex : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N)
            · rw [dif_pos hex, dif_pos hex]
              have hneL : Classical.choose hex ≠ Fin.last (k + 1) := by
                intro hL'; apply hxi; have := Classical.choose_spec hex; rw [hL'] at this; simpa [iR] using this
              cases hc : Classical.choose hex using Fin.lastCases with
              | last => exact absurd hc hneL
              | cast t =>
                rw [Fin.snoc_castSucc]
                congr 1; exact Fin.ext (by simp)
            · rw [dif_neg hex, dif_neg hex]
          have hτeq : ∀ x : ZMod N, x ≠ iR →
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then τ (Classical.choose h) else env x) =
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then
                (Fin.snoc (fun t : Fin (k + 1) => τ ⟨0 + t.val, by omega⟩) (0 : Fin (n + 1)) : BlockState n (k + 2)) (Classical.choose h) else env x) := by
            intro x hxi
            by_cases hex : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N)
            · rw [dif_pos hex, dif_pos hex]
              have hneL : Classical.choose hex ≠ Fin.last (k + 1) := by
                intro hL'; apply hxi; have := Classical.choose_spec hex; rw [hL'] at this; simpa [iR] using this
              cases hc : Classical.choose hex using Fin.lastCases with
              | last => exact absurd hc hneL
              | cast t =>
                rw [Fin.snoc_castSucc]
                congr 1; exact Fin.ext (by simp)
            · rw [dif_neg hex, dif_neg hex]
          have hiff : (∀ x : ZMod N, (∀ t : Fin m, x ≠ j + (t.val : ZMod N)) →
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then σ (Classical.choose h) else env x) =
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then τ (Classical.choose h) else env x)) ↔
            (∀ x : ZMod N, (∀ t : Fin m, x ≠ j + (t.val : ZMod N)) →
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then
                (Fin.snoc (fun t : Fin (k + 1) => σ ⟨0 + t.val, by omega⟩) (0 : Fin (n + 1)) : BlockState n (k + 2)) (Classical.choose h) else env x) =
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then
                (Fin.snoc (fun t : Fin (k + 1) => τ ⟨0 + t.val, by omega⟩) (0 : Fin (n + 1)) : BlockState n (k + 2)) (Classical.choose h) else env x)) := by
            constructor
            · intro hall x hx; by_cases hxi : x = iR
              · subst hxi
                have hex : ∃ t : Fin (k + 2), iR = i + (t.val : ZMod N) := ⟨Fin.last (k + 1), by simp [iR]⟩
                rw [dif_pos hex, dif_pos hex]
                have hc : Classical.choose hex = Fin.last (k + 1) := hinj (by simpa [iR] using (Classical.choose_spec hex).symm)
                rw [hc]; simp
              · rw [← hσeq x hxi, ← hτeq x hxi]; exact hall x hx
            · intro hall x hx; by_cases hxi : x = iR
              · subst hxi
                have hex : ∃ t : Fin (k + 2), iR = i + (t.val : ZMod N) := ⟨Fin.last (k + 1), by simp [iR]⟩
                rw [dif_pos hex, dif_pos hex]
                have hc : Classical.choose hex = Fin.last (k + 1) := hinj (by simpa [iR] using (Classical.choose_spec hex).symm)
                rw [hc]; exact hL
              · rw [hσeq x hxi, hτeq x hxi]; exact hall x hx
          by_cases hc : ∀ x : ZMod N, (∀ t : Fin m, x ≠ j + (t.val : ZMod N)) →
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then σ (Classical.choose h) else env x) =
              (if h : ∃ t : Fin (k + 2), x = i + (t.val : ZMod N) then τ (Classical.choose h) else env x)
          · rw [if_pos hc, if_pos (hiff.mp hc)]
            congr 1
            · funext t; exact hσeq _ (Ne.symm (hmiss t))
            · funext t; exact hτeq _ (Ne.symm (hmiss t))
          · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
        · rw [if_neg henv, if_neg henv]
      · intro s hs; have hsL : s = Fin.last (k + 1) := by ext; simp; omega
        subst hsL; exact hL
    · rw [if_neg (fun hall => hL (hall (Fin.last (k + 1)) (by simp)))]
      simp only [extractRing, embedRing, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero, mul_zero]; intro env _
      split_ifs with henv hcond
      · exfalso; apply hL
        have := hcond iR hmiss
        have hex : ∃ t : Fin (k + 2), iR = i + (t.val : ZMod N) := ⟨Fin.last (k + 1), by simp [iR]⟩
        rw [dif_pos hex, dif_pos hex] at this
        have hc : Classical.choose hex = Fin.last (k + 1) := hinj (by simpa [iR] using (Classical.choose_spec hex).symm)
        rwa [hc] at this
      · rfl
      · rfl
  rw [heq]; exact projExactBlock_liftBlock_zero C

/-- **Ring interval non-containment lemma**: if `2 * r ≤ N`, `1 ≤ m ≤ r`, and `j + a = i` and
`j + b = i + (r - 1)` for `a, b < m`, then `m = r` and `j = i`. -/
lemma zmod_interval_endpoints_eq {N r m : ℕ} [NeZero N] (hN : 2 * r ≤ N) (hr : 2 ≤ r)
    (hm : m ≤ r) (i j : ZMod N)
    (a b : Fin m) (ha : i = j + (a.val : ZMod N))
    (hb : i + ((r - 1 : ℕ) : ZMod N) = j + (b.val : ZMod N)) :
    m = r ∧ j = i := by
  have hdiff : ((r - 1 : ℕ) : ZMod N) + (a.val : ZMod N) = (b.val : ZMod N) := by
    linear_combination hb - ha
  have hlt1 : (r - 1) + a.val < N := by omega
  have hlt2 : b.val < N := by omega
  have hval : (r - 1) + a.val = b.val := by
    have h1 : (((r - 1 + a.val : ℕ) : ZMod N)).val = r - 1 + a.val := ZMod.val_natCast_of_lt hlt1
    have h2 : ((b.val : ZMod N)).val = b.val := ZMod.val_natCast_of_lt hlt2
    rw [← h1, ← h2]; congr 1; push_cast; exact hdiff
  have ha0 : a.val = 0 := by omega
  have hmr : m = r := by omega
  refine ⟨hmr, ?_⟩
  rw [ha, ha0]; simp

/-- **Exact-Range Extraction on Periodic Rings**: for `2 * r ≤ N` and `r ≥ 2`, if `Φ` is a family
of endpoint-traceless operators of range `≤ r`, then `projExactBlock r (extractRing i r _ X) = Φ i r`. -/
lemma projExactBlock_sum {n k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BlockOp n k) :
    projExactBlock k (∑ x ∈ s, f x) = ∑ x ∈ s, projExactBlock k (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [projExactBlock_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, projExactBlock_add, ih, Finset.sum_insert hx]

theorem projExactBlock_extractRing_sum {n N r : ℕ} [NeZero N] (hN : 2 * r ≤ N) (hr : 2 ≤ r)
    (Φ : ZMod N → (m : ℕ) → BlockOp n m)
    (htr : ∀ j m, IsTracelessBlock m (Φ j m)) (i : ZMod N) :
    projExactBlock r (extractRing (n := n) (N := N) i r (by omega)
      (∑ m ∈ Finset.Icc 1 r, ∑ j : ZMod N, embedRing j (Φ j m))) = Φ i r := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rw [extractRing_sum]
  rw [projExactBlock_sum]
  rw [Finset.sum_eq_single (k + 2)]
  · rw [extractRing_sum, projExactBlock_sum, Finset.sum_eq_single i]
    · rw [extractRing_embedRing_self, projExactBlock_eq_self _ _ (htr i (k + 2))]
    · intro j _ hji
      by_cases hL : ∃ a : Fin (k + 2), i = j + (a.val : ZMod N)
      · by_cases hR : ∃ b : Fin (k + 2), i + ((k + 1 : ℕ) : ZMod N) = j + (b.val : ZMod N)
        · rcases hL with ⟨a, ha⟩; rcases hR with ⟨b, hb⟩
          have ⟨_, hjeq⟩ := zmod_interval_endpoints_eq hN (by omega) le_rfl i j a b ha hb
          exact absurd hjeq hji
        · push_neg at hR
          exact projExactBlock_extractRing_embedRing_right_miss (by omega) i j _ hR
      · push_neg at hL
        exact projExactBlock_extractRing_embedRing_left_miss (by omega) i j _ hL
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro m hm hne
    rw [Finset.mem_Icc] at hm
    rw [extractRing_sum, projExactBlock_sum]
    apply Finset.sum_eq_zero; intro j _
    by_cases hL : ∃ a : Fin m, i = j + (a.val : ZMod N)
    · by_cases hR : ∃ b : Fin m, i + ((k + 1 : ℕ) : ZMod N) = j + (b.val : ZMod N)
      · rcases hL with ⟨a, ha⟩; rcases hR with ⟨b, hb⟩
        have ⟨hmeq, _⟩ := zmod_interval_endpoints_eq hN (by omega) hm.2 i j a b ha hb
        exact absurd hmeq hne
      · push_neg at hR
        exact projExactBlock_extractRing_embedRing_right_miss (by omega) i j _ hR
    · push_neg at hL
      exact projExactBlock_extractRing_embedRing_left_miss (by omega) i j _ hL
  · intro hm; exfalso; apply hm; rw [Finset.mem_Icc]; omega

/-- For `m = 1` traceless single-site operators on `ZMod N`, `extractRing i 1 _ (embedRing j B) = 0`
when `j ≠ i`. -/
lemma extractRing_one_embedRing_one_ne {n N : ℕ} [NeZero N] (hN : 1 ≤ N) (i j : ZMod N) (hji : j ≠ i)
    (B : BlockOp n 1) (hB : B.trace = 0) :
    extractRing (n := n) (N := N) i 1 hN (embedRing j B) = 0 := by
  classical
  ext σ τ
  simp only [extractRing, embedRing, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.zero_apply]
  have hsum : (∑ env : RingState n N,
      if ∀ t : Fin 1, env (i + (t.val : ZMod N)) = 0 then
        (if ∀ x : ZMod N, (∀ t : Fin 1, x ≠ j + (t.val : ZMod N)) →
            (if h : ∃ t : Fin 1, x = i + (t.val : ZMod N) then σ (Classical.choose h) else env x) =
            (if h : ∃ t : Fin 1, x = i + (t.val : ZMod N) then τ (Classical.choose h) else env x) then
          B (fun t => if h : ∃ t' : Fin 1, j + (t.val : ZMod N) = i + (t'.val : ZMod N) then σ (Classical.choose h) else env (j + (t.val : ZMod N)))
            (fun t => if h : ∃ t' : Fin 1, j + (t.val : ZMod N) = i + (t'.val : ZMod N) then τ (Classical.choose h) else env (j + (t.val : ZMod N)))
        else 0)
      else 0) = 0 := by
    by_cases hστ : σ 0 = τ 0
    · -- Sum over env(j) yields B.trace = 0!
      have hterm : ∀ env : RingState n N,
          (if ∀ t : Fin 1, env (i + (t.val : ZMod N)) = 0 then
            (if ∀ x : ZMod N, (∀ t : Fin 1, x ≠ j + (t.val : ZMod N)) →
                (if h : ∃ t : Fin 1, x = i + (t.val : ZMod N) then σ (Classical.choose h) else env x) =
                (if h : ∃ t : Fin 1, x = i + (t.val : ZMod N) then τ (Classical.choose h) else env x) then
              B (fun t => if h : ∃ t' : Fin 1, j + (t.val : ZMod N) = i + (t'.val : ZMod N) then σ (Classical.choose h) else env (j + (t.val : ZMod N)))
                (fun t => if h : ∃ t' : Fin 1, j + (t.val : ZMod N) = i + (t'.val : ZMod N) then τ (Classical.choose h) else env (j + (t.val : ZMod N)))
            else 0)
          else 0) =
          if env i = 0 then B (fun _ => env j) (fun _ => env j) else 0 := by
        intro env
        by_cases hi : env i = 0
        · rw [if_pos (fun t => by fin_cases t; simpa using hi), if_pos hi, if_pos]
          · congr 1 <;> (funext t; fin_cases t; rw [dif_neg (by rintro ⟨t', ht'⟩; fin_cases t'; exact hji (by simpa using ht'))]; simp)
          · intro x hx
            by_cases hxi : x = i
            · rw [hxi]
              have hex : ∃ t : Fin 1, i = i + (t.val : ZMod N) := ⟨0, by simp⟩
              rw [dif_pos hex, dif_pos hex]
              have hc : Classical.choose hex = 0 := Fin.eq_zero _
              rw [hc, hστ]
            · rw [dif_neg (by rintro ⟨t, ht⟩; fin_cases t; exact hxi (by simpa using ht)),
                  dif_neg (by rintro ⟨t, ht⟩; fin_cases t; exact hxi (by simpa using ht))]
        · rw [if_neg (fun h => hi (by simpa using h 0)), if_neg hi]
      simp_rw [hterm]
      -- Factor out the sum over env j : Fin (n+1)
      let S0 := Finset.univ.filter (fun env : RingState n N => env i = 0 ∧ env j = 0)
      have hfac : (∑ env : RingState n N, if env i = 0 then B (fun _ => env j) (fun _ => env j) else 0) =
          ∑ env0 ∈ S0, ∑ a : Fin (n + 1), B (fun _ => a) (fun _ => a) := by
        rw [Finset.sum_comm, ← Finset.sum_filter]
        let put : Fin (n + 1) → RingState n N → RingState n N := fun a env x =>
          if x = j then a else env x
        symm
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun p _ => put p.1 p.2) ?_ ?_ ?_ ?_
        · intro ⟨a, env0⟩ hp
          simp only [Finset.mem_product, Finset.mem_univ, true_and, S0, Finset.mem_filter] at hp ⊢
          dsimp [put]; rw [if_neg hji.symm]; exact hp.1
        · intro ⟨a1, e1⟩ hp1 ⟨a2, e2⟩ hp2 heq
          simp only [Finset.mem_product, Finset.mem_univ, true_and, S0, Finset.mem_filter] at hp1 hp2
          have ha : a1 = a2 := by have := congr_fun heq j; dsimp [put] at this; simpa using this
          subst ha; congr 1; funext x
          by_cases hxj : x = j
          · subst hxj; rw [hp1.2, hp2.2]
          · have := congr_fun heq x; dsimp [put] at this; rwa [if_neg hxj, if_neg hxj] at this
        · intro env henv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at henv
          refine ⟨(env j, fun x => if x = j then 0 else env x), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, true_and, S0, Finset.mem_filter]
            exact ⟨by rw [if_neg hji.symm]; exact henv, by simp⟩
          · ext x; dsimp [put]; by_cases hxj : x = j
            · subst hxj; simp
            · rw [if_neg hxj, if_neg hxj]
        · intro ⟨a, e⟩ _
          have : put a e j = a := by dsimp [put]; simp
          rw [this]
      rw [hfac]; apply Finset.sum_eq_zero; intro _ _
      have htrB : (∑ a : Fin (n + 1), B (fun _ => a) (fun _ => a)) = B.trace := by
        simp only [Matrix.trace, Matrix.diag]
        refine Finset.sum_bij (fun a _ => fun _ : Fin 1 => a) (fun _ _ => Finset.mem_univ _)
          (fun a b _ _ h => congr_fun h 0) (fun u _ => ⟨u 0, Finset.mem_univ _, by ext i; fin_cases i; rfl⟩)
          (fun _ _ => rfl)
      rw [htrB, hB]
    · apply Finset.sum_eq_zero; intro env _
      split_ifs with henv hcond
      · exfalso; apply hστ
        have := hcond i (fun t => by fin_cases t; simpa using hji.symm)
        have hex : ∃ t : Fin 1, i = i + (t.val : ZMod N) := ⟨0, by simp⟩
        rw [dif_pos hex, dif_pos hex] at this
        have hc : Classical.choose hex = 0 := Fin.eq_zero _
        rwa [hc] at this
      · rfl
      · rfl
  rw [hsum, mul_zero]

/-- **Exact-Range Uniqueness on Periodic Rings**: if `2 * r ≤ N` and a sum of endpoint-traceless
block operators of range `1 ≤ m ≤ r` vanishes on `RingOp n N`, then every component vanishes. -/
theorem ring_exact_range_unique {n N r : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    (Φ : ZMod N → (m : ℕ) → BlockOp n m)
    (htr : ∀ j m, IsTracelessBlock m (Φ j m))
    (hsum : (∑ m ∈ Finset.Icc 1 r, ∑ j : ZMod N, embedRing j (Φ j m)) = 0) :
    ∀ j m, 1 ≤ m → m ≤ r → Φ j m = 0 := by
  induction r with
  | zero => intro j m hm1 hm0; omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton] at hsum
      intro j m hm1 hm2
      have hm : m = 1 := by omega
      subst hm
      have h0 := congr_arg (extractRing (n := n) (N := N) j 1 (by omega)) hsum
      rw [extractRing_zero, extractRing_sum, Finset.sum_eq_single j] at h0
      · rwa [extractRing_embedRing_self] at h0
      · intro i _ hij
        exact extractRing_one_embedRing_one_ne (by omega) j i hij (Φ i 1) (htr i 1)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have htop : ∀ j : ZMod N, Φ j (r + 1) = 0 := by
        intro j
        have h := projExactBlock_extractRing_sum (n := n) (N := N) (r := r + 1) hN (by omega) Φ htr j
        rw [hsum, extractRing_zero, projExactBlock_zero] at h
        exact h.symm
      have hsub : (∑ m ∈ Finset.Icc 1 r, ∑ j : ZMod N, embedRing j (Φ j m)) = 0 := by
        have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)] at hsum
        have hz : (∑ j : ZMod N, embedRing (n := n) (N := N) j (Φ j (r + 1))) = 0 := by
          apply Finset.sum_eq_zero; intro j _; rw [htop j, embedRing_zero]
        rwa [hz, zero_add] at hsum
      intro j m hm1 hm2
      by_cases hmtop : m = r + 1
      · subst hmtop; exact htop j
      · exact ih (by omega) hsub j m hm1 (by omega)


/-! ## Part 2A: `exactSub` Linearity, `exactSub_liftBlock`, `InfOp`, `boostOp`, and `infComm` -/

lemma liftBlock_comm {n k m : ℕ} (r : ℕ) (hr : r + k ≤ m) (A B : BlockOp n k) :
    liftBlock r hr (comm A B) = comm (liftBlock r hr A) (liftBlock r hr B) := by
  simp only [comm, liftBlock_sub, liftBlock_mul]

lemma comm_sum_left {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*}
    (s : Finset ι) (f : ι → Matrix α α ℂ) (B : Matrix α α ℂ) :
    comm (∑ i ∈ s, f i) B = ∑ i ∈ s, comm (f i) B := by
  simp only [comm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

lemma comm_sum_right {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*}
    (A : Matrix α α ℂ) (s : Finset ι) (g : ι → Matrix α α ℂ) :
    comm A (∑ i ∈ s, g i) = ∑ i ∈ s, comm A (g i) := by
  simp only [comm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

lemma projExactBlock_neg {n : ℕ} (k : ℕ) (A : BlockOp n k) :
    projExactBlock k (-A) = -projExactBlock k A := by
  have h := projExactBlock_smul k (-1 : ℂ) A
  simpa using h

lemma projExactBlock_one_one {n : ℕ} :
    projExactBlock 1 (1 : BlockOp n 1) = 0 := by
  simp only [projExactBlock, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, pow_one,
    smul_smul, inv_mul_cancel₀ (nat_succ_cast_ne_zero n), one_smul, sub_self]

lemma isTracelessBlock_zero {n : ℕ} (k : ℕ) : IsTracelessBlock k (0 : BlockOp n k) := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases k' with
    | zero => simp [IsTracelessBlock]
    | succ k'' => simp [IsTracelessBlock, trLeft_zero, trRight_zero]

lemma isTracelessBlock_add {n : ℕ} {k : ℕ} {A B : BlockOp n k}
    (hA : IsTracelessBlock k A) (hB : IsTracelessBlock k B) : IsTracelessBlock k (A + B) := by
  cases k with
  | zero => simp only [IsTracelessBlock] at hA hB ⊢; rw [hA, hB, add_zero]
  | succ k' =>
    cases k' with
    | zero => simp only [Nat.zero_add, IsTracelessBlock] at hA hB ⊢; rw [Matrix.trace_add, hA, hB, add_zero]
    | succ k'' => simp [IsTracelessBlock, trLeft_add, trRight_add, hA.1, hA.2, hB.1, hB.2]

lemma isTracelessBlock_smul {n : ℕ} {k : ℕ} (c : ℂ) {A : BlockOp n k}
    (hA : IsTracelessBlock k A) : IsTracelessBlock k (c • A) := by
  cases k with
  | zero => simp only [IsTracelessBlock] at hA ⊢; rw [hA, smul_zero]
  | succ k' =>
    cases k' with
    | zero => simp only [Nat.zero_add, IsTracelessBlock] at hA ⊢; rw [Matrix.trace_smul, hA, smul_zero]
    | succ k'' => simp [IsTracelessBlock, trLeft_smul, trRight_smul, hA.1, hA.2]

lemma isTracelessBlock_neg {n : ℕ} {k : ℕ} {A : BlockOp n k}
    (hA : IsTracelessBlock k A) : IsTracelessBlock k (-A) := by
  simpa using isTracelessBlock_smul (-1 : ℂ) hA

lemma isTracelessBlock_sub {n : ℕ} {k : ℕ} {A B : BlockOp n k}
    (hA : IsTracelessBlock k A) (hB : IsTracelessBlock k B) : IsTracelessBlock k (A - B) := by
  rw [sub_eq_add_neg]; exact isTracelessBlock_add hA (isTracelessBlock_neg hB)

lemma extractSub_neg {n L a k : ℕ} (h : a + k ≤ L) (A : BlockOp n L) :
    extractSub a k h (-A) = -extractSub a k h A := by
  have h1 := extractSub_smul a k h (-1 : ℂ) A
  simpa using h1

lemma extractSub_sum {n L a k : ℕ} (h : a + k ≤ L) {ι : Type*} (s : Finset ι)
    (f : ι → BlockOp n L) :
    extractSub a k h (∑ i ∈ s, f i) = ∑ i ∈ s, extractSub a k h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extractSub_zero]
  | insert x s hx ih => simp [Finset.sum_insert hx, extractSub_add, ih]

lemma exactSub_isTraceless {n L a k : ℕ} (h : a + k ≤ L) (A : BlockOp n L) :
    IsTracelessBlock k (exactSub a k h A) :=
  projExactBlock_isTraceless k _

lemma exactSub_zero {n L a k : ℕ} (h : a + k ≤ L) :
    exactSub a k h (0 : BlockOp n L) = 0 := by
  simp [exactSub, extractSub_zero, projExactBlock_zero]

lemma exactSub_add {n L a k : ℕ} (h : a + k ≤ L) (A B : BlockOp n L) :
    exactSub a k h (A + B) = exactSub a k h A + exactSub a k h B := by
  simp [exactSub, extractSub_add, projExactBlock_add]

lemma exactSub_neg {n L a k : ℕ} (h : a + k ≤ L) (A : BlockOp n L) :
    exactSub a k h (-A) = -exactSub a k h A := by
  simp [exactSub, extractSub_neg, projExactBlock_neg]

lemma exactSub_sub {n L a k : ℕ} (h : a + k ≤ L) (A B : BlockOp n L) :
    exactSub a k h (A - B) = exactSub a k h A - exactSub a k h B := by
  simp [exactSub, extractSub_sub, projExactBlock_sub]

lemma exactSub_smul {n L a k : ℕ} (h : a + k ≤ L) (c : ℂ) (A : BlockOp n L) :
    exactSub a k h (c • A) = c • exactSub a k h A := by
  simp [exactSub, extractSub_smul, projExactBlock_smul]

lemma exactSub_sum {n L a k : ℕ} (h : a + k ≤ L) {ι : Type*} (s : Finset ι)
    (f : ι → BlockOp n L) :
    exactSub a k h (∑ i ∈ s, f i) = ∑ i ∈ s, exactSub a k h (f i) := by
  simp [exactSub, extractSub_sum, projExactBlock_sum]

lemma extractSub_liftBlock_inside {n L d m a k : ℕ} (hdm : d + m ≤ L) (hak : a + k ≤ L)
    (hda : d ≤ a) (hka : a + k ≤ d + m) (M : BlockOp n m) :
    extractSub a k hak (liftBlock d hdm M) = extractSub (a - d) k (by omega) M := by
  ext σ τ
  simp only [extractSub, liftBlock, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  let OutIdx := { j : Fin L // ¬ (d ≤ j.val ∧ j.val < d + m) }
  let S_L : Finset (BlockState n L) := Finset.univ.filter (fun env => ∀ t : Fin k, env ⟨a + t.val, by omega⟩ = 0)
  let S_m : Finset (BlockState n m) := Finset.univ.filter (fun env => ∀ t : Fin k, env ⟨(a - d) + t.val, by omega⟩ = 0)
  have hL : (∑ env : BlockState n L, if ∀ t : Fin k, env ⟨a + t.val, by omega⟩ = 0 then
        (if ∀ j : Fin L, ¬ (d ≤ j.val ∧ j.val < d + m) →
          (if hj : a ≤ j.val ∧ j.val < a + k then σ ⟨j.val - a, by omega⟩ else env j) =
          (if hj : a ≤ j.val ∧ j.val < a + k then τ ⟨j.val - a, by omega⟩ else env j) then
          M (fun t : Fin m => if hj : a ≤ d + t.val ∧ d + t.val < a + k then σ ⟨d + t.val - a, by omega⟩ else env ⟨d + t.val, by omega⟩)
            (fun t : Fin m => if hj : a ≤ d + t.val ∧ d + t.val < a + k then τ ⟨d + t.val - a, by omega⟩ else env ⟨d + t.val, by omega⟩)
        else 0)
      else 0) =
      ∑ env ∈ S_L,
        M (fun t : Fin m => if hj : a ≤ d + t.val ∧ d + t.val < a + k then σ ⟨d + t.val - a, by omega⟩ else env ⟨d + t.val, by omega⟩)
          (fun t : Fin m => if hj : a ≤ d + t.val ∧ d + t.val < a + k then τ ⟨d + t.val - a, by omega⟩ else env ⟨d + t.val, by omega⟩) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl; intro env _
    rw [if_pos (fun j hj => by rw [dif_neg (by omega), dif_neg (by omega)])]
  have hm : (∑ env : BlockState n m, if ∀ t : Fin k, env ⟨(a - d) + t.val, by omega⟩ = 0 then
        M (fun t : Fin m => if hj : a - d ≤ t.val ∧ t.val < (a - d) + k then σ ⟨t.val - (a - d), by omega⟩ else env t)
          (fun t : Fin m => if hj : a - d ≤ t.val ∧ t.val < (a - d) + k then τ ⟨t.val - (a - d), by omega⟩ else env t)
      else 0) =
      ∑ env ∈ S_m,
        M (fun t : Fin m => if hj : a - d ≤ t.val ∧ t.val < (a - d) + k then σ ⟨t.val - (a - d), by omega⟩ else env t)
          (fun t : Fin m => if hj : a - d ≤ t.val ∧ t.val < (a - d) + k then τ ⟨t.val - (a - d), by omega⟩ else env t) := by
    rw [← Finset.sum_filter]
  rw [hL, hm]
  let merge : BlockState n m × (OutIdx → Fin (n + 1)) → BlockState n L := fun p j =>
    if hj : d ≤ j.val ∧ j.val < d + m then p.1 ⟨j.val - d, by omega⟩ else p.2 ⟨j, hj⟩
  have hbij : ∑ env ∈ S_L,
        M (fun t : Fin m => if hj : a ≤ d + t.val ∧ d + t.val < a + k then σ ⟨d + t.val - a, by omega⟩ else env ⟨d + t.val, by omega⟩)
          (fun t : Fin m => if hj : a ≤ d + t.val ∧ d + t.val < a + k then τ ⟨d + t.val - a, by omega⟩ else env ⟨d + t.val, by omega⟩) =
      ∑ p ∈ S_m ×ˢ (Finset.univ : Finset (OutIdx → Fin (n + 1))),
        M (fun t : Fin m => if hj : a - d ≤ t.val ∧ t.val < (a - d) + k then σ ⟨t.val - (a - d), by omega⟩ else p.1 t)
          (fun t : Fin m => if hj : a - d ≤ t.val ∧ t.val < (a - d) + k then τ ⟨t.val - (a - d), by omega⟩ else p.1 t) := by
    symm
    refine Finset.sum_bij (fun p _ => merge p) ?_ ?_ ?_ ?_
    · intro ⟨e1, e2⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, and_true, true_and, S_m, S_L, Finset.mem_filter] at hp ⊢
      intro t; dsimp [merge]; rw [dif_pos (by omega)]
      have hidx : (⟨a + t.val - d, by omega⟩ : Fin m) = ⟨a - d + t.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; exact hp t
    · intro ⟨e1, e2⟩ _ ⟨f1, f2⟩ _ heq
      refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
      · have h1 := congr_fun heq ⟨d + t.val, by omega⟩
        dsimp [merge] at h1; rw [dif_pos (by omega), dif_pos (by omega)] at h1
        have hidx : (⟨d + t.val - d, by omega⟩ : Fin m) = t := Fin.ext (by dsimp; omega)
        rwa [hidx] at h1
      · have h2 := congr_fun heq t.1
        dsimp [merge] at h2; rw [dif_neg t.2, dif_neg t.2] at h2
        exact h2
    · intro env henv
      simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and] at henv
      refine ⟨(fun t : Fin m => env ⟨d + t.val, by omega⟩, fun j : OutIdx => env j.1), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, and_true, true_and, S_m, Finset.mem_filter]
        intro t
        have hidx : (⟨d + (a - d + t.val), by omega⟩ : Fin L) = ⟨a + t.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact henv t
      · funext j; dsimp [merge]
        by_cases hj : d ≤ j.val ∧ j.val < d + m
        · rw [dif_pos hj]; congr 1; exact Fin.ext (by dsimp; omega)
        · rw [dif_neg hj]
    · intro ⟨e1, e2⟩ _
      have hst : ∀ u : BlockState n k,
          (fun t : Fin m => if hj : a - d ≤ t.val ∧ t.val < (a - d) + k then u ⟨t.val - (a - d), by omega⟩ else e1 t) =
          (fun t : Fin m => if hj : a ≤ d + t.val ∧ d + t.val < a + k then u ⟨d + t.val - a, by omega⟩ else merge (e1, e2) ⟨d + t.val, by omega⟩) := by
        intro u; funext t
        by_cases ht : a - d ≤ t.val ∧ t.val < (a - d) + k
        · rw [dif_pos ht, dif_pos (by omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
        · rw [dif_neg ht, dif_neg (by omega)]
          dsimp [merge]; rw [dif_pos (by omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
      rw [hst σ, hst τ]
  rw [hbij, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hcard : Fintype.card OutIdx = L - m := by
    have h1 : Fintype.card OutIdx = Fintype.card (Fin L) - Fintype.card { j : Fin L // d ≤ j.val ∧ j.val < d + m } :=
      Fintype.card_subtype_compl (fun j : Fin L => d ≤ j.val ∧ j.val < d + m)
    have h2 : Fintype.card { j : Fin L // d ≤ j.val ∧ j.val < d + m } = m := by
      trans Fintype.card (Fin m)
      · symm
        refine Fintype.card_of_bijective (f := fun t : Fin m => (⟨⟨d + t.val, by omega⟩, by dsimp; omega⟩ : { j : Fin L // d ≤ j.val ∧ j.val < d + m })) ⟨?_, ?_⟩
        · intro t1 t2 heq; exact Fin.ext (by have := congr_arg (fun x => x.1.val) heq; dsimp at this; omega)
        · intro ⟨j, hj⟩; exact ⟨⟨j.val - d, by omega⟩, Subtype.ext (Fin.ext (by dsimp; omega))⟩
      · exact Fintype.card_fin m
    rw [h1, h2, Fintype.card_fin]
  have hcard_fn : (Fintype.card (OutIdx → Fin (n + 1)) : ℂ) = (↑(n + 1) : ℂ) ^ (L - m) := by
    rw [Fintype.card_fun, Fintype.card_fin, hcard]; simp
  rw [hcard_fn, ← mul_assoc]
  congr 1
  have hpow : (↑(n + 1) : ℂ) ^ (L - k) = (↑(n + 1) : ℂ) ^ (L - m) * (↑(n + 1) : ℂ) ^ (m - k) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, mul_inv, mul_comm ((↑(n + 1) ^ (L - m) : ℂ)⁻¹), mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (nat_succ_cast_ne_zero n)), mul_one]

lemma exactSub_liftBlock_miss_left {n L d m a k : ℕ} (hdm : d + m ≤ L) (hak : a + k ≤ L)
    (hk : 1 ≤ k) (hmiss : a < d) (M : BlockOp n m) :
    exactSub a k hak (liftBlock d hdm M) = 0 := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      have hdiag : ∃ c : ℂ, extractSub a 1 hak (liftBlock d hdm M) = c • (1 : BlockOp n 1) := by
        refine ⟨(extractSub a 1 hak (liftBlock d hdm M)) (fun _ => 0) (fun _ => 0), ?_⟩
        ext σ τ
        simp only [extractSub, liftBlock, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hst : σ = τ
        · subst hst; rw [if_pos rfl, mul_one]
          congr 1; apply Finset.sum_congr rfl; intro env _
          by_cases h0 : ∀ t : Fin 1, env ⟨a + t.val, by omega⟩ = 0
          · rw [if_pos h0, if_pos h0, if_pos (fun _ _ => rfl), if_pos (fun _ _ => trivial)]
            have harg : ∀ u : BlockState n 1,
                (fun t : Fin m => if hj : a ≤ d + t.val ∧ d + t.val < a + 1 then u ⟨d + t.val - a, by omega⟩ else env ⟨d + t.val, by omega⟩) =
                (fun t : Fin m => env ⟨d + t.val, by omega⟩) := by
              intro u; funext t; rw [dif_neg (by omega)]
            rw [harg σ, harg (fun _ => 0)]
          · rw [if_neg h0, if_neg h0]
        · rw [if_neg hst, mul_zero]
          have hne0 : σ 0 ≠ τ 0 := fun h => hst (by funext i; fin_cases i; exact h)
          rw [Finset.sum_eq_zero, mul_zero]
          intro env _
          by_cases h0 : ∀ t : Fin 1, env ⟨a + t.val, by omega⟩ = 0
          · rw [if_pos h0, if_neg]
            intro hc
            have := hc ⟨a, by omega⟩ (by dsimp; omega)
            dsimp only at this
            rw [dif_pos (by omega), dif_pos (by omega)] at this
            have hz : (⟨a - a, by omega⟩ : Fin 1) = 0 := Fin.ext (by dsimp; omega)
            rw [hz] at this; exact hne0 this
          · rw [if_neg h0]
      rcases hdiag with ⟨c, hc⟩
      rw [exactSub, hc, projExactBlock_smul, projExactBlock_one_one, smul_zero]
    | succ k'' =>
      let B : BlockOp n (k'' + 1) := Matrix.of fun σ' τ' =>
        (extractSub a (k'' + 2) hak (liftBlock d hdm M)) (Fin.cons 0 σ') (Fin.cons 0 τ')
      have hlift : extractSub a (k'' + 2) hak (liftBlock d hdm M) =
          liftBlock 1 (by omega : 1 + (k'' + 1) ≤ k'' + 2) B := by
        ext σ τ
        simp only [liftBlock, B, Matrix.of_apply]
        by_cases h0 : σ 0 = τ 0
        · rw [if_pos (by intro j hj; have hj0 : j = 0 := Fin.ext (by change j.val = 0; have := j.isLt; omega); subst hj0; exact h0)]
          simp only [extractSub, liftBlock, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
          congr 1; apply Finset.sum_congr rfl; intro env _
          by_cases henv : ∀ t : Fin (k'' + 2), env ⟨a + t.val, by omega⟩ = 0
          · rw [if_pos henv, if_pos henv]
            have hiff :
                (∀ j : Fin L, ¬ (d ≤ j.val ∧ j.val < d + m) →
                  (if hj : a ≤ j.val ∧ j.val < a + (k'' + 2) then σ ⟨j.val - a, by omega⟩ else env j) =
                  (if hj : a ≤ j.val ∧ j.val < a + (k'' + 2) then τ ⟨j.val - a, by omega⟩ else env j)) ↔
                (∀ j : Fin L, ¬ (d ≤ j.val ∧ j.val < d + m) →
                  (if hj : a ≤ j.val ∧ j.val < a + (k'' + 2) then
                    (Fin.cons 0 (fun t : Fin (k'' + 1) => σ ⟨1 + t.val, by omega⟩) : BlockState n (k'' + 2)) ⟨j.val - a, by omega⟩ else env j) =
                  (if hj : a ≤ j.val ∧ j.val < a + (k'' + 2) then
                    (Fin.cons 0 (fun t : Fin (k'' + 1) => τ ⟨1 + t.val, by omega⟩) : BlockState n (k'' + 2)) ⟨j.val - a, by omega⟩ else env j)) := by
              constructor <;> intro hc j hj
              · by_cases hja : j.val = a
                · rw [dif_pos (by omega), dif_pos (by omega)]
                  have hz : (⟨j.val - a, by omega⟩ : Fin (k'' + 2)) = 0 := Fin.ext (by dsimp; omega)
                  rw [hz, Fin.cons_zero, Fin.cons_zero]
                · have hstep := hc j hj
                  by_cases hjin : a ≤ j.val ∧ j.val < a + (k'' + 2)
                  · rw [dif_pos hjin, dif_pos hjin] at hstep ⊢
                    have hsucc : (⟨j.val - a, by omega⟩ : Fin (k'' + 2)) = (⟨j.val - a - 1, by omega⟩ : Fin (k'' + 1)).succ :=
                      Fin.ext (by dsimp; omega)
                    rw [hsucc, Fin.cons_succ, Fin.cons_succ]
                    have hmk : (⟨1 + (j.val - a - 1), by omega⟩ : Fin (k'' + 2)) = ⟨j.val - a, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rwa [hmk]
                  · rw [dif_neg hjin, dif_neg hjin]
              · by_cases hja : j.val = a
                · rw [dif_pos (by omega), dif_pos (by omega)]
                  have hz : (⟨j.val - a, by omega⟩ : Fin (k'' + 2)) = 0 := Fin.ext (by dsimp; omega)
                  rw [hz]; exact h0
                · have hstep := hc j hj
                  by_cases hjin : a ≤ j.val ∧ j.val < a + (k'' + 2)
                  · rw [dif_pos hjin, dif_pos hjin] at hstep ⊢
                    have hsucc : (⟨j.val - a, by omega⟩ : Fin (k'' + 2)) = (⟨j.val - a - 1, by omega⟩ : Fin (k'' + 1)).succ :=
                      Fin.ext (by dsimp; omega)
                    rw [hsucc, Fin.cons_succ, Fin.cons_succ] at hstep
                    have hmk : (⟨1 + (j.val - a - 1), by omega⟩ : Fin (k'' + 2)) = ⟨j.val - a, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rwa [hmk] at hstep
                  · rw [dif_neg hjin, dif_neg hjin]
            by_cases hc : ∀ j : Fin L, ¬ (d ≤ j.val ∧ j.val < d + m) →
                (if hj : a ≤ j.val ∧ j.val < a + (k'' + 2) then σ ⟨j.val - a, by omega⟩ else env j) =
                (if hj : a ≤ j.val ∧ j.val < a + (k'' + 2) then τ ⟨j.val - a, by omega⟩ else env j)
            · rw [if_pos hc, if_pos (hiff.mp hc)]
              have harg : ∀ u : BlockState n (k'' + 2),
                  (fun t : Fin m => if hj : a ≤ d + t.val ∧ d + t.val < a + (k'' + 2) then u ⟨d + t.val - a, by omega⟩ else env ⟨d + t.val, by omega⟩) =
                  (fun t : Fin m => if hj : a ≤ d + t.val ∧ d + t.val < a + (k'' + 2) then
                    (Fin.cons 0 (fun s : Fin (k'' + 1) => u ⟨1 + s.val, by omega⟩) : BlockState n (k'' + 2)) ⟨d + t.val - a, by omega⟩ else env ⟨d + t.val, by omega⟩) := by
                intro u; funext t
                by_cases ht : a ≤ d + t.val ∧ d + t.val < a + (k'' + 2)
                · rw [dif_pos ht, dif_pos ht]
                  have hsucc : (⟨d + t.val - a, by omega⟩ : Fin (k'' + 2)) = (⟨d + t.val - a - 1, by omega⟩ : Fin (k'' + 1)).succ :=
                    Fin.ext (by dsimp; omega)
                  rw [hsucc, Fin.cons_succ]
                  congr 1; exact Fin.ext (by dsimp; omega)
                · rw [dif_neg ht, dif_neg ht]
              rw [harg σ, harg τ]
            · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
          · rw [if_neg henv, if_neg henv]
        · rw [if_neg (fun h => h0 (h 0 (by simp)))]
          simp only [extractSub, liftBlock, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
          rw [Finset.sum_eq_zero, mul_zero]
          intro env _
          by_cases henv : ∀ t : Fin (k'' + 2), env ⟨a + t.val, by omega⟩ = 0
          · rw [if_pos henv, if_neg]
            intro hc
            have := hc ⟨a, by omega⟩ (by dsimp; omega)
            dsimp only at this
            rw [dif_pos (by omega), dif_pos (by omega)] at this
            have hz : (⟨a - a, by omega⟩ : Fin (k'' + 2)) = 0 := Fin.ext (by dsimp; omega)
            rw [hz] at this; exact h0 this
          · rw [if_neg henv]
      rw [exactSub, hlift, projExactBlock_liftBlock_one]

lemma exactSub_liftBlock_miss_right {n L d m a k : ℕ} (hdm : d + m ≤ L) (hak : a + k ≤ L)
    (hk : 1 ≤ k) (hmiss : d + m < a + k) (M : BlockOp n m) :
    exactSub a k hak (liftBlock d hdm M) = 0 := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      have hdiag : ∃ c : ℂ, extractSub a 1 hak (liftBlock d hdm M) = c • (1 : BlockOp n 1) := by
        refine ⟨(extractSub a 1 hak (liftBlock d hdm M)) (fun _ => 0) (fun _ => 0), ?_⟩
        ext σ τ
        simp only [extractSub, liftBlock, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hst : σ = τ
        · subst hst; rw [if_pos rfl, mul_one]
          congr 1; apply Finset.sum_congr rfl; intro env _
          by_cases h0 : ∀ t : Fin 1, env ⟨a + t.val, by omega⟩ = 0
          · rw [if_pos h0, if_pos h0, if_pos (fun _ _ => rfl), if_pos (fun _ _ => trivial)]
            have harg : ∀ u : BlockState n 1,
                (fun t : Fin m => if hj : a ≤ d + t.val ∧ d + t.val < a + 1 then u ⟨d + t.val - a, by omega⟩ else env ⟨d + t.val, by omega⟩) =
                (fun t : Fin m => env ⟨d + t.val, by omega⟩) := by
              intro u; funext t; rw [dif_neg (by omega)]
            rw [harg σ, harg (fun _ => 0)]
          · rw [if_neg h0, if_neg h0]
        · rw [if_neg hst, mul_zero]
          have hne0 : σ 0 ≠ τ 0 := fun h => hst (by funext i; fin_cases i; exact h)
          rw [Finset.sum_eq_zero, mul_zero]
          intro env _
          by_cases h0 : ∀ t : Fin 1, env ⟨a + t.val, by omega⟩ = 0
          · rw [if_pos h0, if_neg]
            intro hc
            have := hc ⟨a, by omega⟩ (by dsimp; omega)
            dsimp only at this
            rw [dif_pos (by omega), dif_pos (by omega)] at this
            have hz : (⟨a - a, by omega⟩ : Fin 1) = 0 := Fin.ext (by dsimp; omega)
            rw [hz] at this; exact hne0 this
          · rw [if_neg h0]
      rcases hdiag with ⟨c, hc⟩
      rw [exactSub, hc, projExactBlock_smul, projExactBlock_one_one, smul_zero]
    | succ k'' =>
      let B : BlockOp n (k'' + 1) := Matrix.of fun σ' τ' =>
        (extractSub a (k'' + 2) hak (liftBlock d hdm M)) (Fin.snoc σ' 0) (Fin.snoc τ' 0)
      have hlift : extractSub a (k'' + 2) hak (liftBlock d hdm M) =
          liftBlock 0 (by omega : 0 + (k'' + 1) ≤ k'' + 2) B := by
        ext σ τ
        simp only [liftBlock, B, Matrix.of_apply]
        by_cases hlast : σ (Fin.last (k'' + 1)) = τ (Fin.last (k'' + 1))
        · rw [if_pos (by intro j hj; have hjl : j = Fin.last (k'' + 1) := Fin.ext (by have := j.isLt; simp; omega); subst hjl; exact hlast)]
          simp only [extractSub, liftBlock, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
          congr 1; apply Finset.sum_congr rfl; intro env _
          by_cases henv : ∀ t : Fin (k'' + 2), env ⟨a + t.val, by omega⟩ = 0
          · rw [if_pos henv, if_pos henv]
            have hiff :
                (∀ j : Fin L, ¬ (d ≤ j.val ∧ j.val < d + m) →
                  (if hj : a ≤ j.val ∧ j.val < a + (k'' + 2) then σ ⟨j.val - a, by omega⟩ else env j) =
                  (if hj : a ≤ j.val ∧ j.val < a + (k'' + 2) then τ ⟨j.val - a, by omega⟩ else env j)) ↔
                (∀ j : Fin L, ¬ (d ≤ j.val ∧ j.val < d + m) →
                  (if hj : a ≤ j.val ∧ j.val < a + (k'' + 2) then
                    (Fin.snoc (fun t : Fin (k'' + 1) => σ ⟨0 + t.val, by omega⟩) 0 : BlockState n (k'' + 2)) ⟨j.val - a, by omega⟩ else env j) =
                  (if hj : a ≤ j.val ∧ j.val < a + (k'' + 2) then
                    (Fin.snoc (fun t : Fin (k'' + 1) => τ ⟨0 + t.val, by omega⟩) 0 : BlockState n (k'' + 2)) ⟨j.val - a, by omega⟩ else env j)) := by
              constructor <;> intro hc j hj
              · by_cases hjal : j.val = a + (k'' + 1)
                · rw [dif_pos (by omega), dif_pos (by omega)]
                  have hl : (⟨j.val - a, by omega⟩ : Fin (k'' + 2)) = Fin.last (k'' + 1) := Fin.ext (by simp; omega)
                  rw [hl, Fin.snoc_last, Fin.snoc_last]
                · have hstep := hc j hj
                  by_cases hjin : a ≤ j.val ∧ j.val < a + (k'' + 2)
                  · rw [dif_pos hjin, dif_pos hjin] at hstep ⊢
                    have hcs : (⟨j.val - a, by omega⟩ : Fin (k'' + 2)) = (⟨j.val - a, by omega⟩ : Fin (k'' + 1)).castSucc :=
                      Fin.ext (by dsimp)
                    rw [hcs, Fin.snoc_castSucc, Fin.snoc_castSucc]
                    have hmk : (⟨0 + (j.val - a), by omega⟩ : Fin (k'' + 2)) = ⟨j.val - a, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rwa [hmk]
                  · rw [dif_neg hjin, dif_neg hjin]
              · by_cases hjal : j.val = a + (k'' + 1)
                · rw [dif_pos (by omega), dif_pos (by omega)]
                  have hl : (⟨j.val - a, by omega⟩ : Fin (k'' + 2)) = Fin.last (k'' + 1) := Fin.ext (by simp; omega)
                  rw [hl]; exact hlast
                · have hstep := hc j hj
                  by_cases hjin : a ≤ j.val ∧ j.val < a + (k'' + 2)
                  · rw [dif_pos hjin, dif_pos hjin] at hstep ⊢
                    have hcs : (⟨j.val - a, by omega⟩ : Fin (k'' + 2)) = (⟨j.val - a, by omega⟩ : Fin (k'' + 1)).castSucc :=
                      Fin.ext (by dsimp)
                    rw [hcs, Fin.snoc_castSucc, Fin.snoc_castSucc] at hstep
                    have hmk : (⟨0 + (j.val - a), by omega⟩ : Fin (k'' + 2)) = ⟨j.val - a, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rwa [hmk] at hstep
                  · rw [dif_neg hjin, dif_neg hjin]
            by_cases hc : ∀ j : Fin L, ¬ (d ≤ j.val ∧ j.val < d + m) →
                (if hj : a ≤ j.val ∧ j.val < a + (k'' + 2) then σ ⟨j.val - a, by omega⟩ else env j) =
                (if hj : a ≤ j.val ∧ j.val < a + (k'' + 2) then τ ⟨j.val - a, by omega⟩ else env j)
            · rw [if_pos hc, if_pos (hiff.mp hc)]
              have harg : ∀ u : BlockState n (k'' + 2),
                  (fun t : Fin m => if hj : a ≤ d + t.val ∧ d + t.val < a + (k'' + 2) then u ⟨d + t.val - a, by omega⟩ else env ⟨d + t.val, by omega⟩) =
                  (fun t : Fin m => if hj : a ≤ d + t.val ∧ d + t.val < a + (k'' + 2) then
                    (Fin.snoc (fun s : Fin (k'' + 1) => u ⟨0 + s.val, by omega⟩) 0 : BlockState n (k'' + 2)) ⟨d + t.val - a, by omega⟩ else env ⟨d + t.val, by omega⟩) := by
                intro u; funext t
                by_cases ht : a ≤ d + t.val ∧ d + t.val < a + (k'' + 2)
                · rw [dif_pos ht, dif_pos ht]
                  have hcs : (⟨d + t.val - a, by omega⟩ : Fin (k'' + 2)) = (⟨d + t.val - a, by omega⟩ : Fin (k'' + 1)).castSucc :=
                    Fin.ext (by dsimp)
                  rw [hcs, Fin.snoc_castSucc]
                  congr 1; exact Fin.ext (by dsimp; omega)
                · rw [dif_neg ht, dif_neg ht]
              rw [harg σ, harg τ]
            · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
          · rw [if_neg henv, if_neg henv]
        · rw [if_neg (fun h => hlast (h (Fin.last (k'' + 1)) (by simp)))]
          simp only [extractSub, liftBlock, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
          rw [Finset.sum_eq_zero, mul_zero]
          intro env _
          by_cases henv : ∀ t : Fin (k'' + 2), env ⟨a + t.val, by omega⟩ = 0
          · rw [if_pos henv, if_neg]
            intro hc
            have := hc ⟨a + (k'' + 1), by omega⟩ (by dsimp; omega)
            dsimp only at this
            rw [dif_pos (by omega), dif_pos (by omega)] at this
            have hl : (⟨a + (k'' + 1) - a, by omega⟩ : Fin (k'' + 2)) = Fin.last (k'' + 1) := Fin.ext (by simp)
            rw [hl] at this; exact hlast this
          · rw [if_neg henv]
      rw [exactSub, hlift, projExactBlock_liftBlock_zero]

lemma exactSub_liftBlock {n L d m a k : ℕ} (hdm : d + m ≤ L) (hak : a + k ≤ L) (hk : 1 ≤ k)
    (M : BlockOp n m) :
    exactSub a k hak (liftBlock d hdm M) =
      if h : d ≤ a ∧ a + k ≤ d + m then exactSub (a - d) k (by omega) M else 0 := by
  by_cases h : d ≤ a ∧ a + k ≤ d + m
  · rw [dif_pos h, exactSub, exactSub, extractSub_liftBlock_inside hdm hak h.1 h.2 M]
  · rw [dif_neg h]
    by_cases hlt : a < d
    · exact exactSub_liftBlock_miss_left hdm hak hk hlt M
    · exact exactSub_liftBlock_miss_right hdm hak hk (by omega) M

lemma exactSub_self {n k : ℕ} (M : BlockOp n k) (hM : IsTracelessBlock k M) :
    exactSub 0 k (by omega) M = M := by
  rw [exactSub, extractSub_self, projExactBlock_eq_self _ _ hM]

/-! ### Formal Infinite-Chain Local Operators `InfOp n` -/

/-- A formal finite-range local operator on the infinite spin-`n/2` chain `ℤ`,
represented uniquely by its endpoint-traceless exact-support blocks `blk i k : BlockOp n k`
supported on `[i, i + k)`. -/
@[ext]
structure InfOp (n : ℕ) where
  blk : ℤ → (k : ℕ) → BlockOp n k
  exact : ∀ i k, IsTracelessBlock k (blk i k)
  zero_at_zero : ∀ i, blk i 0 = 0
  fin_range : ∃ R : ℕ, ∀ i k, R < k → blk i k = 0

/-- `A` has interaction range at most `R`. -/
def InfOp.HasRange {n : ℕ} (A : InfOp n) (R : ℕ) : Prop :=
  ∀ i k, R < k → A.blk i k = 0

lemma InfOp.exists_range {n : ℕ} (A : InfOp n) : ∃ R : ℕ, A.HasRange R := A.fin_range

noncomputable def InfOp.zero (n : ℕ) : InfOp n where
  blk := fun _ _ => 0
  exact := fun _ _ => isTracelessBlock_zero _
  zero_at_zero := fun _ => rfl
  fin_range := ⟨0, fun _ _ _ => rfl⟩

noncomputable instance (n : ℕ) : Zero (InfOp n) := ⟨InfOp.zero n⟩

@[simp] lemma InfOp.zero_blk {n : ℕ} (i : ℤ) (k : ℕ) : (0 : InfOp n).blk i k = 0 := rfl

noncomputable def InfOp.add {n : ℕ} (A B : InfOp n) : InfOp n where
  blk := fun i k => A.blk i k + B.blk i k
  exact := fun i k => isTracelessBlock_add (A.exact i k) (B.exact i k)
  zero_at_zero := fun i => by simp [A.zero_at_zero, B.zero_at_zero]
  fin_range := by
    rcases A.fin_range with ⟨RA, hRA⟩
    rcases B.fin_range with ⟨RB, hRB⟩
    exact ⟨max RA RB, fun i k hk => by
      rw [hRA i k (lt_of_le_of_lt (le_max_left _ _) hk),
          hRB i k (lt_of_le_of_lt (le_max_right _ _) hk), add_zero]⟩

noncomputable instance (n : ℕ) : Add (InfOp n) := ⟨InfOp.add⟩

@[simp] lemma InfOp.add_blk {n : ℕ} (A B : InfOp n) (i : ℤ) (k : ℕ) :
    (A + B).blk i k = A.blk i k + B.blk i k := rfl

noncomputable def InfOp.neg {n : ℕ} (A : InfOp n) : InfOp n where
  blk := fun i k => -A.blk i k
  exact := fun i k => isTracelessBlock_neg (A.exact i k)
  zero_at_zero := fun i => by simp [A.zero_at_zero]
  fin_range := by
    rcases A.fin_range with ⟨RA, hRA⟩
    exact ⟨RA, fun i k hk => by rw [hRA i k hk, neg_zero]⟩

noncomputable instance (n : ℕ) : Neg (InfOp n) := ⟨InfOp.neg⟩

@[simp] lemma InfOp.neg_blk {n : ℕ} (A : InfOp n) (i : ℤ) (k : ℕ) :
    (-A).blk i k = -A.blk i k := rfl

noncomputable def InfOp.sub {n : ℕ} (A B : InfOp n) : InfOp n where
  blk := fun i k => A.blk i k - B.blk i k
  exact := fun i k => isTracelessBlock_sub (A.exact i k) (B.exact i k)
  zero_at_zero := fun i => by simp [A.zero_at_zero, B.zero_at_zero]
  fin_range := by
    rcases A.fin_range with ⟨RA, hRA⟩
    rcases B.fin_range with ⟨RB, hRB⟩
    exact ⟨max RA RB, fun i k hk => by
      rw [hRA i k (lt_of_le_of_lt (le_max_left _ _) hk),
          hRB i k (lt_of_le_of_lt (le_max_right _ _) hk), sub_zero]⟩

noncomputable instance (n : ℕ) : Sub (InfOp n) := ⟨InfOp.sub⟩

@[simp] lemma InfOp.sub_blk {n : ℕ} (A B : InfOp n) (i : ℤ) (k : ℕ) :
    (A - B).blk i k = A.blk i k - B.blk i k := rfl

noncomputable def InfOp.smul {n : ℕ} (c : ℂ) (A : InfOp n) : InfOp n where
  blk := fun i k => c • A.blk i k
  exact := fun i k => isTracelessBlock_smul c (A.exact i k)
  zero_at_zero := fun i => by simp [A.zero_at_zero]
  fin_range := by
    rcases A.fin_range with ⟨RA, hRA⟩
    exact ⟨RA, fun i k hk => by rw [hRA i k hk, smul_zero]⟩

noncomputable instance (n : ℕ) : SMul ℂ (InfOp n) := ⟨InfOp.smul⟩

@[simp] lemma InfOp.smul_blk {n : ℕ} (c : ℂ) (A : InfOp n) (i : ℤ) (k : ℕ) :
    (c • A).blk i k = c • A.blk i k := rfl

noncomputable instance (n : ℕ) : AddCommGroup (InfOp n) where
  add_assoc a b c := InfOp.ext (funext fun i => funext fun k => add_assoc (a.blk i k) (b.blk i k) (c.blk i k))
  zero_add a := InfOp.ext (funext fun i => funext fun k => zero_add (a.blk i k))
  add_zero a := InfOp.ext (funext fun i => funext fun k => add_zero (a.blk i k))
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := InfOp.ext (funext fun i => funext fun k => neg_add_cancel (a.blk i k))
  add_comm a b := InfOp.ext (funext fun i => funext fun k => add_comm (a.blk i k) (b.blk i k))
  sub_eq_add_neg a b := InfOp.ext (funext fun i => funext fun k => sub_eq_add_neg (a.blk i k) (b.blk i k))

noncomputable instance (n : ℕ) : Module ℂ (InfOp n) where
  one_smul a := InfOp.ext (funext fun i => funext fun k => one_smul ℂ (a.blk i k))
  mul_smul c d a := InfOp.ext (funext fun i => funext fun k => mul_smul c d (a.blk i k))
  smul_zero c := InfOp.ext (funext fun i => funext fun k => smul_zero c)
  smul_add c a b := InfOp.ext (funext fun i => funext fun k => smul_add c (a.blk i k) (b.blk i k))
  add_smul c d a := InfOp.ext (funext fun i => funext fun k => add_smul c d (a.blk i k))
  zero_smul a := InfOp.ext (funext fun i => funext fun k => zero_smul ℂ (a.blk i k))

/-- Lattice translation by `m : ℤ`: moves a block on `[i - m, i - m + k)` to `[i, i + k)`. -/
noncomputable def infShift {n : ℕ} (m : ℤ) (A : InfOp n) : InfOp n where
  blk := fun i k => A.blk (i - m) k
  exact := fun i k => A.exact (i - m) k
  zero_at_zero := fun i => A.zero_at_zero (i - m)
  fin_range := by
    rcases A.fin_range with ⟨R, hR⟩
    exact ⟨R, fun i k hk => hR (i - m) k hk⟩

@[simp] lemma infShift_blk {n : ℕ} (m : ℤ) (A : InfOp n) (i : ℤ) (k : ℕ) :
    (infShift m A).blk i k = A.blk (i - m) k := rfl

/-- Translation invariance on `ℤ`. -/
def IsTransInv {n : ℕ} (A : InfOp n) : Prop :=
  ∀ i j : ℤ, ∀ k : ℕ, A.blk i k = A.blk j k

lemma isTransInv_iff_shift_one {n : ℕ} (A : InfOp n) :
    IsTransInv A ↔ infShift 1 A = A := by
  constructor
  · intro h; exact InfOp.ext (funext fun i => funext fun k => h (i - 1) i k)
  · intro h i j k
    have hstep : ∀ m : ℤ, A.blk m k = A.blk 0 k := by
      intro m
      induction m using Int.induction_on with
      | zero => rfl
      | succ a ih =>
        have h1 := congr_arg (fun X : InfOp n => X.blk ((a : ℤ) + 1) k) h
        simp only [infShift_blk, add_sub_cancel_right] at h1
        rw [← h1, ih]
      | pred a ih =>
        have h1 := congr_arg (fun X : InfOp n => X.blk (-(a : ℤ)) k) h
        simp only [infShift_blk] at h1
        rw [h1, ih]
    rw [hstep i, hstep j]

/-- The Hokkyo / Tetelman boost operator `B[A]` on `ℤ`: multiplies each block starting at `i` by `i`. -/
noncomputable def boostOp {n : ℕ} (A : InfOp n) : InfOp n where
  blk := fun i k => (i : ℂ) • A.blk i k
  exact := fun i k => isTracelessBlock_smul _ (A.exact i k)
  zero_at_zero := fun i => by simp [A.zero_at_zero]
  fin_range := by
    rcases A.fin_range with ⟨R, hR⟩
    exact ⟨R, fun i k hk => by rw [hR i k hk, smul_zero]⟩

@[simp] lemma boostOp_blk {n : ℕ} (A : InfOp n) (i : ℤ) (k : ℕ) :
    (boostOp A).blk i k = (i : ℂ) • A.blk i k := rfl

lemma infShift_boostOp {n : ℕ} (A : InfOp n) (hA : IsTransInv A) :
    infShift 1 (boostOp A) = boostOp A - A := by
  refine InfOp.ext (funext fun i => funext fun k => ?_)
  simp only [infShift_blk, boostOp_blk, InfOp.sub_blk, hA (i - 1) i k, Int.cast_sub, Int.cast_one,
    sub_smul, one_smul]

/-! ### Finite-Window Realization `winOp` and Infinite-Chain Commutator `infComm` -/

/-- Restrict `A : InfOp n` (with range `≤ R`) to the finite window `[a, a + W)` in `BlockOp n W`. -/
noncomputable def winOp {n : ℕ} (A : InfOp n) (R : ℕ) (a : ℤ) (W : ℕ) : BlockOp n W :=
  ∑ p ∈ Finset.Ico a (a + (W : ℤ)),
    ∑ r ∈ Finset.Icc 1 R,
      if h : (p - a).toNat + r ≤ W then
        liftBlock (p - a).toNat h (A.blk p r)
      else 0

lemma winOp_range_eq {n : ℕ} (A : InfOp n) {R₁ R₂ : ℕ} (h1 : A.HasRange R₁) (h2 : A.HasRange R₂)
    (a : ℤ) (W : ℕ) : winOp A R₁ a W = winOp A R₂ a W := by
  have hle : ∀ R : ℕ, R₁ ≤ R → winOp A R₁ a W = winOp A R a W := by
    intro R hle
    simp only [winOp]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_subset (Finset.Icc_subset_Icc_right hle)
    intro r hr_in hr
    simp only [Finset.mem_Icc] at hr_in hr
    split_ifs with h
    · rw [h1 p r (by omega), liftBlock_zero]
    · rfl
  rw [hle (max R₁ R₂) (le_max_left _ _)]
  symm
  simp only [winOp]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right R₁ R₂))
  intro r hr_in hr
  simp only [Finset.mem_Icc] at hr_in hr
  split_ifs with h
  · rw [h2 p r (by omega), liftBlock_zero]
  · rfl

lemma winOp_zero {n : ℕ} (R : ℕ) (a : ℤ) (W : ℕ) :
    winOp (0 : InfOp n) R a W = 0 := by
  simp [winOp, liftBlock_zero]

lemma winOp_add {n : ℕ} (A B : InfOp n) (R : ℕ) (a : ℤ) (W : ℕ) :
    winOp (A + B) R a W = winOp A R a W + winOp B R a W := by
  simp only [winOp, InfOp.add_blk, liftBlock_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro r _
  split_ifs <;> simp

lemma winOp_smul {n : ℕ} (c : ℂ) (A : InfOp n) (R : ℕ) (a : ℤ) (W : ℕ) :
    winOp (c • A) R a W = c • winOp A R a W := by
  simp only [winOp, InfOp.smul_blk, liftBlock_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro r _
  split_ifs <;> simp

/-- Exact-range-`k` block at site `i` of `[A, B]` computed inside a padded finite window
`[i - (RA + RB), i + k + (RA + RB))`. -/
noncomputable def infCommBlk {n : ℕ} (A B : InfOp n) (RA RB : ℕ) (i : ℤ) (k : ℕ) : BlockOp n k :=
  if hk : k = 0 then 0
  else
    let P := RA + RB
    exactSub P k (by omega : P + k ≤ P + k + P)
      (comm (winOp A RA (i - (P : ℤ)) (P + k + P)) (winOp B RB (i - (P : ℤ)) (P + k + P)))

/-- Key invariance lemma: any window `[a, a + W)` with padding `≥ RA + RB` on both sides of
`[i, i + k)` produces the exact same `exactSub (i - a) k` of `[winOp A, winOp B]`. -/
lemma exactSub_comm_winOp_eq {n : ℕ} (A B : InfOp n) (RA RB : ℕ)
    (hRA : A.HasRange RA) (hRB : B.HasRange RB)
    (i : ℤ) (k : ℕ) (hk : 1 ≤ k) (a : ℤ) (W : ℕ)
    (hleft : a + (RA + RB : ℤ) ≤ i) (hright : i + (k : ℤ) + (RA + RB : ℤ) ≤ a + (W : ℤ)) :
    exactSub (i - a).toNat k (by omega)
      (comm (winOp A RA a W) (winOp B RB a W)) =
    infCommBlk A B RA RB i k := by
  set P := RA + RB
  have hne0 : k ≠ 0 := by omega
  simp only [infCommBlk, dif_neg hne0]
  let pairTerm (p : ℤ) (r : ℕ) (q : ℤ) (s : ℕ) : BlockOp n k :=
    let u := min p q
    let v := max (p + (r : ℤ)) (q + (s : ℤ))
    if h : p < q + (s : ℤ) ∧ q < p + (r : ℤ) ∧ u ≤ i ∧ i + (k : ℤ) ≤ v then
      exactSub (L := (v - u).toNat) (i - u).toNat k (by dsimp only [u, v] at h ⊢; omega)
        (comm (liftBlock (p - u).toNat (by omega) (A.blk p r))
              (liftBlock (q - u).toNat (by omega) (B.blk q s)))
    else 0
  have hexpand : ∀ (b : ℤ) (U : ℕ) (hl : b + (P : ℤ) ≤ i) (hr : i + (k : ℤ) + (P : ℤ) ≤ b + (U : ℤ)),
      exactSub (i - b).toNat k (by omega) (comm (winOp A RA b U) (winOp B RB b U)) =
      ∑ p ∈ Finset.Ico (i - (P : ℤ)) (i + (k : ℤ) + (P : ℤ)),
      ∑ r ∈ Finset.Icc 1 RA,
      ∑ q ∈ Finset.Ico (i - (P : ℤ)) (i + (k : ℤ) + (P : ℤ)),
      ∑ s ∈ Finset.Icc 1 RB,
        pairTerm p r q s := by
    intro b U hl hr
    have hcomm_sum : comm (winOp A RA b U) (winOp B RB b U) =
        ∑ p ∈ Finset.Ico b (b + (U : ℤ)), ∑ r ∈ Finset.Icc 1 RA,
        ∑ q ∈ Finset.Ico b (b + (U : ℤ)), ∑ s ∈ Finset.Icc 1 RB,
          comm (if hp : (p - b).toNat + r ≤ U then liftBlock (p - b).toNat hp (A.blk p r) else 0)
               (if hq : (q - b).toNat + s ≤ U then liftBlock (q - b).toNat hq (B.blk q s) else 0) := by
      simp_rw [winOp, comm_sum_left, comm_sum_right]
    rw [hcomm_sum]
    simp only [exactSub_sum]
    have hterm_eq : ∀ p ∈ Finset.Ico b (b + (U : ℤ)), ∀ r ∈ Finset.Icc 1 RA,
        ∀ q ∈ Finset.Ico b (b + (U : ℤ)), ∀ s ∈ Finset.Icc 1 RB,
        exactSub (i - b).toNat k (by omega)
          (comm (if hp : (p - b).toNat + r ≤ U then liftBlock (p - b).toNat hp (A.blk p r) else 0)
                (if hq : (q - b).toNat + s ≤ U then liftBlock (q - b).toNat hq (B.blk q s) else 0)) =
        pairTerm p r q s := by
      intro p hp_mem r hr_mem q hq_mem s hs_mem
      simp only [Finset.mem_Ico] at hp_mem hq_mem
      simp only [Finset.mem_Icc] at hr_mem hs_mem
      dsimp only [pairTerm]
      by_cases hov : p < q + (s : ℤ) ∧ q < p + (r : ℤ)
      · set u := min p q
        set v := max (p + (r : ℤ)) (q + (s : ℤ))
        have huv_len : v - u ≤ (P : ℤ) := by omega
        by_cases hcov : u ≤ i ∧ i + (k : ℤ) ≤ v
        · have hp_in : (p - b).toNat + r ≤ U := by omega
          have hq_in : (q - b).toNat + s ≤ U := by omega
          rw [dif_pos hp_in, dif_pos hq_in, dif_pos ⟨hov.1, hov.2, hcov.1, hcov.2⟩]
          have hlift_p : liftBlock (p - b).toNat hp_in (A.blk p r) =
              liftBlock (u - b).toNat (by omega : (u - b).toNat + (v - u).toNat ≤ U)
                (liftBlock (p - u).toNat (by omega) (A.blk p r)) := by
            rw [liftBlock_comp]; congr 1; omega
          have hlift_q : liftBlock (q - b).toNat hq_in (B.blk q s) =
              liftBlock (u - b).toNat (by omega : (u - b).toNat + (v - u).toNat ≤ U)
                (liftBlock (q - u).toNat (by omega) (B.blk q s)) := by
            rw [liftBlock_comp]; congr 1; omega
          rw [hlift_p, hlift_q, ← liftBlock_comm, exactSub_liftBlock (by omega) (by omega) hk]
          rw [dif_pos (by omega)]
          congr 1; omega
        · rw [dif_neg (show ¬ (p < q + (s : ℤ) ∧ q < p + (r : ℤ) ∧ u ≤ i ∧ i + (k : ℤ) ≤ v) from fun h => hcov ⟨h.2.2.1, h.2.2.2⟩)]
          by_cases hp_in : (p - b).toNat + r ≤ U
          · by_cases hq_in : (q - b).toNat + s ≤ U
            · rw [dif_pos hp_in, dif_pos hq_in]
              have huv_in : (u - b).toNat + (v - u).toNat ≤ U := by omega
              have hlift_p : liftBlock (p - b).toNat hp_in (A.blk p r) =
                  liftBlock (u - b).toNat huv_in (liftBlock (p - u).toNat (by omega) (A.blk p r)) := by
                rw [liftBlock_comp]; congr 1; omega
              have hlift_q : liftBlock (q - b).toNat hq_in (B.blk q s) =
                  liftBlock (u - b).toNat huv_in (liftBlock (q - u).toNat (by omega) (B.blk q s)) := by
                rw [liftBlock_comp]; congr 1; omega
              rw [hlift_p, hlift_q, ← liftBlock_comm, exactSub_liftBlock huv_in (by omega) hk]
              rw [dif_neg (by omega)]
            · rw [dif_pos hp_in, dif_neg hq_in]; simp [comm, exactSub_zero]
          · rw [dif_neg hp_in]; simp [comm, exactSub_zero]
      · rw [dif_neg (show ¬ (p < q + (s : ℤ) ∧ q < p + (r : ℤ) ∧ min p q ≤ i ∧ i + (k : ℤ) ≤ max (p + (r : ℤ)) (q + (s : ℤ))) from fun h => hov ⟨h.1, h.2.1⟩)]
        by_cases hp_in : (p - b).toNat + r ≤ U
        · by_cases hq_in : (q - b).toNat + s ≤ U
          · rw [dif_pos hp_in, dif_pos hq_in]
            have hdisj : (p - b).toNat + r ≤ (q - b).toNat ∨ (q - b).toNat + s ≤ (p - b).toNat := by omega
            rw [liftBlock_comm_disjoint _ _ hp_in hq_in hdisj, exactSub_zero]
          · rw [dif_pos hp_in, dif_neg hq_in]; simp [comm, exactSub_zero]
        · rw [dif_neg hp_in]; simp [comm, exactSub_zero]
    have hsub : Finset.Ico (i - (P : ℤ)) (i + (k : ℤ) + (P : ℤ)) ⊆ Finset.Ico b (b + (U : ℤ)) := by
      intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega
    have hzero_p : ∀ p, p ∉ Finset.Ico (i - (P : ℤ)) (i + (k : ℤ) + (P : ℤ)) →
        ∀ r ∈ Finset.Icc 1 RA, ∀ q, ∀ s ∈ Finset.Icc 1 RB, pairTerm p r q s = 0 := by
      intro p hp r hr q s hs
      simp only [Finset.mem_Ico] at hp; simp only [Finset.mem_Icc] at hr hs
      dsimp only [pairTerm]; rw [dif_neg]; intro ⟨h1, h2, h3, h4⟩; omega
    have hzero_q : ∀ p, ∀ r ∈ Finset.Icc 1 RA, ∀ q, q ∉ Finset.Ico (i - (P : ℤ)) (i + (k : ℤ) + (P : ℤ)) →
        ∀ s ∈ Finset.Icc 1 RB, pairTerm p r q s = 0 := by
      intro p r hr q hq s hs
      simp only [Finset.mem_Ico] at hq; simp only [Finset.mem_Icc] at hr hs
      dsimp only [pairTerm]; rw [dif_neg]; intro ⟨h1, h2, h3, h4⟩; omega
    trans (∑ p ∈ Finset.Ico b (b + (U : ℤ)), ∑ r ∈ Finset.Icc 1 RA,
           ∑ q ∈ Finset.Ico b (b + (U : ℤ)), ∑ s ∈ Finset.Icc 1 RB, pairTerm p r q s)
    · apply Finset.sum_congr rfl; intro p hp
      apply Finset.sum_congr rfl; intro r hr
      apply Finset.sum_congr rfl; intro q hq
      apply Finset.sum_congr rfl; intro s hs
      exact hterm_eq p hp r hr q hq s hs
    · symm
      refine Finset.sum_subset hsub ?_ |>.trans ?_
      · intro p _ hp
        apply Finset.sum_eq_zero; intro r hr
        apply Finset.sum_eq_zero; intro q _
        apply Finset.sum_eq_zero; intro s hs
        exact hzero_p p hp r hr q s hs
      · apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro r hr
        exact Finset.sum_subset hsub (fun q _ hq => by
          apply Finset.sum_eq_zero; intro s hs; exact hzero_q p r hr q hq s hs)
  rw [hexpand a W hleft hright]
  have h2 := hexpand (i - (P : ℤ)) (P + k + P) (by omega) (by omega)
  have hsub_eq : (i - (i - (P : ℤ))).toNat = P := by omega
  rw [← h2]; congr 1

/-- `infCommBlk` is independent of the choice of range bounds `RA, RB`. -/
lemma infCommBlk_indep {n : ℕ} (A B : InfOp n) {RA₁ RA₂ RB₁ RB₂ : ℕ}
    (hA1 : A.HasRange RA₁) (hA2 : A.HasRange RA₂) (hB1 : B.HasRange RB₁) (hB2 : B.HasRange RB₂)
    (i : ℤ) (k : ℕ) :
    infCommBlk A B RA₁ RB₁ i k = infCommBlk A B RA₂ RB₂ i k := by
  by_cases hk : k = 0
  · simp [infCommBlk, hk]
  · set P := max (RA₁ + RB₁) (RA₂ + RB₂)
    have h1 := exactSub_comm_winOp_eq A B RA₁ RB₁ hA1 hB1 i k (by omega) (i - (P : ℤ)) (P + k + P) (by omega) (by omega)
    have h2 := exactSub_comm_winOp_eq A B RA₂ RB₂ hA2 hB2 i k (by omega) (i - (P : ℤ)) (P + k + P) (by omega) (by omega)
    rw [← h1, ← h2, winOp_range_eq A hA1 hA2, winOp_range_eq B hB1 hB2]

/-- Helper: `exactSub` of `comm (winOp A RA b U) (winOp B RB b U)` vanishes whenever `RA + RB < k`. -/
lemma exactSub_comm_winOp_zero_of_gt {n : ℕ} (A B : InfOp n) (RA RB : ℕ)
    (i : ℤ) (k : ℕ) (hk : RA + RB < k) (b : ℤ) (U : ℕ) (hb : b ≤ i) (hU : (i - b).toNat + k ≤ U) :
    exactSub (i - b).toNat k hU (comm (winOp A RA b U) (winOp B RB b U)) = 0 := by
  have hk1 : 1 ≤ k := by omega
  have hcomm_sum : comm (winOp A RA b U) (winOp B RB b U) =
      ∑ p ∈ Finset.Ico b (b + (U : ℤ)), ∑ r ∈ Finset.Icc 1 RA,
      ∑ q ∈ Finset.Ico b (b + (U : ℤ)), ∑ s ∈ Finset.Icc 1 RB,
        comm (if hp : (p - b).toNat + r ≤ U then liftBlock (p - b).toNat hp (A.blk p r) else 0)
             (if hq : (q - b).toNat + s ≤ U then liftBlock (q - b).toNat hq (B.blk q s) else 0) := by
    simp_rw [winOp, comm_sum_left, comm_sum_right]
  rw [hcomm_sum]; simp only [exactSub_sum]
  apply Finset.sum_eq_zero; intro p hp
  apply Finset.sum_eq_zero; intro r hr
  apply Finset.sum_eq_zero; intro q hq
  apply Finset.sum_eq_zero; intro s hs
  simp only [Finset.mem_Ico] at hp hq; simp only [Finset.mem_Icc] at hr hs
  by_cases hp_in : (p - b).toNat + r ≤ U
  · by_cases hq_in : (q - b).toNat + s ≤ U
    · rw [dif_pos hp_in, dif_pos hq_in]
      by_cases hov : p < q + (s : ℤ) ∧ q < p + (r : ℤ)
      · set u := min p q
        set v := max (p + (r : ℤ)) (q + (s : ℤ))
        have huv_in : (u - b).toNat + (v - u).toNat ≤ U := by omega
        have hlp : liftBlock (p - b).toNat hp_in (A.blk p r) =
            liftBlock (u - b).toNat huv_in (liftBlock (p - u).toNat (by omega) (A.blk p r)) := by
          rw [liftBlock_comp]; congr 1; omega
        have hlq : liftBlock (q - b).toNat hq_in (B.blk q s) =
            liftBlock (u - b).toNat huv_in (liftBlock (q - u).toNat (by omega) (B.blk q s)) := by
          rw [liftBlock_comp]; congr 1; omega
        rw [hlp, hlq, ← liftBlock_comm, exactSub_liftBlock huv_in hU hk1]
        rw [dif_neg (by omega)]
      · have hdisj : (p - b).toNat + r ≤ (q - b).toNat ∨ (q - b).toNat + s ≤ (p - b).toNat := by omega
        rw [liftBlock_comm_disjoint _ _ hp_in hq_in hdisj, exactSub_zero]
    · rw [dif_pos hp_in, dif_neg hq_in]; simp [comm, exactSub_zero]
  · rw [dif_neg hp_in]; simp [comm, exactSub_zero]

/-- The Lie bracket `[A, B]` of two finite-range local operators on the infinite chain `ℤ`. -/
noncomputable def infComm {n : ℕ} (A B : InfOp n) : InfOp n where
  blk := fun i k => infCommBlk A B (Classical.choose A.fin_range) (Classical.choose B.fin_range) i k
  exact := fun i k => by
    dsimp only [infCommBlk]
    split_ifs
    · exact isTracelessBlock_zero _
    · exact exactSub_isTraceless _ _
  zero_at_zero := fun i => by simp [infCommBlk]
  fin_range := by
    refine ⟨Classical.choose A.fin_range + Classical.choose B.fin_range, fun i k hk => ?_⟩
    set RA := Classical.choose A.fin_range
    set RB := Classical.choose B.fin_range
    have hRA : A.HasRange RA := Classical.choose_spec A.fin_range
    have hRB : B.HasRange RB := Classical.choose_spec B.fin_range
    rw [← exactSub_comm_winOp_eq A B RA RB hRA hRB i k (by omega)
      (i - ((RA + RB : ℕ) : ℤ)) ((RA + RB) + k + (RA + RB)) (by omega) (by omega)]
    exact exactSub_comm_winOp_zero_of_gt A B RA RB i k hk _ _ (by omega) (by omega)

lemma infComm_blk_eq_window {n : ℕ} (A B : InfOp n) {RA RB : ℕ}
    (hRA : A.HasRange RA) (hRB : B.HasRange RB)
    (i : ℤ) (k : ℕ) (hk : 1 ≤ k) (a : ℤ) (W : ℕ)
    (hleft : a + (RA + RB : ℤ) ≤ i) (hright : i + (k : ℤ) + (RA + RB : ℤ) ≤ a + (W : ℤ)) :
    (infComm A B).blk i k =
    exactSub (i - a).toNat k (by omega) (comm (winOp A RA a W) (winOp B RB a W)) := by
  change infCommBlk A B (Classical.choose A.fin_range) (Classical.choose B.fin_range) i k = _
  rw [infCommBlk_indep A B (Classical.choose_spec A.fin_range) hRA (Classical.choose_spec B.fin_range) hRB]
  exact (exactSub_comm_winOp_eq A B RA RB hRA hRB i k hk a W hleft hright).symm

lemma infComm_hasRange {n : ℕ} (A B : InfOp n) {RA RB : ℕ}
    (hRA : A.HasRange RA) (hRB : B.HasRange RB) :
    (infComm A B).HasRange (RA + RB) := by
  intro i k hk
  set P := RA + RB
  rw [infComm_blk_eq_window A B hRA hRB i k (by omega) (i - (P : ℤ)) (P + k + P) (by omega) (by omega)]
  exact exactSub_comm_winOp_zero_of_gt A B RA RB i k hk _ _ (by omega) (by omega)

/-! ### Lie Algebra Axioms for `infComm` -/

lemma infComm_antisymm {n : ℕ} (A B : InfOp n) : infComm A B = -infComm B A := by
  rcases A.fin_range with ⟨RA, hRA⟩
  rcases B.fin_range with ⟨RB, hRB⟩
  refine InfOp.ext (funext fun i => funext fun k => ?_)
  by_cases hk : k = 0
  · subst hk; simp [(infComm A B).zero_at_zero, (infComm B A).zero_at_zero]
  · set P := RA + RB
    rw [InfOp.neg_blk,
        infComm_blk_eq_window A B hRA hRB i k (by omega) (i - (P : ℤ)) (P + k + P) (by omega) (by omega),
        infComm_blk_eq_window B A hRB hRA i k (by omega) (i - (P : ℤ)) (P + k + P) (by omega) (by omega),
        ← exactSub_neg]
    congr 1; simp [comm]

lemma infComm_self {n : ℕ} (A : InfOp n) : infComm A A = 0 := by
  rcases A.fin_range with ⟨RA, hRA⟩
  refine InfOp.ext (funext fun i => funext fun k => ?_)
  by_cases hk : k = 0
  · subst hk; simp [(infComm A A).zero_at_zero]
  · set P := RA + RA
    rw [InfOp.zero_blk,
        infComm_blk_eq_window A A hRA hRA i k (by omega) (i - (P : ℤ)) (P + k + P) (by omega) (by omega)]
    simp [comm, exactSub_zero]

lemma infComm_zero_left {n : ℕ} (B : InfOp n) : infComm (0 : InfOp n) B = 0 := by
  rcases B.fin_range with ⟨RB, hRB⟩
  refine InfOp.ext (funext fun i => funext fun k => ?_)
  by_cases hk : k = 0
  · subst hk; simp [(infComm 0 B).zero_at_zero]
  · rw [InfOp.zero_blk,
        infComm_blk_eq_window 0 B (RA := 0) (fun _ _ _ => rfl) hRB i k (by omega) (i - (RB : ℤ)) (RB + k + RB) (by omega) (by omega)]
    simp [winOp_zero, comm, exactSub_zero]

lemma infComm_zero_right {n : ℕ} (A : InfOp n) : infComm A (0 : InfOp n) = 0 := by
  rw [infComm_antisymm, infComm_zero_left, neg_zero]

lemma infComm_add_left {n : ℕ} (A₁ A₂ B : InfOp n) :
    infComm (A₁ + A₂) B = infComm A₁ B + infComm A₂ B := by
  rcases A₁.fin_range with ⟨R1, hR1⟩
  rcases A₂.fin_range with ⟨R2, hR2⟩
  rcases B.fin_range with ⟨RB, hRB⟩
  set RA := max R1 R2
  have h1 : A₁.HasRange RA := fun i k hk => hR1 i k (lt_of_le_of_lt (le_max_left _ _) hk)
  have h2 : A₂.HasRange RA := fun i k hk => hR2 i k (lt_of_le_of_lt (le_max_right _ _) hk)
  have h12 : (A₁ + A₂).HasRange RA := fun i k hk => by simp [h1 i k hk, h2 i k hk]
  refine InfOp.ext (funext fun i => funext fun k => ?_)
  by_cases hk : k = 0
  · subst hk; simp [(infComm (A₁ + A₂) B).zero_at_zero, (infComm A₁ B).zero_at_zero, (infComm A₂ B).zero_at_zero]
  · set P := RA + RB
    rw [InfOp.add_blk,
        infComm_blk_eq_window (A₁ + A₂) B h12 hRB i k (by omega) (i - (P : ℤ)) (P + k + P) (by omega) (by omega),
        infComm_blk_eq_window A₁ B h1 hRB i k (by omega) (i - (P : ℤ)) (P + k + P) (by omega) (by omega),
        infComm_blk_eq_window A₂ B h2 hRB i k (by omega) (i - (P : ℤ)) (P + k + P) (by omega) (by omega),
        ← exactSub_add, winOp_add]
    congr 1; simp only [comm, add_mul, mul_add]; abel

lemma infComm_add_right {n : ℕ} (A B₁ B₂ : InfOp n) :
    infComm A (B₁ + B₂) = infComm A B₁ + infComm A B₂ := by
  rw [infComm_antisymm, infComm_add_left, neg_add, ← infComm_antisymm, ← infComm_antisymm]

lemma infComm_neg_left {n : ℕ} (A B : InfOp n) : infComm (-A) B = -infComm A B := by
  have h0 := infComm_add_left A (-A) B
  rw [add_neg_cancel, infComm_zero_left] at h0
  exact eq_neg_of_add_eq_zero_right h0.symm

lemma infComm_sub_left {n : ℕ} (A₁ A₂ B : InfOp n) :
    infComm (A₁ - A₂) B = infComm A₁ B - infComm A₂ B := by
  rw [sub_eq_add_neg, infComm_add_left, infComm_neg_left, ← sub_eq_add_neg]

lemma infComm_sub_right {n : ℕ} (A B₁ B₂ : InfOp n) :
    infComm A (B₁ - B₂) = infComm A B₁ - infComm A B₂ := by
  rw [infComm_antisymm, infComm_sub_left, neg_sub]
  rw [infComm_antisymm B₂ A, infComm_antisymm B₁ A]; abel

lemma infComm_smul_left {n : ℕ} (c : ℂ) (A B : InfOp n) :
    infComm (c • A) B = c • infComm A B := by
  rcases A.fin_range with ⟨RA, hRA⟩
  rcases B.fin_range with ⟨RB, hRB⟩
  have hcA : (c • A).HasRange RA := fun i k hk => by simp [hRA i k hk]
  refine InfOp.ext (funext fun i => funext fun k => ?_)
  by_cases hk : k = 0
  · subst hk; simp [(infComm (c • A) B).zero_at_zero, (infComm A B).zero_at_zero]
  · set P := RA + RB
    rw [InfOp.smul_blk,
        infComm_blk_eq_window (c • A) B hcA hRB i k (by omega) (i - (P : ℤ)) (P + k + P) (by omega) (by omega),
        infComm_blk_eq_window A B hRA hRB i k (by omega) (i - (P : ℤ)) (P + k + P) (by omega) (by omega),
        ← exactSub_smul, winOp_smul]
    congr 1; simp [comm, smul_sub]

lemma infComm_smul_right {n : ℕ} (c : ℂ) (A B : InfOp n) :
    infComm A (c • B) = c • infComm A B := by
  rw [infComm_antisymm, infComm_smul_left, infComm_antisymm B A, smul_neg, neg_neg]

lemma winOp_infShift {n : ℕ} (m : ℤ) (A : InfOp n) (R : ℕ) (a : ℤ) (W : ℕ) :
    winOp (infShift m A) R a W = winOp A R (a - m) W := by
  simp only [winOp, infShift_blk]
  refine Finset.sum_bij (fun p _ => p - m) ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_Ico] at hp ⊢; omega
  · intro p1 _ p2 _ heq; omega
  · intro q hq; simp only [Finset.mem_Ico] at hq
    exact ⟨q + m, by simp only [Finset.mem_Ico]; omega, by omega⟩
  · intro p _
    apply Finset.sum_congr rfl; intro r _
    have heq : (p - a).toNat = (p - m - (a - m)).toNat := by congr 1; omega
    split_ifs with h1 h2
    · congr 1
    · omega
    · omega
    · rfl

lemma infComm_shift {n : ℕ} (m : ℤ) (A B : InfOp n) :
    infShift m (infComm A B) = infComm (infShift m A) (infShift m B) := by
  rcases A.fin_range with ⟨RA, hRA⟩
  rcases B.fin_range with ⟨RB, hRB⟩
  have hRA' : (infShift m A).HasRange RA := fun i k hk => hRA (i - m) k hk
  have hRB' : (infShift m B).HasRange RB := fun i k hk => hRB (i - m) k hk
  refine InfOp.ext (funext fun i => funext fun k => ?_)
  by_cases hk : k = 0
  · subst hk; simp [(infComm A B).zero_at_zero, (infComm (infShift m A) (infShift m B)).zero_at_zero]
  · set P := RA + RB
    rw [infShift_blk,
        infComm_blk_eq_window A B hRA hRB (i - m) k (by omega) (i - m - (P : ℤ)) (P + k + P) (by omega) (by omega),
        infComm_blk_eq_window (infShift m A) (infShift m B) hRA' hRB' i k (by omega) (i - (P : ℤ)) (P + k + P) (by omega) (by omega),
        winOp_infShift, winOp_infShift]
    have ha : i - (P : ℤ) - m = i - m - (P : ℤ) := by omega
    rw [ha]; congr 1; omega

/-- Helper for Jacobi: inside a large window `[a, a + W)`, the nested commutator
`exactSub (i - a) k (comm (winOp A) (comm (winOp B) (winOp C)))` equals `(infComm A (infComm B C)).blk i k`. -/
lemma exactSub_nested_comm_winOp {n : ℕ} (A B C : InfOp n) {RA RB RC : ℕ}
    (hRA : A.HasRange RA) (hRB : B.HasRange RB) (hRC : C.HasRange RC)
    (i : ℤ) (k : ℕ) (hk : 1 ≤ k) (a : ℤ) (W : ℕ)
    (P : ℕ) (hP : RA + RB + RC ≤ P)
    (hleft : a + (2 * P : ℤ) ≤ i) (hright : i + (k : ℤ) + (2 * P : ℤ) ≤ a + (W : ℤ)) :
    exactSub (i - a).toNat k (by omega)
      (comm (winOp A RA a W) (comm (winOp B RB a W) (winOp C RC a W))) =
    (infComm A (infComm B C)).blk i k := by
  set M := comm (winOp B RB a W) (winOp C RC a W)
  have hBC : (infComm B C).HasRange (RB + RC) := infComm_hasRange B C hRB hRC
  rw [infComm_blk_eq_window A (infComm B C) hRA hBC i k hk a W (by omega) (by omega)]
  have hW1 : 1 ≤ W := by omega
  have hM_decomp := block_canon_decomp hW1 M
  have hscalar_comm : comm (winOp A RA a W) (condExpEmpty M) = 0 := by
    simp only [condExpEmpty, comm, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, sub_self]
  have hLHS : exactSub (i - a).toNat k (by omega) (comm (winOp A RA a W) M) =
      ∑ b : Fin W, ∑ d : Fin (b.val + 1),
        exactSub (i - a).toNat k (by omega)
          (comm (winOp A RA a W)
            (liftBlock d.val (by omega : d.val + (b.val + 1 - d.val) ≤ W)
              (exactSub d.val (b.val + 1 - d.val) (by omega) M))) := by
    conv_lhs => rw [hM_decomp]
    rw [show comm (winOp A RA a W) (condExpEmpty M + ∑ b : Fin W, ∑ d : Fin (b.val + 1),
          liftBlock d.val (by omega : d.val + (b.val + 1 - d.val) ≤ W)
            (exactSub d.val (b.val + 1 - d.val) (by omega) M)) =
        ∑ b : Fin W, ∑ d : Fin (b.val + 1),
          comm (winOp A RA a W)
            (liftBlock d.val (by omega : d.val + (b.val + 1 - d.val) ≤ W)
              (exactSub d.val (b.val + 1 - d.val) (by omega) M)) by
      have hadd : ∀ X Y : BlockOp n W, comm (winOp A RA a W) (X + Y) = comm (winOp A RA a W) X + comm (winOp A RA a W) Y := by
        intro X Y; simp only [comm, mul_add, add_mul]; abel
      rw [hadd, hscalar_comm, zero_add]
      simp_rw [comm_sum_right]]
    simp only [exactSub_sum]
  -- Rewrite `winOp (infComm B C) (RB + RC) a W` as a sum over `b : Fin W, d : Fin (b.val + 1)`
  have hwin : winOp (infComm B C) (RB + RC) a W =
      ∑ b : Fin W, ∑ d : Fin (b.val + 1),
        liftBlock d.val (by omega : d.val + (b.val + 1 - d.val) ≤ W)
          ((infComm B C).blk (a + (d.val : ℤ)) (b.val + 1 - d.val)) := by
    have h1 : winOp (infComm B C) (RB + RC) a W = winOp (infComm B C) W a W :=
      winOp_range_eq (infComm B C) hBC (fun i' k' hk' => hBC i' k' (by omega)) a W
    rw [h1]
    simp only [winOp]
    -- Reindex `(p ∈ Ico a (a + W), r ∈ Icc 1 W, (p-a)+r ≤ W)` <-> `(b : Fin W, d : Fin (b.val + 1))`
    -- via `p = a + d`, `r = b + 1 - d`, `b = (p - a) + r - 1`!
    rw [Finset.sum_sigma' (Finset.Ico a (a + (W : ℤ))) (fun _ => Finset.Icc 1 W), Finset.sum_sigma' Finset.univ (fun b : Fin W => Finset.univ)]
    have hfilt : (∑ x ∈ (Finset.Ico a (a + (W : ℤ))).sigma (fun _ => Finset.Icc 1 W),
        if h : (x.1 - a).toNat + x.2 ≤ W then
          liftBlock (x.1 - a).toNat h ((infComm B C).blk x.1 x.2)
        else 0) =
      ∑ x ∈ ((Finset.Ico a (a + (W : ℤ))).sigma (fun _ => Finset.Icc 1 W)).filter
          (fun x => (x.1 - a).toNat + x.2 ≤ W),
        if h : (x.1 - a).toNat + x.2 ≤ W then
          liftBlock (x.1 - a).toNat h ((infComm B C).blk x.1 x.2)
        else 0 := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x _ hx
      simp only [Finset.mem_filter] at hx
      have hnot : ¬ ((x.1 - a).toNat + x.2 ≤ W) := fun h => hx ⟨by assumption, h⟩
      rw [dif_neg hnot]
    rw [hfilt]
    refine Finset.sum_bij (fun x hx =>
      (⟨⟨(x.1 - a).toNat + x.2 - 1, by
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc] at hx; omega⟩,
       ⟨(x.1 - a).toNat, by
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc] at hx; dsimp; omega⟩⟩ :
        (b : Fin W) × Fin (b.val + 1))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨p1, r1⟩ hx1 ⟨p2, r2⟩ hx2 heq
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc] at hx1 hx2
      have hfst : (p1 - a).toNat + r1 - 1 = (p2 - a).toNat + r2 - 1 :=
        congr_arg (fun y => y.1.val) heq
      have hsnd : (p1 - a).toNat = (p2 - a).toNat := by
        have := congr_arg (fun y => y.2.val) heq; exact this
      simp only [Sigma.mk.inj_iff, heq_eq_eq]
      constructor <;> omega
    · intro ⟨b, d⟩ _
      have hb := b.isLt; have hd := d.isLt
      refine ⟨⟨a + (d.val : ℤ), b.val + 1 - d.val⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc]; omega
      · refine Sigma.ext (Fin.ext (by dsimp; omega)) ?_
        rw [Fin.heq_ext_iff (by dsimp; omega)]
        dsimp; omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc] at hx
      rw [dif_pos hx.2]
      have hcast : ∀ (d1 d2 r1 r2 : ℕ) (p1 p2 : ℤ) (h1 : d1 + r1 ≤ W) (h2 : d2 + r2 ≤ W),
          d1 = d2 → r1 = r2 → p1 = p2 →
          liftBlock d1 h1 ((infComm B C).blk p1 r1) = liftBlock d2 h2 ((infComm B C).blk p2 r2) := by
        rintro _ _ _ _ _ _ _ _ rfl rfl rfl; rfl
      exact hcast _ _ _ _ _ _ _ _ rfl (by dsimp; omega) (by dsimp; omega)
  have hRHS : exactSub (i - a).toNat k (by omega) (comm (winOp A RA a W) (winOp (infComm B C) (RB + RC) a W)) =
      ∑ b : Fin W, ∑ d : Fin (b.val + 1),
        exactSub (i - a).toNat k (by omega)
          (comm (winOp A RA a W)
            (liftBlock d.val (by omega : d.val + (b.val + 1 - d.val) ≤ W)
              ((infComm B C).blk (a + (d.val : ℤ)) (b.val + 1 - d.val)))) := by
    rw [hwin]
    simp only [comm_sum_right, exactSub_sum]
  rw [hLHS, hRHS]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro d _
  set l := b.val + 1 - d.val
  have hl1 : 1 ≤ l := by omega
  by_cases hl_big : RB + RC < l
  · rw [hBC (a + (d.val : ℤ)) l hl_big, liftBlock_zero]
    have hM0 : exactSub d.val l (by omega) M = 0 := by
      have h := exactSub_comm_winOp_zero_of_gt B C RB RC (a + (d.val : ℤ)) l hl_big a W (by omega) (by omega)
      have hidx : (a + (d.val : ℤ) - a).toNat = d.val := by omega
      rw [← h]; congr 1; exact hidx.symm
    rw [hM0, liftBlock_zero]
  · by_cases hdeep : RB + RC ≤ d.val ∧ d.val + l + (RB + RC) ≤ W
    · have heq : exactSub d.val l (by omega) M = (infComm B C).blk (a + (d.val : ℤ)) l := by
        have h := infComm_blk_eq_window B C hRB hRC (a + (d.val : ℤ)) l hl1 a W (by omega) (by omega)
        have hidx : (a + (d.val : ℤ) - a).toNat = d.val := by omega
        rw [h]; congr 1; exact hidx.symm
      rw [heq]
    · have hbdry : ∀ X : BlockOp n l,
          exactSub (i - a).toNat k (by omega) (comm (winOp A RA a W) (liftBlock d.val (by omega) X)) = 0 := by
        intro X
        have hsum : comm (winOp A RA a W) (liftBlock d.val (by omega) X) =
            ∑ p ∈ Finset.Ico a (a + (W : ℤ)), ∑ r ∈ Finset.Icc 1 RA,
              comm (if hp : (p - a).toNat + r ≤ W then liftBlock (p - a).toNat hp (A.blk p r) else 0)
                   (liftBlock d.val (by omega) X) := by
          simp only [winOp, comm_sum_left]
        rw [hsum]; simp only [exactSub_sum]
        apply Finset.sum_eq_zero; intro p hp
        apply Finset.sum_eq_zero; intro r hr
        simp only [Finset.mem_Ico] at hp; simp only [Finset.mem_Icc] at hr
        by_cases hp_in : (p - a).toNat + r ≤ W
        · rw [dif_pos hp_in]
          set p0 := (p - a).toNat
          by_cases hov : p0 < d.val + l ∧ d.val < p0 + r
          · set u := min p0 d.val
            set v := max (p0 + r) (d.val + l)
            have huv_in : u + (v - u) ≤ W := by omega
            have hlp : liftBlock p0 hp_in (A.blk p r) =
                liftBlock u huv_in (liftBlock (p0 - u) (by omega) (A.blk p r)) := by
              rw [liftBlock_comp]; congr 1; omega
            have hlx : liftBlock d.val (by omega) X =
                liftBlock u huv_in (liftBlock (d.val - u) (by omega) X) := by
              rw [liftBlock_comp]; congr 1; omega
            rw [hlp, hlx, ← liftBlock_comm, exactSub_liftBlock huv_in (by omega) hk]
            rw [dif_neg (by omega)]
          · have hdisj : p0 + r ≤ d.val ∨ d.val + l ≤ p0 := by omega
            rw [liftBlock_comm_disjoint _ _ hp_in (by omega) hdisj, exactSub_zero]
        · rw [dif_neg hp_in]; simp [comm, exactSub_zero]
      rw [hbdry, hbdry]

/-- The Jacobi identity for `infComm` on `InfOp n`! -/
theorem infComm_jacobi {n : ℕ} (A B C : InfOp n) :
    infComm A (infComm B C) + infComm B (infComm C A) + infComm C (infComm A B) = 0 := by
  rcases A.fin_range with ⟨RA, hRA⟩
  rcases B.fin_range with ⟨RB, hRB⟩
  rcases C.fin_range with ⟨RC, hRC⟩
  set P := RA + RB + RC
  refine InfOp.ext (funext fun i => funext fun k => ?_)
  by_cases hk : k = 0
  · subst hk
    simp [(infComm A (infComm B C)).zero_at_zero,
          (infComm B (infComm C A)).zero_at_zero,
          (infComm C (infComm A B)).zero_at_zero]
  · set a : ℤ := i - (2 * P : ℤ)
    set W := 2 * P + k + 2 * P
    simp only [InfOp.add_blk, InfOp.zero_blk]
    rw [← exactSub_nested_comm_winOp A B C hRA hRB hRC i k (by omega) a W P (by omega) (by omega) (by omega),
        ← exactSub_nested_comm_winOp B C A hRB hRC hRA i k (by omega) a W P (by omega) (by omega) (by omega),
        ← exactSub_nested_comm_winOp C A B hRC hRA hRB i k (by omega) a W P (by omega) (by omega) (by omega),
        ← exactSub_add, ← exactSub_add]
    have hjac : comm (winOp A RA a W) (comm (winOp B RB a W) (winOp C RC a W)) +
                comm (winOp B RB a W) (comm (winOp C RC a W) (winOp A RA a W)) +
                comm (winOp C RC a W) (comm (winOp A RA a W) (winOp B RB a W)) = 0 := by
      simp only [comm]; noncomm_ring
    rw [hjac, exactSub_zero]


/-! ## Part 2B: Ring Wrapping `toRing`, Hokkyo Lemma 9, Theorem 1, and Corollary 2 (Closing `E02-Hboost`) -/

lemma condExpEmpty_comm {n L : ℕ} (A B : BlockOp n L) :
    condExpEmpty (comm A B) = 0 := by
  simp only [condExpEmpty, comm, Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self, zero_smul,
    smul_zero]

lemma embedRing_conjTranspose {n N : ℕ} [NeZero N] {k : ℕ} (i : ZMod N) (A : BlockOp n k) :
    (embedRing i A)ᴴ = embedRing i Aᴴ := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, embedRing, Matrix.of_apply]
  by_cases h : ∀ x : ZMod N, (∀ t : Fin k, x ≠ i + (t.val : ZMod N)) → τ x = σ x
  · have h' : ∀ x : ZMod N, (∀ t : Fin k, x ≠ i + (t.val : ZMod N)) → σ x = τ x :=
      fun x hx => (h x hx).symm
    rw [if_pos h, if_pos h']
  · have h' : ¬ ∀ x : ZMod N, (∀ t : Fin k, x ≠ i + (t.val : ZMod N)) → σ x = τ x :=
      fun hc => h (fun x hx => (hc x hx).symm)
    rw [if_neg h, if_neg h', star_zero]

lemma embedRing_comm {n N : ℕ} [NeZero N] {k : ℕ} (hk : k ≤ N) (i : ZMod N) (A B : BlockOp n k) :
    embedRing i (comm A B) = comm (embedRing i A) (embedRing i B) := by
  simp only [comm, embedRing_sub, embedRing_mul hk]

lemma embedRing_comm_disjoint {n N : ℕ} [NeZero N] {k1 k2 : ℕ}
    (i1 i2 : ZMod N) (hdisj : ∀ (t1 : Fin k1) (t2 : Fin k2), i1 + (t1.val : ZMod N) ≠ i2 + (t2.val : ZMod N))
    (A : BlockOp n k1) (B : BlockOp n k2) :
    comm (embedRing i1 A) (embedRing i2 B) = 0 := by
  have hmul : embedRing i1 A * embedRing i2 B = embedRing i2 B * embedRing i1 A := by
    ext σ τ
    simp only [Matrix.mul_apply, embedRing, Matrix.of_apply]
    let μL : RingState n N := fun x =>
      if ∃ t1 : Fin k1, x = i1 + (t1.val : ZMod N) then τ x else σ x
    let μR : RingState n N := fun x =>
      if ∃ t2 : Fin k2, x = i2 + (t2.val : ZMod N) then τ x else σ x
    rw [Finset.sum_eq_single μL]
    · rw [Finset.sum_eq_single μR]
      · by_cases hout : ∀ x : ZMod N, (∀ t1 : Fin k1, x ≠ i1 + (t1.val : ZMod N)) →
            (∀ t2 : Fin k2, x ≠ i2 + (t2.val : ZMod N)) → σ x = τ x
        · have hL1 : ∀ x : ZMod N, (∀ t1 : Fin k1, x ≠ i1 + (t1.val : ZMod N)) → σ x = μL x := by
            intro x hx; dsimp [μL]; rw [if_neg (fun ⟨t1, h⟩ => hx t1 h)]
          have hL2 : ∀ x : ZMod N, (∀ t2 : Fin k2, x ≠ i2 + (t2.val : ZMod N)) → μL x = τ x := by
            intro x hx; dsimp [μL]
            by_cases hx1 : ∃ t1 : Fin k1, x = i1 + (t1.val : ZMod N)
            · rw [if_pos hx1]
            · rw [if_neg hx1]; exact hout x (fun t1 h => hx1 ⟨t1, h⟩) hx
          have hR1 : ∀ x : ZMod N, (∀ t2 : Fin k2, x ≠ i2 + (t2.val : ZMod N)) → σ x = μR x := by
            intro x hx; dsimp [μR]; rw [if_neg (fun ⟨t2, h⟩ => hx t2 h)]
          have hR2 : ∀ x : ZMod N, (∀ t1 : Fin k1, x ≠ i1 + (t1.val : ZMod N)) → μR x = τ x := by
            intro x hx; dsimp [μR]
            by_cases hx2 : ∃ t2 : Fin k2, x = i2 + (t2.val : ZMod N)
            · rw [if_pos hx2]
            · rw [if_neg hx2]; exact hout x hx (fun t2 h => hx2 ⟨t2, h⟩)
          rw [if_pos hL1, if_pos hL2, if_pos hR1, if_pos hR2, mul_comm]
          have hμL1 : (fun t1 : Fin k1 => μL (i1 + (t1.val : ZMod N))) = fun t1 => τ (i1 + (t1.val : ZMod N)) := by
            funext t1; dsimp [μL]; rw [if_pos ⟨t1, rfl⟩]
          have hμL2 : (fun t2 : Fin k2 => μL (i2 + (t2.val : ZMod N))) = fun t2 => σ (i2 + (t2.val : ZMod N)) := by
            funext t2; dsimp [μL]; rw [if_neg (fun ⟨t1, h⟩ => hdisj t1 t2 h.symm)]
          have hμR2 : (fun t2 : Fin k2 => μR (i2 + (t2.val : ZMod N))) = fun t2 => τ (i2 + (t2.val : ZMod N)) := by
            funext t2; dsimp [μR]; rw [if_pos ⟨t2, rfl⟩]
          have hμR1 : (fun t1 : Fin k1 => μR (i1 + (t1.val : ZMod N))) = fun t1 => σ (i1 + (t1.val : ZMod N)) := by
            funext t1; dsimp [μR]; rw [if_neg (fun ⟨t2, h⟩ => hdisj t1 t2 h)]
          rw [hμL1, hμL2, hμR1, hμR2]
        · push_neg at hout
          rcases hout with ⟨x, hx1, hx2, hne⟩
          have hL2 : ¬ ∀ y : ZMod N, (∀ t2 : Fin k2, y ≠ i2 + (t2.val : ZMod N)) → μL y = τ y := by
            intro h; have := h x hx2; dsimp [μL] at this
            rw [if_neg (fun ⟨t1, h1⟩ => hx1 t1 h1)] at this; exact hne this
          have hR2 : ¬ ∀ y : ZMod N, (∀ t1 : Fin k1, y ≠ i1 + (t1.val : ZMod N)) → μR y = τ y := by
            intro h; have := h x hx1; dsimp [μR] at this
            rw [if_neg (fun ⟨t2, h2⟩ => hx2 t2 h2)] at this; exact hne this
          rw [if_neg hL2, if_neg hR2, mul_zero, mul_zero]
      · intro μ _ hne
        by_cases h1 : ∀ x : ZMod N, (∀ t2 : Fin k2, x ≠ i2 + (t2.val : ZMod N)) → σ x = μ x
        · by_cases h2 : ∀ x : ZMod N, (∀ t1 : Fin k1, x ≠ i1 + (t1.val : ZMod N)) → μ x = τ x
          · exfalso; apply hne; funext x; dsimp [μR]
            by_cases hx2 : ∃ t2 : Fin k2, x = i2 + (t2.val : ZMod N)
            · rw [if_pos hx2]; rcases hx2 with ⟨t2, rfl⟩
              exact h2 _ (fun t1 h => hdisj t1 t2 h.symm)
            · rw [if_neg hx2]; exact (h1 x (fun t2 h => hx2 ⟨t2, h⟩)).symm
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro μ _ hne
      by_cases h1 : ∀ x : ZMod N, (∀ t1 : Fin k1, x ≠ i1 + (t1.val : ZMod N)) → σ x = μ x
      · by_cases h2 : ∀ x : ZMod N, (∀ t2 : Fin k2, x ≠ i2 + (t2.val : ZMod N)) → μ x = τ x
        · exfalso; apply hne; funext x; dsimp [μL]
          by_cases hx1 : ∃ t1 : Fin k1, x = i1 + (t1.val : ZMod N)
          · rw [if_pos hx1]; rcases hx1 with ⟨t1, rfl⟩
            exact h2 _ (fun t2 h => hdisj t1 t2 h)
          · rw [if_neg hx1]; exact (h1 x (fun t1 h => hx1 ⟨t1, h⟩)).symm
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp [comm, hmul]

/-- Wrap a translation-invariant `InfOp n` of range `≤ R` onto the periodic ring `ZMod N`. -/
noncomputable def toRing {n : ℕ} (N : ℕ) [NeZero N] (A : InfOp n) (R : ℕ) : RingOp n N :=
  ∑ m ∈ Finset.Icc 1 R, ∑ j : ZMod N, embedRing j (A.blk 0 m)

lemma toRing_range_eq {n N : ℕ} [NeZero N] (A : InfOp n) {R₁ R₂ : ℕ}
    (h1 : A.HasRange R₁) (h2 : A.HasRange R₂) :
    toRing N A R₁ = toRing N A R₂ := by
  have hle : ∀ R : ℕ, R₁ ≤ R → toRing N A R₁ = toRing N A R := by
    intro R hle
    simp only [toRing]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle) ?_
    intro m hm_in hm
    simp only [Finset.mem_Icc] at hm_in hm
    apply Finset.sum_eq_zero; intro j _
    rw [h1 0 m (by omega), embedRing_zero]
  rw [hle (max R₁ R₂) (le_max_left _ _)]
  symm
  simp only [toRing]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right R₁ R₂)) ?_
  intro m hm_in hm
  simp only [Finset.mem_Icc] at hm_in hm
  apply Finset.sum_eq_zero; intro j _
  rw [h2 0 m (by omega), embedRing_zero]

lemma toRing_zero {n N : ℕ} [NeZero N] (R : ℕ) :
    toRing N (0 : InfOp n) R = 0 := by
  simp [toRing, embedRing_zero]

lemma toRing_conjTranspose {n N : ℕ} [NeZero N] (A : InfOp n) (R : ℕ)
    (hH : ∀ m, (A.blk 0 m)ᴴ = A.blk 0 m) :
    (toRing N A R)ᴴ = toRing N A R := by
  simp only [toRing, Matrix.conjTranspose_sum, embedRing_conjTranspose, hH]

/-- Injectivity of `toRing` on translation-invariant operators of range `≤ R` when `2 * R ≤ N`. -/
theorem toRing_injective {n N : ℕ} [NeZero N] (A : InfOp n) (R : ℕ)
    (hTI : IsTransInv A) (hR : A.HasRange R) (hN : 2 * R ≤ N)
    (h0 : toRing N A R = 0) : A = 0 := by
  have hblk0 : ∀ m : ℕ, A.blk 0 m = 0 := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0; exact A.zero_at_zero 0
    · by_cases hmR : m ≤ R
      · exact ring_exact_range_unique (n := n) (N := N) (r := R) hN
          (fun _ k => A.blk 0 k) (fun _ k => A.exact 0 k) h0 0 m (by omega) hmR
      · exact hR 0 m (by omega)
  refine InfOp.ext (funext fun i => funext fun k => ?_)
  rw [hTI i 0 k, hblk0 k, InfOp.zero_blk]

/-- Helper: `toRing N (infComm A B) (RA + RB) = comm (toRing N A RA) (toRing N B RB)`
for translation-invariant `A, B` whenever `2 * (RA + RB) < N`. -/
theorem toRing_infComm {n N : ℕ} [NeZero N] (A B : InfOp n) (RA RB : ℕ)
    (hTIA : IsTransInv A) (hTIB : IsTransInv B)
    (hRA : A.HasRange RA) (hRB : B.HasRange RB)
    (hN : 2 * (RA + RB) < N) :
    toRing N (infComm A B) (RA + RB) = comm (toRing N A RA) (toRing N B RB) := by
  -- Use `ring_exact_range_unique`? Even more directly: expand RHS, apply `block_canon_decomp`
  -- to each overlapping pair commutator, and match with LHS!
  -- Step 1: Rewrite RHS by reindexing `j = i + (d : ZMod N)`.
  have hRHS_expand : comm (toRing N A RA) (toRing N B RB) =
      ∑ r ∈ Finset.Icc 1 RA, ∑ s ∈ Finset.Icc 1 RB, ∑ i : ZMod N,
        ∑ d ∈ Finset.Ico (-(s : ℤ) + 1) (r : ℤ),
          comm (embedRing (N := N) i (A.blk 0 r))
               (embedRing (N := N) (i + (d : ZMod N)) (B.blk 0 s)) := by
    rw [toRing, toRing]
    simp_rw [comm_sum_left]
    simp_rw [comm_sum_right]
    -- Rearrange sum order: `r, i, s, j` -> `r, s, i, j`
    apply Finset.sum_congr rfl; intro r hr
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s hs
    simp only [Finset.mem_Icc] at hr hs
    apply Finset.sum_congr rfl; intro i _
    -- Keep only `j = i + d` for `d ∈ Ico (-(s-1)) r`; all other `j` are disjoint!
    let S : Finset (ZMod N) := (Finset.Ico (-(s : ℤ) + 1) (r : ℤ)).image (fun d : ℤ => i + (d : ZMod N))
    have hsub : (∑ j : ZMod N, comm (embedRing (N := N) i (A.blk 0 r)) (embedRing (N := N) j (B.blk 0 s))) =
        ∑ j ∈ S, comm (embedRing (N := N) i (A.blk 0 r)) (embedRing (N := N) j (B.blk 0 s)) := by
      symm; refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro j _ hj
      apply embedRing_comm_disjoint
      intro t1 t2 heq
      apply hj
      simp only [S, Finset.mem_image, Finset.mem_Ico]
      refine ⟨(t1.val : ℤ) - (t2.val : ℤ), by have := t1.isLt; have := t2.isLt; omega, ?_⟩
      push_cast
      linear_combination heq
    rw [hsub]
    rw [Finset.sum_image]
    intro d1 hd1 d2 hd2 heq
    simp only [Finset.mem_coe, Finset.mem_Ico] at hd1 hd2
    have hdiff : ((d1 - d2 : ℤ) : ZMod N) = 0 := by push_cast; linear_combination heq
    have hdvd : (N : ℤ) ∣ (d1 - d2) := (ZMod.intCast_zmod_eq_zero_iff_dvd (d1 - d2) N).mp hdiff
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq; omega
  -- Step 2: For each `(r, s, d)` with `1 ≤ r ≤ RA`, `1 ≤ s ≤ RB`, `-(s-1) ≤ d < r`,
  -- lift `A.blk 0 r` and `B.blk 0 s` into their union `[u, v)` of length `L = v - u ≤ r + s ≤ RA + RB < N`,
  -- and apply `block_canon_decomp` (noting `condExpEmpty (comm _ _) = 0`).
  have hpair_decomp : ∀ (r : ℕ) (hr : r ∈ Finset.Icc 1 RA) (s : ℕ) (hs : s ∈ Finset.Icc 1 RB)
      (d : ℤ) (hd : d ∈ Finset.Ico (-(s : ℤ) + 1) (r : ℤ)),
      let u : ℤ := min 0 d
      let v : ℤ := max (r : ℤ) (d + (s : ℤ))
      let L : ℕ := (v - u).toNat
      let C : BlockOp n L :=
        comm (liftBlock (m := L) (0 - u).toNat (by dsimp [L]; omega) (A.blk 0 r))
             (liftBlock (m := L) (d - u).toNat (by dsimp [L]; omega) (B.blk 0 s))
      (∑ i : ZMod N, comm (embedRing (N := N) i (A.blk 0 r))
                          (embedRing (N := N) (i + (d : ZMod N)) (B.blk 0 s))) =
      ∑ b : Fin L, ∑ a : Fin (b.val + 1),
        ∑ i : ZMod N, embedRing (N := N) i
          (exactSub a.val (b.val + 1 - a.val) (by omega) C) := by
    intro r hr s hs d hd
    simp only [Finset.mem_Icc] at hr hs
    simp only [Finset.mem_Ico] at hd
    intro u v L C
    have hL1 : 1 ≤ L := by dsimp [L, u, v]; omega
    have hLN : L ≤ N := by dsimp [L, u, v]; omega
    have hterm : ∀ i : ZMod N,
        comm (embedRing (N := N) i (A.blk 0 r))
             (embedRing (N := N) (i + (d : ZMod N)) (B.blk 0 s)) =
        embedRing (N := N) (i + (u : ZMod N)) C := by
      intro i
      have hu0 : u ≤ 0 := min_le_left _ _
      have hud : u ≤ d := min_le_right _ _
      have hrv : (r : ℤ) ≤ v := le_max_left _ _
      have hdsv : d + (s : ℤ) ≤ v := le_max_right _ _
      have h1 : embedRing (N := N) i (A.blk 0 r) =
          embedRing (N := N) (i + (u : ZMod N)) (liftBlock (m := L) (0 - u).toNat (by dsimp [L]; omega) (A.blk 0 r)) := by
        rw [embedRing_liftBlock hLN]; congr 1
        have hzu : ((0 - u).toNat : ℤ) = -u := by dsimp [u]; omega
        have hcast : (((0 - u).toNat : ℕ) : ZMod N) = -(u : ZMod N) := by
          rw [← Int.cast_natCast (R := ZMod N), hzu, Int.cast_neg]
        rw [hcast]; ring
      have h2 : embedRing (N := N) (i + (d : ZMod N)) (B.blk 0 s) =
          embedRing (N := N) (i + (u : ZMod N)) (liftBlock (m := L) (d - u).toNat (by dsimp [L]; omega) (B.blk 0 s)) := by
        rw [embedRing_liftBlock hLN]; congr 1
        have hzu : ((d - u).toNat : ℤ) = d - u := by dsimp [u]; omega
        have hcast : (((d - u).toNat : ℕ) : ZMod N) = (d : ZMod N) - (u : ZMod N) := by
          rw [← Int.cast_natCast (R := ZMod N), hzu, Int.cast_sub]
        rw [hcast]; ring
      rw [h1, h2, ← embedRing_comm hLN]
    simp_rw [hterm]
    have hC : C = ∑ b : Fin L, ∑ a : Fin (b.val + 1),
        liftBlock a.val (by omega : a.val + (b.val + 1 - a.val) ≤ L)
          (exactSub a.val (b.val + 1 - a.val) (by omega) C) := by
      have hc := block_canon_decomp hL1 C
      rw [condExpEmpty_comm, zero_add] at hc
      exact hc
    conv_lhs => arg 2; ext i; rw [hC, embedRing_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    conv_lhs => arg 2; ext i; rw [embedRing_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    -- Reindex `i ↦ i + u + a` on `ZMod N`!
    refine Finset.sum_bij (fun i _ => i + (u : ZMod N) + (a.val : ZMod N)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i1 _ i2 _ heq; linear_combination heq
    · intro j _; exact ⟨j - (u : ZMod N) - (a.val : ZMod N), Finset.mem_univ _, by ring⟩
    · intro i _; rw [embedRing_liftBlock hLN]
  -- Step 3: Compare both sides by `extractRing` + `projExactBlock`? Even simpler:
  -- rewrite each `(r, s, d)` in `hRHS_expand` using `hpair_decomp`, regroup by exact length `k ∈ Icc 1 (RA + RB)`
  -- and compare `∑_{r, s, d, (a, b) with b+1-a = k}` with `(infComm A B).blk 0 k`!
  -- To keep this super clean, just show `toRing N (infComm A B) (RA + RB) - comm (toRing N A RA) (toRing N B RB) = 0`
  -- by checking that `RHS` IS of the form `∑ k ∈ Icc 1 (RA + RB), ∑ j : ZMod N, embedRing j (Φ k)`
  -- with `Φ k = (infComm A B).blk 0 k`!
  let Φ (k : ℕ) : BlockOp n k :=
    ∑ r ∈ Finset.Icc 1 RA, ∑ s ∈ Finset.Icc 1 RB, ∑ d ∈ Finset.Ico (-(s : ℤ) + 1) (r : ℤ),
      let u : ℤ := min 0 d
      let v : ℤ := max (r : ℤ) (d + (s : ℤ))
      let L : ℕ := (v - u).toNat
      ∑ a : Fin L,
        if h : a.val + k ≤ L then
          exactSub a.val k h
            (comm (liftBlock (m := L) (0 - u).toNat (by dsimp [L]; omega) (A.blk 0 r))
                  (liftBlock (m := L) (d - u).toNat (by dsimp [L]; omega) (B.blk 0 s)))
        else 0
  have hRHS_eq_Φ : comm (toRing N A RA) (toRing N B RB) =
      ∑ k ∈ Finset.Icc 1 (RA + RB), ∑ j : ZMod N, embedRing j (Φ k) := by
    rw [hRHS_expand]
    -- Apply `hpair_decomp` to each `(r, s, d)` after swapping `∑ i` inside `∑ d`
    have hswap : (∑ r ∈ Finset.Icc 1 RA, ∑ s ∈ Finset.Icc 1 RB, ∑ i : ZMod N,
        ∑ d ∈ Finset.Ico (-(s : ℤ) + 1) (r : ℤ),
          comm (embedRing (N := N) i (A.blk 0 r)) (embedRing (N := N) (i + (d : ZMod N)) (B.blk 0 s))) =
      ∑ r ∈ Finset.Icc 1 RA, ∑ s ∈ Finset.Icc 1 RB, ∑ d ∈ Finset.Ico (-(s : ℤ) + 1) (r : ℤ),
        ∑ i : ZMod N,
          comm (embedRing (N := N) i (A.blk 0 r)) (embedRing (N := N) (i + (d : ZMod N)) (B.blk 0 s)) := by
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro s _
      exact Finset.sum_comm
    rw [hswap]
    -- Expand RHS `∑ k, ∑ j, embedRing j (Φ k)` by pulling `∑ r, ∑ s, ∑ d` outside!
    have hΦ_expand : (∑ k ∈ Finset.Icc 1 (RA + RB), ∑ j : ZMod N, embedRing j (Φ k)) =
        ∑ r ∈ Finset.Icc 1 RA, ∑ s ∈ Finset.Icc 1 RB, ∑ d ∈ Finset.Ico (-(s : ℤ) + 1) (r : ℤ),
          ∑ k ∈ Finset.Icc 1 (RA + RB),
            let u : ℤ := min 0 d
            let v : ℤ := max (r : ℤ) (d + (s : ℤ))
            let L : ℕ := (v - u).toNat
            ∑ a : Fin L,
              if h : a.val + k ≤ L then
                ∑ j : ZMod N, embedRing j (exactSub a.val k h
                  (comm (liftBlock (m := L) (0 - u).toNat (by dsimp [L]; omega) (A.blk 0 r))
                        (liftBlock (m := L) (d - u).toNat (by dsimp [L]; omega) (B.blk 0 s))))
              else 0 := by
      -- Distribute `embedRing j` over the sums inside `Φ k`, then swap `k, j` with `r, s, d`
      have h1 : ∀ k ∈ Finset.Icc 1 (RA + RB),
          (∑ j : ZMod N, embedRing j (Φ k)) =
          ∑ r ∈ Finset.Icc 1 RA, ∑ s ∈ Finset.Icc 1 RB, ∑ d ∈ Finset.Ico (-(s : ℤ) + 1) (r : ℤ),
            let u : ℤ := min 0 d
            let v : ℤ := max (r : ℤ) (d + (s : ℤ))
            let L : ℕ := (v - u).toNat
            ∑ a : Fin L,
              if h : a.val + k ≤ L then
                ∑ j : ZMod N, embedRing j (exactSub a.val k h
                  (comm (liftBlock (m := L) (0 - u).toNat (by dsimp [L]; omega) (A.blk 0 r))
                        (liftBlock (m := L) (d - u).toNat (by dsimp [L]; omega) (B.blk 0 s))))
              else 0 := by
        intro k _
        simp only [Φ, embedRing_sum]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro d _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
        split_ifs with h
        · rfl
        · simp [embedRing_zero]
      trans (∑ k ∈ Finset.Icc 1 (RA + RB),
        ∑ r ∈ Finset.Icc 1 RA, ∑ s ∈ Finset.Icc 1 RB, ∑ d ∈ Finset.Ico (-(s : ℤ) + 1) (r : ℤ),
          let u : ℤ := min 0 d
          let v : ℤ := max (r : ℤ) (d + (s : ℤ))
          let L : ℕ := (v - u).toNat
          ∑ a : Fin L,
            if h : a.val + k ≤ L then
              ∑ j : ZMod N, embedRing j (exactSub a.val k h
                (comm (liftBlock (m := L) (0 - u).toNat (by dsimp [L]; omega) (A.blk 0 r))
                      (liftBlock (m := L) (d - u).toNat (by dsimp [L]; omega) (B.blk 0 s))))
            else 0)
      · exact Finset.sum_congr rfl h1
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_comm]
    rw [hΦ_expand]
    apply Finset.sum_congr rfl; intro r hr
    apply Finset.sum_congr rfl; intro s hs
    apply Finset.sum_congr rfl; intro d hd
    rw [hpair_decomp r hr s hs d hd]
    -- Reindex `(b : Fin L, a : Fin (b.val + 1))` <-> `(k ∈ Icc 1 (RA + RB), a : Fin L, a + k ≤ L)`
    -- via `k = b + 1 - a`, `b = a + k - 1`!
    simp only [Finset.mem_Icc] at hr hs; simp only [Finset.mem_Ico] at hd
    set u : ℤ := min 0 d
    set v : ℤ := max (r : ℤ) (d + (s : ℤ))
    set L : ℕ := (v - u).toNat
    have hL_le : L ≤ RA + RB := by dsimp [L, u, v]; omega
    set C : BlockOp n L :=
      comm (liftBlock (m := L) (0 - u).toNat (by dsimp [L]; omega) (A.blk 0 r))
           (liftBlock (m := L) (d - u).toNat (by dsimp [L]; omega) (B.blk 0 s))
    rw [Finset.sum_sigma' Finset.univ (fun b : Fin L => Finset.univ),
        Finset.sum_sigma' (Finset.Icc 1 (RA + RB)) (fun _ => (Finset.univ : Finset (Fin L)))]
    have hfilt : (∑ x ∈ (Finset.Icc 1 (RA + RB)).sigma (fun _ => (Finset.univ : Finset (Fin L))),
        if h : x.2.val + x.1 ≤ L then ∑ j : ZMod N, embedRing j (exactSub x.2.val x.1 h C) else 0) =
      ∑ x ∈ ((Finset.Icc 1 (RA + RB)).sigma (fun _ => (Finset.univ : Finset (Fin L)))).filter
          (fun x => x.2.val + x.1 ≤ L),
        if h : x.2.val + x.1 ≤ L then ∑ j : ZMod N, embedRing j (exactSub x.2.val x.1 h C) else 0 := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x hx_in hx
      simp only [Finset.mem_filter] at hx
      rw [dif_neg (fun h => hx ⟨hx_in, h⟩)]
    rw [hfilt]
    refine Finset.sum_bij (fun x _ =>
      (⟨x.1.val + 1 - x.2.val, ⟨x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩⟩ :
        (_ : ℕ) × Fin L)) ?_ ?_ ?_ ?_
    · intro ⟨b, a⟩ _
      have hb := b.isLt; have ha := a.isLt
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_univ, and_true]; omega
    · intro ⟨b1, a1⟩ _ ⟨b2, a2⟩ _ heq
      have hb1 := b1.isLt; have ha1 := a1.isLt; have hb2 := b2.isLt; have ha2 := a2.isLt
      have h1 : b1.val + 1 - a1.val = b2.val + 1 - a2.val := congr_arg Sigma.fst heq
      have h2 : a1.val = a2.val := by
        have := congr_arg (fun y : (_ : ℕ) × Fin L => y.2.val) heq; exact this
      have hb_eq : b1.val = b2.val := by omega
      refine Sigma.ext (Fin.ext hb_eq) ?_
      rw [Fin.heq_ext_iff (by rw [hb_eq])]; exact h2
    · intro ⟨k, a⟩ hx
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_univ, and_true] at hx
      have ha := a.isLt
      refine ⟨⟨⟨a.val + k - 1, by omega⟩, ⟨a.val, by dsimp; omega⟩⟩, Finset.mem_univ _, ?_⟩
      refine Sigma.ext (by dsimp; omega) (heq_of_eq (Fin.ext (by dsimp)))
    · intro ⟨b, a⟩ _
      have hb := b.isLt; have ha := a.isLt
      dsimp only
      rw [dif_pos (by omega)]
  -- Step 4: Show `Φ k = (infComm A B).blk 0 k` for all `k ∈ Icc 1 (RA + RB)`!
  have hΦ_eq_infComm : ∀ k ∈ Finset.Icc 1 (RA + RB), Φ k = (infComm A B).blk 0 k := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    set P := RA + RB
    set b0 : ℤ := -(P : ℤ)
    set U := P + k + P
    rw [infComm_blk_eq_window A B hRA hRB 0 k hk.1 b0 U (by omega) (by omega)]
    have hcomm_sum : comm (winOp A RA b0 U) (winOp B RB b0 U) =
        ∑ p ∈ Finset.Ico b0 (b0 + (U : ℤ)), ∑ r ∈ Finset.Icc 1 RA,
        ∑ q ∈ Finset.Ico b0 (b0 + (U : ℤ)), ∑ s ∈ Finset.Icc 1 RB,
          comm (if hp : (p - b0).toNat + r ≤ U then liftBlock (p - b0).toNat hp (A.blk p r) else 0)
               (if hq : (q - b0).toNat + s ≤ U then liftBlock (q - b0).toNat hq (B.blk q s) else 0) := by
      simp_rw [winOp, comm_sum_left, comm_sum_right]
    rw [hcomm_sum]; simp only [exactSub_sum]
    -- Reorder RHS `∑ p, ∑ r, ∑ q, ∑ s` -> `∑ r, ∑ s, ∑ p, ∑ q`!
    have hreord : (∑ p ∈ Finset.Ico b0 (b0 + (U : ℤ)), ∑ r ∈ Finset.Icc 1 RA,
        ∑ q ∈ Finset.Ico b0 (b0 + (U : ℤ)), ∑ s ∈ Finset.Icc 1 RB,
          exactSub (0 - b0).toNat k (by omega)
            (comm (if hp : (p - b0).toNat + r ≤ U then liftBlock (p - b0).toNat hp (A.blk p r) else 0)
                  (if hq : (q - b0).toNat + s ≤ U then liftBlock (q - b0).toNat hq (B.blk q s) else 0))) =
      ∑ r ∈ Finset.Icc 1 RA, ∑ s ∈ Finset.Icc 1 RB,
        ∑ p ∈ Finset.Ico b0 (b0 + (U : ℤ)), ∑ q ∈ Finset.Ico b0 (b0 + (U : ℤ)),
          exactSub (0 - b0).toNat k (by omega)
            (comm (if hp : (p - b0).toNat + r ≤ U then liftBlock (p - b0).toNat hp (A.blk p r) else 0)
                  (if hq : (q - b0).toNat + s ≤ U then liftBlock (q - b0).toNat hq (B.blk q s) else 0)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hreord]
    trans (∑ r ∈ Finset.Icc 1 RA, ∑ s ∈ Finset.Icc 1 RB,
        ∑ p ∈ Finset.Ico b0 (b0 + (U : ℤ)), ∑ q ∈ Finset.Ico b0 (b0 + (U : ℤ)),
          exactSub (0 - b0).toNat k (by omega)
            (comm (if hp : (p - b0).toNat + r ≤ U then liftBlock (p - b0).toNat hp (A.blk p r) else 0)
                  (if hq : (q - b0).toNat + s ≤ U then liftBlock (q - b0).toNat hq (B.blk q s) else 0)))
    · apply Finset.sum_congr rfl; intro r hr
      apply Finset.sum_congr rfl; intro s hs
      simp only [Finset.mem_Icc] at hr hs
      -- In `Φ k`, for fixed `(r, s)`, sum over `d ∈ Ico (-(s-1)) r` and `a : Fin L` with `a + k ≤ L`.
      -- Biject `(d, a)` with `(p, q)` via `p = -(u + a)`, `q = d - (u + a)` (where `u = min 0 d`)!
      -- Notice `q - p = d`, `min p q = p + u = -a`, `max (p+r) (q+s) = -a + L`, so `0 ∈ [min p q, max(p+r)(q+s))`
      -- and `0 + k ≤ max(p+r)(q+s)` iff `a + k ≤ L`!
      rw [Finset.sum_sigma' (Finset.Ico (-(s : ℤ) + 1) (r : ℤ))
            (fun d => (Finset.univ : Finset (Fin ((max (r : ℤ) (d + (s : ℤ)) - min 0 d).toNat)))),
          Finset.sum_sigma' (Finset.Ico b0 (b0 + (U : ℤ))) (fun _ => Finset.Ico b0 (b0 + (U : ℤ)))]
      -- Filter both sides to nonzero pairs:
      let S_L := ((Finset.Ico (-(s : ℤ) + 1) (r : ℤ)).sigma
          (fun d => (Finset.univ : Finset (Fin ((max (r : ℤ) (d + (s : ℤ)) - min 0 d).toNat))))).filter
          (fun x => x.2.val + k ≤ (max (r : ℤ) (x.1 + (s : ℤ)) - min 0 x.1).toNat)
      let S_R := ((Finset.Ico b0 (b0 + (U : ℤ))).sigma (fun _ => Finset.Ico b0 (b0 + (U : ℤ)))).filter
          (fun y => y.1 < y.2 + (s : ℤ) ∧ y.2 < y.1 + (r : ℤ) ∧
            min y.1 y.2 ≤ 0 ∧ (k : ℤ) ≤ max (y.1 + (r : ℤ)) (y.2 + (s : ℤ)))
      have hFL : (∑ x ∈ (Finset.Ico (-(s : ℤ) + 1) (r : ℤ)).sigma
            (fun d => (Finset.univ : Finset (Fin ((max (r : ℤ) (d + (s : ℤ)) - min 0 d).toNat)))),
          if h : x.2.val + k ≤ (max (r : ℤ) (x.1 + (s : ℤ)) - min 0 x.1).toNat then
            exactSub x.2.val k h
              (comm (liftBlock (0 - min 0 x.1).toNat (by omega) (A.blk 0 r))
                    (liftBlock (x.1 - min 0 x.1).toNat (by omega) (B.blk 0 s)))
          else 0) =
        ∑ x ∈ S_L,
          if h : x.2.val + k ≤ (max (r : ℤ) (x.1 + (s : ℤ)) - min 0 x.1).toNat then
            exactSub x.2.val k h
              (comm (liftBlock (0 - min 0 x.1).toNat (by omega) (A.blk 0 r))
                    (liftBlock (x.1 - min 0 x.1).toNat (by omega) (B.blk 0 s)))
          else 0 := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro x hx_in hx; simp only [S_L, Finset.mem_filter] at hx
        rw [dif_neg (fun h => hx ⟨hx_in, h⟩)]
      have hFR : (∑ y ∈ (Finset.Ico b0 (b0 + (U : ℤ))).sigma (fun _ => Finset.Ico b0 (b0 + (U : ℤ))),
          exactSub (0 - b0).toNat k (by omega)
            (comm (if hp : (y.1 - b0).toNat + r ≤ U then liftBlock (y.1 - b0).toNat hp (A.blk y.1 r) else 0)
                  (if hq : (y.2 - b0).toNat + s ≤ U then liftBlock (y.2 - b0).toNat hq (B.blk y.2 s) else 0))) =
        ∑ y ∈ S_R,
          exactSub (0 - b0).toNat k (by omega)
            (comm (if hp : (y.1 - b0).toNat + r ≤ U then liftBlock (y.1 - b0).toNat hp (A.blk y.1 r) else 0)
                  (if hq : (y.2 - b0).toNat + s ≤ U then liftBlock (y.2 - b0).toNat hq (B.blk y.2 s) else 0)) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro ⟨p, q⟩ hpq_in hpq
        simp only [Finset.mem_sigma, Finset.mem_Ico] at hpq_in
        simp only [S_R, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ico] at hpq
        by_cases hp_in : (p - b0).toNat + r ≤ U
        · by_cases hq_in : (q - b0).toNat + s ≤ U
          · rw [dif_pos hp_in, dif_pos hq_in]
            by_cases hov : p < q + (s : ℤ) ∧ q < p + (r : ℤ)
            · set u := min p q; set v := max (p + (r : ℤ)) (q + (s : ℤ))
              have huv_in : (u - b0).toNat + (v - u).toNat ≤ U := by omega
              have hlp : liftBlock (p - b0).toNat hp_in (A.blk p r) =
                  liftBlock (u - b0).toNat huv_in (liftBlock (p - u).toNat (by omega) (A.blk p r)) := by
                rw [liftBlock_comp]; congr 1; omega
              have hlq : liftBlock (q - b0).toNat hq_in (B.blk q s) =
                  liftBlock (u - b0).toNat huv_in (liftBlock (q - u).toNat (by omega) (B.blk q s)) := by
                rw [liftBlock_comp]; congr 1; omega
              rw [hlp, hlq, ← liftBlock_comm, exactSub_liftBlock huv_in (by omega) hk.1]
              rw [dif_neg]
              intro hcov; apply hpq; refine ⟨hpq_in, hov.1, hov.2, ?_, ?_⟩ <;> omega
            · have hdisj : (p - b0).toNat + r ≤ (q - b0).toNat ∨ (q - b0).toNat + s ≤ (p - b0).toNat := by omega
              rw [liftBlock_comm_disjoint _ _ hp_in hq_in hdisj, exactSub_zero]
          · rw [dif_pos hp_in, dif_neg hq_in]; simp [comm, exactSub_zero]
        · rw [dif_neg hp_in]; simp [comm, exactSub_zero]
      rw [hFL, hFR]
      refine Finset.sum_bij (fun x _ =>
        (⟨-(min 0 x.1) - (x.2.val : ℤ), x.1 - min 0 x.1 - (x.2.val : ℤ)⟩ : (_ : ℤ) × ℤ)) ?_ ?_ ?_ ?_
      · intro ⟨d, a⟩ hx
        simp only [S_L, S_R, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_univ, and_true] at hx ⊢
        have ha := a.isLt
        refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega⟩
      · intro ⟨d1, a1⟩ hx1 ⟨d2, a2⟩ hx2 heq
        simp only [S_L, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_univ, and_true] at hx1 hx2
        have h1 : -(min 0 d1) - (a1.val : ℤ) = -(min 0 d2) - (a2.val : ℤ) := congr_arg Sigma.fst heq
        have h2 : d1 - min 0 d1 - (a1.val : ℤ) = d2 - min 0 d2 - (a2.val : ℤ) := by
          have := congr_arg Sigma.snd heq; simpa using this
        have hd_eq : d1 = d2 := by omega
        subst hd_eq
        have ha_eq : a1.val = a2.val := by
          have : (a1.val : ℤ) = (a2.val : ℤ) := by linarith
          omega
        exact Sigma.ext rfl (heq_of_eq (Fin.ext ha_eq))
      · intro ⟨p, q⟩ hy
        simp only [S_R, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ico] at hy
        refine ⟨⟨q - p, ⟨(-(min p q)).toNat, by omega⟩⟩, ?_, ?_⟩
        · simp only [S_L, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_univ, and_true]; omega
        · refine Sigma.ext (by dsimp; omega) ?_; rw [heq_eq_eq]; dsimp; omega
      · intro ⟨d, a⟩ hx
        simp only [S_L, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_univ, and_true] at hx
        have ha := a.isLt
        rw [dif_pos hx.2]
        set p := -(min 0 d) - (a.val : ℤ)
        set q := d - min 0 d - (a.val : ℤ)
        have hp_in : (p - b0).toNat + r ≤ U := by omega
        have hq_in : (q - b0).toNat + s ≤ U := by omega
        rw [dif_pos hp_in, dif_pos hq_in]
        set u := min p q; set v := max (p + (r : ℤ)) (q + (s : ℤ))
        have huv_in : (u - b0).toNat + (v - u).toNat ≤ U := by omega
        have hlp : liftBlock (p - b0).toNat hp_in (A.blk p r) =
            liftBlock (u - b0).toNat huv_in (liftBlock (p - u).toNat (by omega) (A.blk p r)) := by
          rw [liftBlock_comp]; congr 1; omega
        have hlq : liftBlock (q - b0).toNat hq_in (B.blk q s) =
            liftBlock (u - b0).toNat huv_in (liftBlock (q - u).toNat (by omega) (B.blk q s)) := by
          rw [liftBlock_comp]; congr 1; omega
        rw [hlp, hlq, ← liftBlock_comm, exactSub_liftBlock huv_in (by omega) hk.1, dif_pos (by omega)]
        rw [hTIA p 0 r, hTIB q 0 s]
        have hcast : ∀ (L1 L2 a1 a2 p1 p2 q1 q2 : ℕ)
            (ha1 : a1 + k ≤ L1) (ha2 : a2 + k ≤ L2)
            (hp1 : p1 + r ≤ L1) (hp2 : p2 + r ≤ L2)
            (hq1 : q1 + s ≤ L1) (hq2 : q2 + s ≤ L2),
            L1 = L2 → a1 = a2 → p1 = p2 → q1 = q2 →
            exactSub a1 k ha1 (comm (liftBlock p1 hp1 (A.blk 0 r)) (liftBlock q1 hq1 (B.blk 0 s))) =
            exactSub a2 k ha2 (comm (liftBlock p2 hp2 (A.blk 0 r)) (liftBlock q2 hq2 (B.blk 0 s))) := by
          rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
        exact hcast _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp [u, v, p, q]; omega) (by dsimp [u, v, p, q]; omega) (by dsimp [u, v, p, q]; omega) (by dsimp [u, v, p, q]; omega)
    · rfl
  rw [hRHS_eq_Φ]
  simp only [toRing]
  apply Finset.sum_congr rfl; intro k hk
  rw [hΦ_eq_infComm k hk]

/-! ### Hokkyo Lemma 9 & Theorem 1 on the Infinite Chain `ℤ` -/

/-- Hermiticity of an infinite-chain local operator. -/
def IsHermitianInf {n : ℕ} (H : InfOp n) : Prop :=
  ∀ i k, (H.blk i k)ᴴ = H.blk i k

/-- Hokkyo `2508.20713v5` Lemma 9 on the concrete infinite spin chain `ℤ`:
if `H` is translation-invariant and Hermitian, and `Y` is translation-invariant with
`[H, [H, Y]] = 0`, then `[H, Y] = 0`. -/
theorem infComm_double_zero_imp_zero {n : ℕ} (H Y : InfOp n)
    (hTIH : IsTransInv H) (hHerm : IsHermitianInf H) (hTIY : IsTransInv Y)
    (hdouble : infComm H (infComm H Y) = 0) :
    infComm H Y = 0 := by
  rcases H.fin_range with ⟨RH, hRH⟩
  rcases Y.fin_range with ⟨RY, hRY⟩
  let N := 2 * (RH + (RH + RY)) + 1
  haveI : NeZero N := ⟨by omega⟩
  have hTI_HY : IsTransInv (infComm H Y) := by
    rw [isTransInv_iff_shift_one, infComm_shift,
        (isTransInv_iff_shift_one H).mp hTIH, (isTransInv_iff_shift_one Y).mp hTIY]
  have hR_HY : (infComm H Y).HasRange (RH + RY) := infComm_hasRange H Y hRH hRY
  have h1 : toRing N (infComm H Y) (RH + RY) = comm (toRing N H RH) (toRing N Y RY) :=
    toRing_infComm H Y RH RY hTIH hTIY hRH hRY (by omega)
  have h2 : toRing N (infComm H (infComm H Y)) (RH + (RH + RY)) =
      comm (toRing N H RH) (toRing N (infComm H Y) (RH + RY)) :=
    toRing_infComm H (infComm H Y) RH (RH + RY) hTIH hTI_HY hRH hR_HY (by omega)
  rw [hdouble, toRing_zero, h1] at h2
  have hH_herm : (toRing N H RH)ᴴ = toRing N H RH :=
    toRing_conjTranspose H RH (fun m => hHerm 0 m)
  have hcomm0 : comm (toRing N H RH) (toRing N Y RY) = 0 :=
    comm_eq_zero_of_double_comm_eq_zero (toRing N H RH) (toRing N Y RY) hH_herm h2.symm
  rw [← h1] at hcomm0
  exact toRing_injective (infComm H Y) (RH + RY) hTI_HY hR_HY (by omega) hcomm0

/-- The Hokkyo boost hierarchy on `ℤ`: `Q_0 = H`, `Q_{m+1} = [B[H], Q_m]`. -/
noncomputable def infBoostQ {n : ℕ} (H : InfOp n) : ℕ → InfOp n
  | 0 => H
  | m + 1 => infComm (boostOp H) (infBoostQ H m)

/-- Hokkyo Proposition 5 on `ℤ`: if `H` and `Q` are translation-invariant and `[H, Q] = 0`,
then `[B[H], Q]` is translation-invariant! -/
lemma isTransInv_boost_comm {n : ℕ} (H Q : InfOp n)
    (hTIH : IsTransInv H) (hTIQ : IsTransInv Q) (hcomm : infComm H Q = 0) :
    IsTransInv (infComm (boostOp H) Q) := by
  rw [isTransInv_iff_shift_one, infComm_shift, infShift_boostOp H hTIH,
      (isTransInv_iff_shift_one Q).mp hTIQ, infComm_sub_left, hcomm, sub_zero]

/-- Hokkyo Lemma 8 on `ℤ`: if `[H, [B[H], H]] = 0` and `[H, A] = 0`, then
`[H, [H, [B[H], A]]] = 0` (via Jacobi!). -/
lemma inf_hokkyo_lemma8 {n : ℕ} (H A : InfOp n)
    (hH1 : infComm H (infComm (boostOp H) H) = 0)
    (hHA : infComm H A = 0) :
    infComm H (infComm H (infComm (boostOp H) A)) = 0 := by
  -- `[H, [B[H], A]] = [[H, B[H]], A] + [B[H], [H, A]] = -[[B[H], H], A]`.
  have h1 : infComm H (infComm (boostOp H) A) = -infComm (infComm (boostOp H) H) A := by
    have hjac := infComm_jacobi H (boostOp H) A
    rw [infComm_antisymm A H, hHA, neg_zero, infComm_zero_right, add_zero] at hjac
    have hstep : infComm H (infComm (boostOp H) A) = -infComm (boostOp H) (infComm A H) - infComm A (infComm H (boostOp H)) := by
      have := infComm_jacobi H (boostOp H) A
      have hsub := eq_neg_of_add_eq_zero_left this
      -- Easier: from `hjac : infComm H (infComm (boostOp H) A) + infComm (boostOp H) (infComm A H) + infComm A (infComm H (boostOp H)) = 0`
      -- Wait: we already rewrote `infComm A H = 0`, so `hjac` is:
      -- `infComm H (infComm (boostOp H) A) + infComm A (infComm H (boostOp H)) = 0`!
      rw [infComm_antisymm A H, hHA, neg_zero, infComm_zero_right, neg_zero, zero_sub]
      exact eq_neg_of_add_eq_zero_left hjac
    rw [infComm_antisymm A H, hHA, neg_zero, infComm_zero_right, neg_zero, zero_sub] at hstep
    rw [hstep, infComm_antisymm H (boostOp H), infComm_antisymm A (-infComm (boostOp H) H),
        infComm_neg_left, neg_neg]
  -- Wait: `[H, [H, [B[H], A]]] = -[H, [[B[H], H], A]]`
  -- By Jacobi on `H`, `[B[H], H]`, `A`:
  -- `[H, [[B[H], H], A]] + [[B[H], H], [A, H]] + [A, [H, [B[H], H]]] = 0`.
  -- The second term is 0 since `[A, H] = 0`, and the third term is 0 since `[H, [B[H], H]] = 0`!
  rw [h1, infComm_antisymm H (-infComm (infComm (boostOp H) H) A), infComm_neg_left, neg_neg]
  rw [infComm_antisymm (infComm (infComm (boostOp H) H) A) H]
  have hjac2 := infComm_jacobi H (infComm (boostOp H) H) A
  rw [infComm_antisymm A H, hHA, neg_zero, infComm_zero_right, add_zero, hH1, infComm_zero_right, add_zero] at hjac2
  rw [hjac2, neg_zero]

/-- **Hokkyo Theorem 1 on the concrete infinite spin chain `ℤ`** (`arXiv:2508.20713v5` Thm. 1):
if `H` is translation-invariant, Hermitian, and `[H, [B[H], H]] = 0`, then the entire boost
hierarchy `infBoostQ H m` (`m : ℕ`) is translation-invariant, conserved (`[H, Q_m] = 0`),
and mutually commuting (`[Q_{m₁}, Q_{m₂}] = 0`). -/
theorem inf_hokkyo_theorem1 {n : ℕ} (H : InfOp n)
    (hTIH : IsTransInv H) (hHerm : IsHermitianInf H)
    (hQ1 : infComm H (infBoostQ H 1) = 0) :
    (∀ m, IsTransInv (infBoostQ H m)) ∧
    (∀ m, infComm H (infBoostQ H m) = 0) ∧
    (∀ m₁ m₂, infComm (infBoostQ H m₁) (infBoostQ H m₂) = 0) := by
  have hTI_cons : ∀ m, IsTransInv (infBoostQ H m) ∧ infComm H (infBoostQ H m) = 0 := by
    intro m
    induction m with
    | zero => exact ⟨hTIH, infComm_self H⟩
    | succ m ih =>
      have hTI_next : IsTransInv (infBoostQ H (m + 1)) :=
        isTransInv_boost_comm H (infBoostQ H m) hTIH ih.1 ih.2
      have hdouble : infComm H (infComm H (infBoostQ H (m + 1))) = 0 :=
        inf_hokkyo_lemma8 H (infBoostQ H m) hQ1 ih.2
      have hcons_next : infComm H (infBoostQ H (m + 1)) = 0 :=
        infComm_double_zero_imp_zero H (infBoostQ H (m + 1)) hTIH hHerm hTI_next hdouble
      exact ⟨hTI_next, hcons_next⟩
  refine ⟨fun m => (hTI_cons m).1, fun m => (hTI_cons m).2, ?_⟩
  -- Mutual commutativity `[Q_{m₁}, Q_{m₂}] = 0` by induction on `m₁ + m₂` (Hokkyo Lemma 7)!
  have hmut : ∀ s m₁ m₂, m₁ + m₂ = s → infComm (infBoostQ H m₁) (infBoostQ H m₂) = 0 := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro m₁ m₂ hsum
      cases m₁ with
      | zero => exact (hTI_cons m₂).2
      | succ k₁ =>
        cases m₂ with
        | zero =>
          rw [infComm_antisymm]
          change -infComm H (infBoostQ H (k₁ + 1)) = 0
          rw [(hTI_cons (k₁ + 1)).2, neg_zero]
        | succ k₂ =>
          -- `[Q_{k₁+1}, Q_{k₂+1}] = [[B[H], Q_{k₁}], Q_{k₂+1}]`
          -- By Jacobi on `B[H]`, `Q_{k₁}`, `Q_{k₂+1}`:
          -- `[B[H], [Q_{k₁}, Q_{k₂+1}]] + [Q_{k₁}, [Q_{k₂+1}, B[H]]] + [Q_{k₂+1}, [B[H], Q_{k₁}]] = 0`
          -- First term is 0 since `[Q_{k₁}, Q_{k₂+1}] = 0` (by `ih` on `k₁ + k₂ + 1 < s`)!
          -- Second term is `-[Q_{k₁}, Q_{k₂+2}]`!
          -- Wait: that shifts `(k₁+1, k₂+1)` to `(k₁, k₂+2)`! Repeat by induction on `k₁`!
          have hstep : ∀ a b, a + b = s → infComm (infBoostQ H a) (infBoostQ H b) = 0 := by
            intro a
            induction a with
            | zero => intro b _; exact (hTI_cons b).2
            | succ a' iha =>
              intro b hab
              have hjac := infComm_jacobi (boostOp H) (infBoostQ H a') (infBoostQ H b)
              have h1 : infComm (infBoostQ H a') (infBoostQ H b) = 0 :=
                ih (a' + b) (by omega) a' b rfl
              rw [h1, infComm_zero_right, zero_add] at hjac
              -- `hjac : [Q_{a'}, [Q_b, B[H]]] + [Q_b, [B[H], Q_{a'}]] = 0`
              have h2 : infComm (infBoostQ H a') (infComm (infBoostQ H b) (boostOp H)) =
                  -infComm (infBoostQ H a') (infBoostQ H (b + 1)) := by
                rw [infComm_antisymm (infBoostQ H b) (boostOp H)]
                change infComm (infBoostQ H a') (-infBoostQ H (b + 1)) = _
                rw [infComm_antisymm, infComm_neg_left, ← infComm_antisymm]
              have h3 : infComm (infBoostQ H a') (infBoostQ H (b + 1)) = 0 :=
                iha (b + 1) (by omega)
              rw [h2, h3, neg_zero, zero_add] at hjac
              rw [infComm_antisymm (infBoostQ H (a' + 1)) (infBoostQ H b)]
              change -infComm (infBoostQ H b) (infComm (boostOp H) (infBoostQ H a')) = 0
              rw [hjac, neg_zero]
          exact hstep (k₁ + 1) (k₂ + 1) hsum
  intro m₁ m₂; exact hmut (m₁ + m₂) m₁ m₂ rfl

/-! ### Physical Spin-`S` Bridge, Endpoint Commutator Injectivity on `BlockOp`, and Hokkyo Corollary 2 -/

/-- Convert a two-site matrix `M : Mat2 n` to a `BlockOp n 2`. -/
def mat2ToBlock2 {n : ℕ} (M : Mat2 n) : BlockOp n 2 :=
  Matrix.of fun σ τ => M (σ 0, σ 1) (τ 0, τ 1)

lemma embedRing_mat2ToBlock2 {n N : ℕ} [NeZero N] (i : ZMod N) (M : Mat2 n) :
    embedRing i (mat2ToBlock2 M) = embedBond n N i M := by
  ext σ τ
  simp only [embedRing, mat2ToBlock2, embedBond, Matrix.of_apply]
  have hiff : (∀ x : ZMod N, (∀ t : Fin 2, x ≠ i + (t.val : ZMod N)) → σ x = τ x) ↔
      (∀ j : ZMod N, j ≠ i → j ≠ i + 1 → σ j = τ j) := by
    constructor
    · intro h j hj0 hj1; exact h j (fun t => by fin_cases t <;> simpa using ‹_›)
    · intro h j hj; exact h j (by simpa using hj 0) (by simpa using hj 1)
  by_cases hc : ∀ j : ZMod N, j ≠ i → j ≠ i + 1 → σ j = τ j
  · rw [if_pos (hiff.mpr hc), if_pos hc]; simp
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]

lemma hTraceless_block2_traceless (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    IsTracelessBlock 2 (mat2ToBlock2 (hTraceless n lam)) := by
  constructor
  · ext σ τ
    simp only [trLeft, mat2ToBlock2, Matrix.of_apply, Matrix.zero_apply]
    have h := congrFun (congrFun (hTraceless_tr2_1 n lam) (σ 0)) (τ 0)
    simp only [tr2_1, Matrix.of_apply, Matrix.zero_apply] at h
    rw [← h]; apply Finset.sum_congr rfl; intro a _; rfl
  · ext σ τ
    simp only [trRight, mat2ToBlock2, Matrix.of_apply, Matrix.zero_apply]
    have h := congrFun (congrFun (hTraceless_tr2_2 n lam) (σ 0)) (τ 0)
    simp only [tr2_2, Matrix.of_apply, Matrix.zero_apply] at h
    rw [← h]; apply Finset.sum_congr rfl; intro a _; rfl

lemma hTraceless_hermitian (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    (hTraceless n lam)ᴴ = hTraceless n lam := by
  -- Every `pairProj n j` is Hermitian, `lam j` is real, so `h = ∑ lam j • pairProj n j` is Hermitian
  -- and has real trace, hence `hTraceless n lam` is Hermitian!
  have hHerm : (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j)ᴴ =
      ∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j := by
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, pairProj_conjTranspose]
  have htr_real : star (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j).trace =
      (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j).trace := by
    rw [← Matrix.trace_conjTranspose, hHerm]
  dsimp only [hTraceless]
  rw [Matrix.conjTranspose_sub, hHerm, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  congr 1; congr 1
  rw [star_div₀, htr_real, star_pow]; simp

lemma hTraceless_block2_hermitian (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    (mat2ToBlock2 (hTraceless n lam))ᴴ = mat2ToBlock2 (hTraceless n lam) := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, mat2ToBlock2, Matrix.of_apply]
  have h := congrFun (congrFun (hTraceless_hermitian n lam) (σ 0, σ 1)) (τ 0, τ 1)
  simpa [Matrix.conjTranspose_apply] using h

/-- The concrete physical nearest-neighbour SU(2)-invariant Hamiltonian on the infinite chain `ℤ`. -/
noncomputable def physInfH (n : ℕ) (lam : Fin (n + 1) → ℝ) : InfOp n where
  blk := fun _ k => if hk : k = 2 then hk ▸ mat2ToBlock2 (hTraceless n lam) else 0
  exact := fun _ k => by
    split_ifs with hk
    · subst hk; exact hTraceless_block2_traceless n lam
    · exact isTracelessBlock_zero k
  zero_at_zero := fun _ => by simp
  fin_range := ⟨2, fun _ k hk => by rw [dif_neg (by omega)]⟩

lemma physInfH_isTransInv (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    IsTransInv (physInfH n lam) := fun _ _ _ => rfl

lemma physInfH_isHermitian (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    IsHermitianInf (physInfH n lam) := by
  intro i k; dsimp [physInfH]
  split_ifs with hk
  · subst hk; exact hTraceless_block2_hermitian n lam
  · simp

lemma physInfH_hasRange (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    (physInfH n lam).HasRange 2 := fun _ k hk => by dsimp [physInfH]; rw [dif_neg (by omega)]

@[simp] lemma physInfH_blk_two (n : ℕ) (lam : Fin (n + 1) → ℝ) (i : ℤ) :
    (physInfH n lam).blk i 2 = mat2ToBlock2 (hTraceless n lam) := by
  simp [physInfH]

lemma physInfH_blk_ne_two (n : ℕ) (lam : Fin (n + 1) → ℝ) (i : ℤ) {k : ℕ} (hk : k ≠ 2) :
    (physInfH n lam).blk i k = 0 := by
  dsimp [physInfH]; rw [dif_neg hk]

lemma toRing_physInfH (n N : ℕ) [NeZero N] (lam : Fin (n + 1) → ℝ) :
    toRing N (physInfH n lam) 2 = ringHam n N (hTraceless n lam) := by
  simp only [toRing, ringHam]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  rw [physInfH_blk_ne_two n lam 0 (by omega), physInfH_blk_two]
  simp only [embedRing_zero, Finset.sum_const_zero, zero_add, embedRing_mat2ToBlock2]

/-- Lifting `endpoint_comm_injective_left` to `BlockOp n (k + 1)`:
if `A : BlockOp n (k + 1)` has `trRight A = 0` and commutes with `hTraceless n lam`
acting on its rightmost site `(k, k + 1)`, then `A = 0`. -/
theorem block_endpoint_comm_injective_right {n k : ℕ} (hn : 1 ≤ n) (lam : Fin (n + 1) → ℝ)
    (hnc : NonconstantSpec lam) (A : BlockOp n (k + 1)) (hA_tr : trRight A = 0)
    (hcomm : comm (liftBlock 0 (by omega : 0 + (k + 1) ≤ k + 2) A)
                  (liftBlock k (by omega : k + 2 ≤ k + 2) (mat2ToBlock2 (hTraceless n lam))) = 0) :
    A = 0 := by
  ext σ τ
  -- Split `σ = snoc σ' a`, `τ = snoc τ' a'` where `σ', τ' : BlockState n k`.
  let σ' : BlockState n k := fun t => σ t.castSucc
  let τ' : BlockState n k := fun t => τ t.castSucc
  let b : Mat1 n := Matrix.of fun x y => A (Fin.snoc σ' x) (Fin.snoc τ' y)
  have hb_tr : b.trace = 0 := by
    have h := congrFun (congrFun hA_tr σ') τ'
    simpa [trRight, Matrix.trace, Matrix.diag, b] using h
  have hb_comm : comm (kron b (1 : Mat1 n)) (hTraceless n lam) = 0 := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    have h := congrFun (congrFun hcomm (Fin.snoc (Fin.snoc σ' a1) a2)) (Fin.snoc (Fin.snoc τ' b1) b2)
    -- Compute the `(snoc (snoc σ' a1) a2, snoc (snoc τ' b1) b2)` entry of `hcomm`:
    -- In `liftBlock 0 A * liftBlock k h`, the intermediate state `μ` agrees with `snoc (snoc σ' a1) a2`
    -- on site `k + 1` (i.e. `μ (k+1) = a2`) and with `snoc (snoc τ' b1) b2` on `0..k-1` (i.e. `μ t = τ' t`),
    -- summing over `μ k : Fin (n + 1)`!
    simp only [comm, Matrix.sub_apply, Matrix.zero_apply] at h ⊢
    -- Compute `LHS` = `(liftBlock 0 A * liftBlock k h) - (liftBlock k h * liftBlock 0 A)`
    -- and match with `(kron b 1 * h0) - (h0 * kron b 1)`.
    have hmul1 : (liftBlock 0 (by omega : 0 + (k + 1) ≤ k + 2) A *
          liftBlock k (by omega : k + 2 ≤ k + 2) (mat2ToBlock2 (hTraceless n lam)))
          (Fin.snoc (Fin.snoc σ' a1) a2) (Fin.snoc (Fin.snoc τ' b1) b2) =
        (kron b (1 : Mat1 n) * hTraceless n lam) (a1, a2) (b1, b2) := by
      simp only [Matrix.mul_apply, liftBlock, mat2ToBlock2, kron, Matrix.of_apply, Matrix.one_apply, b]
      rw [Fintype.sum_prod_type]
      -- On RHS, `kron b 1 (a1, a2) (x, y) = b a1 x * (if a2 = y then 1 else 0)`, so `y = a2`.
      trans (∑ x : Fin (n + 1), A (Fin.snoc σ' a1) (Fin.snoc τ' x) * hTraceless n lam (x, a2) (b1, b2))
      · -- On LHS, the only nonzero `μ : BlockState n (k + 2)` has `μ = Fin.snoc (Fin.snoc τ' x) a2`!
        let emb : Fin (n + 1) → BlockState n (k + 2) := fun x => Fin.snoc (Fin.snoc τ' x) a2
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
        · rw [Finset.sum_image]
          · apply Finset.sum_congr rfl; intro x _
            rw [if_pos, if_pos]
            · congr 1
              · congr 1 <;> funext t
                · have hcs : (⟨0 + t.val, by omega⟩ : Fin (k + 2)) = t.castSucc := Fin.ext (by simp)
                  rw [hcs, Fin.snoc_castSucc]
                · have hcs : (⟨0 + t.val, by omega⟩ : Fin (k + 2)) = t.castSucc := Fin.ext (by simp)
                  dsimp [emb]; rw [hcs, Fin.snoc_castSucc]
              · congr 1
                · refine Prod.ext ?_ ?_
                  · dsimp [emb]
                    have hk1 : (⟨k, by omega⟩ : Fin (k + 2)) = (Fin.last k).castSucc := Fin.ext (by simp)
                    rw [hk1, Fin.snoc_castSucc, Fin.snoc_last]
                  · dsimp [emb]
                    have hk2 : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext (by simp)
                    rw [hk2, Fin.snoc_last]
                · refine Prod.ext ?_ ?_
                  · have hk1 : (⟨k + (0 : Fin 2).val, by omega⟩ : Fin (k + 2)) = (Fin.last k).castSucc := Fin.ext (by simp)
                    rw [hk1, Fin.snoc_castSucc, Fin.snoc_last]
                  · have hk2 : (⟨k + (1 : Fin 2).val, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext (by simp)
                    rw [hk2, Fin.snoc_last]
            · intro j hj; dsimp [emb]
              have hjlt : j.val < k := by have := j.isLt; omega
              have hcs1 : j = (⟨j.val, by omega⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
              have hcs2 : (⟨j.val, by omega⟩ : Fin (k + 1)) = (⟨j.val, hjlt⟩ : Fin k).castSucc := Fin.ext rfl
              rw [hcs1, Fin.snoc_castSucc, Fin.snoc_castSucc, hcs2, Fin.snoc_castSucc, Fin.snoc_castSucc]
            · intro j hj; dsimp [emb]
              have hjl : j = Fin.last (k + 1) := Fin.ext (by have := j.isLt; simp; omega)
              rw [hjl, Fin.snoc_last, Fin.snoc_last]
          · intro x1 _ x2 _ heq
            have := congr_fun heq (Fin.last k).castSucc
            simpa [emb, Fin.snoc_castSucc, Fin.snoc_last] using this
        · intro μ _ hμ
          by_cases h1 : ∀ j : Fin (k + 2), ¬ (0 ≤ j.val ∧ j.val < 0 + (k + 1)) →
              (Fin.snoc (Fin.snoc σ' a1) a2 : BlockState n (k + 2)) j = μ j
          · by_cases h2 : ∀ j : Fin (k + 2), ¬ (k ≤ j.val ∧ j.val < k + 2) →
                μ j = (Fin.snoc (Fin.snoc τ' b1) b2 : BlockState n (k + 2)) j
            · exfalso; apply hμ
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              refine ⟨μ (Fin.last k).castSucc, ?_⟩
              funext j; dsimp [emb]
              by_cases hjl : j.val = k + 1
              · have hje : j = Fin.last (k + 1) := Fin.ext (by simp [hjl])
                rw [hje, Fin.snoc_last]
                have := h1 (Fin.last (k + 1)) (by simp)
                simpa [Fin.snoc_last] using this
              · by_cases hjk : j.val = k
                · have hje : j = (Fin.last k).castSucc := Fin.ext (by simp [hjk])
                  rw [hje, Fin.snoc_castSucc, Fin.snoc_last]
                · have hjlt : j.val < k := by have := j.isLt; omega
                  have hstep := h2 j (by omega)
                  have hcs1 : j = (⟨j.val, by omega⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
                  have hcs2 : (⟨j.val, by omega⟩ : Fin (k + 1)) = (⟨j.val, hjlt⟩ : Fin k).castSucc := Fin.ext rfl
                  rw [hcs1, Fin.snoc_castSucc, hcs2, Fin.snoc_castSucc]
                  rw [hcs1, Fin.snoc_castSucc, hcs2, Fin.snoc_castSucc] at hstep
                  exact hstep.symm
            · rw [if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
      · symm; apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_eq_single a2]
        · simp
        · intro y _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    have hmul2 : (liftBlock k (by omega : k + 2 ≤ k + 2) (mat2ToBlock2 (hTraceless n lam)) *
          liftBlock 0 (by omega : 0 + (k + 1) ≤ k + 2) A)
          (Fin.snoc (Fin.snoc σ' a1) a2) (Fin.snoc (Fin.snoc τ' b1) b2) =
        (hTraceless n lam * kron b (1 : Mat1 n)) (a1, a2) (b1, b2) := by
      simp only [Matrix.mul_apply, liftBlock, mat2ToBlock2, kron, Matrix.of_apply, Matrix.one_apply, b]
      rw [Fintype.sum_prod_type]
      trans (∑ x : Fin (n + 1), hTraceless n lam (a1, a2) (x, b2) * A (Fin.snoc σ' x) (Fin.snoc τ' b1))
      · let emb : Fin (n + 1) → BlockState n (k + 2) := fun x => Fin.snoc (Fin.snoc σ' x) b2
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
        · rw [Finset.sum_image]
          · apply Finset.sum_congr rfl; intro x _
            rw [if_pos, if_pos]
            · congr 1
              · congr 1
                · refine Prod.ext ?_ ?_
                  · have hk1 : (⟨k + (0 : Fin 2).val, by omega⟩ : Fin (k + 2)) = (Fin.last k).castSucc := Fin.ext (by simp)
                    rw [hk1, Fin.snoc_castSucc, Fin.snoc_last]
                  · have hk2 : (⟨k + (1 : Fin 2).val, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext (by simp)
                    rw [hk2, Fin.snoc_last]
                · refine Prod.ext ?_ ?_
                  · dsimp [emb]
                    have hk1 : (⟨k, by omega⟩ : Fin (k + 2)) = (Fin.last k).castSucc := Fin.ext (by simp)
                    rw [hk1, Fin.snoc_castSucc, Fin.snoc_last]
                  · dsimp [emb]
                    have hk2 : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext (by simp)
                    rw [hk2, Fin.snoc_last]
              · congr 1 <;> funext t
                · have hcs : (⟨0 + t.val, by omega⟩ : Fin (k + 2)) = t.castSucc := Fin.ext (by simp)
                  dsimp [emb]; rw [hcs, Fin.snoc_castSucc]
                · have hcs : (⟨0 + t.val, by omega⟩ : Fin (k + 2)) = t.castSucc := Fin.ext (by simp)
                  rw [hcs, Fin.snoc_castSucc]
            · intro j hj; dsimp [emb]
              have hjl : j = Fin.last (k + 1) := Fin.ext (by have := j.isLt; simp; omega)
              rw [hjl, Fin.snoc_last, Fin.snoc_last]
            · intro j hj; dsimp [emb]
              have hjlt : j.val < k := by have := j.isLt; omega
              have hcs1 : j = (⟨j.val, by omega⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
              have hcs2 : (⟨j.val, by omega⟩ : Fin (k + 1)) = (⟨j.val, hjlt⟩ : Fin k).castSucc := Fin.ext rfl
              rw [hcs1, Fin.snoc_castSucc, Fin.snoc_castSucc, hcs2, Fin.snoc_castSucc, Fin.snoc_castSucc]
          · intro x1 _ x2 _ heq
            have := congr_fun heq (Fin.last k).castSucc
            simpa [emb, Fin.snoc_castSucc, Fin.snoc_last] using this
        · intro μ _ hμ
          by_cases h1 : ∀ j : Fin (k + 2), ¬ (k ≤ j.val ∧ j.val < k + 2) →
              (Fin.snoc (Fin.snoc σ' a1) a2 : BlockState n (k + 2)) j = μ j
          · by_cases h2 : ∀ j : Fin (k + 2), ¬ (0 ≤ j.val ∧ j.val < 0 + (k + 1)) →
                μ j = (Fin.snoc (Fin.snoc τ' b1) b2 : BlockState n (k + 2)) j
            · exfalso; apply hμ
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              refine ⟨μ (Fin.last k).castSucc, ?_⟩
              funext j; dsimp [emb]
              by_cases hjl : j.val = k + 1
              · have hje : j = Fin.last (k + 1) := Fin.ext (by simp [hjl])
                rw [hje, Fin.snoc_last]
                have := h2 (Fin.last (k + 1)) (by simp)
                simpa [Fin.snoc_last] using this.symm
              · by_cases hjk : j.val = k
                · have hje : j = (Fin.last k).castSucc := Fin.ext (by simp [hjk])
                  rw [hje, Fin.snoc_castSucc, Fin.snoc_last]
                · have hjlt : j.val < k := by have := j.isLt; omega
                  have hstep := h1 j (by omega)
                  have hcs1 : j = (⟨j.val, by omega⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
                  have hcs2 : (⟨j.val, by omega⟩ : Fin (k + 1)) = (⟨j.val, hjlt⟩ : Fin k).castSucc := Fin.ext rfl
                  rw [hcs1, Fin.snoc_castSucc, hcs2, Fin.snoc_castSucc]
                  rw [hcs1, Fin.snoc_castSucc, hcs2, Fin.snoc_castSucc] at hstep
                  exact hstep
            · rw [if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
      · symm; apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_eq_single b2]
        · simp
        · intro y _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [← hmul1, ← hmul2]; exact h
  have hb0 : b = 0 := endpoint_comm_injective_left n hn lam hnc b hb_tr hb_comm
  have hσ : Fin.snoc σ' (σ (Fin.last k)) = σ := Fin.snoc_init_self σ
  have hτ : Fin.snoc τ' (τ (Fin.last k)) = τ := Fin.snoc_init_self τ
  have hval := congrFun (congrFun hb0 (σ (Fin.last k))) (τ (Fin.last k))
  simp only [b, Matrix.of_apply, Matrix.zero_apply, hσ, hτ] at hval
  exact hval

/-- Tight range bound for `infComm`: if `1 ≤ RA` and `1 ≤ RB`, overlapping unions have length
`≤ RA + RB - 1`. -/
lemma infComm_hasRange_pred {n : ℕ} (A B : InfOp n) {RA RB : ℕ}
    (hRA : A.HasRange RA) (hRB : B.HasRange RB) (h1 : 1 ≤ RA) (h2 : 1 ≤ RB) :
    (infComm A B).HasRange (RA + RB - 1) := by
  intro i k hk
  set P := RA + RB
  set b : ℤ := i - (P : ℤ)
  set U := P + k + P
  rw [infComm_blk_eq_window A B hRA hRB i k (by omega) b U (by omega) (by omega)]
  have hcomm_sum : comm (winOp A RA b U) (winOp B RB b U) =
      ∑ p ∈ Finset.Ico b (b + (U : ℤ)), ∑ r ∈ Finset.Icc 1 RA,
      ∑ q ∈ Finset.Ico b (b + (U : ℤ)), ∑ s ∈ Finset.Icc 1 RB,
        comm (if hp : (p - b).toNat + r ≤ U then liftBlock (p - b).toNat hp (A.blk p r) else 0)
             (if hq : (q - b).toNat + s ≤ U then liftBlock (q - b).toNat hq (B.blk q s) else 0) := by
    simp_rw [winOp, comm_sum_left, comm_sum_right]
  rw [hcomm_sum]; simp only [exactSub_sum]
  apply Finset.sum_eq_zero; intro p hp
  apply Finset.sum_eq_zero; intro r hr
  apply Finset.sum_eq_zero; intro q hq
  apply Finset.sum_eq_zero; intro s hs
  simp only [Finset.mem_Ico] at hp hq; simp only [Finset.mem_Icc] at hr hs
  by_cases hp_in : (p - b).toNat + r ≤ U
  · by_cases hq_in : (q - b).toNat + s ≤ U
    · rw [dif_pos hp_in, dif_pos hq_in]
      by_cases hov : p < q + (s : ℤ) ∧ q < p + (r : ℤ)
      · set u := min p q; set v := max (p + (r : ℤ)) (q + (s : ℤ))
        have huv_len : v - u ≤ (RA + RB - 1 : ℕ) := by omega
        have huv_in : (u - b).toNat + (v - u).toNat ≤ U := by omega
        have hlp : liftBlock (p - b).toNat hp_in (A.blk p r) =
            liftBlock (u - b).toNat huv_in (liftBlock (p - u).toNat (by omega) (A.blk p r)) := by
          rw [liftBlock_comp]; congr 1; omega
        have hlq : liftBlock (q - b).toNat hq_in (B.blk q s) =
            liftBlock (u - b).toNat huv_in (liftBlock (q - u).toNat (by omega) (B.blk q s)) := by
          rw [liftBlock_comp]; congr 1; omega
        rw [hlp, hlq, ← liftBlock_comm, exactSub_liftBlock huv_in (by omega) (by omega)]
        rw [dif_neg (by omega)]
      · have hdisj : (p - b).toNat + r ≤ (q - b).toNat ∨ (q - b).toNat + s ≤ (p - b).toNat := by omega
        rw [liftBlock_comm_disjoint _ _ hp_in hq_in hdisj, exactSub_zero]
    · rw [dif_pos hp_in, dif_neg hq_in]; simp [comm, exactSub_zero]
  · rw [dif_neg hp_in]; simp [comm, exactSub_zero]

/-- The physical boost charge hierarchy on `ℤ`: `physBoostQ n lam m = Q_{m+2}`. -/
noncomputable def physBoostQ (n : ℕ) (lam : Fin (n + 1) → ℝ) (m : ℕ) : InfOp n :=
  infBoostQ (physInfH n lam) m

lemma physBoostQ_hasRange (n : ℕ) (lam : Fin (n + 1) → ℝ) (m : ℕ) :
    (physBoostQ n lam m).HasRange (m + 2) := by
  induction m with
  | zero => exact physInfH_hasRange n lam
  | succ m ih =>
    have hB : (boostOp (physInfH n lam)).HasRange 2 := fun i k hk => by
      simp [boostOp_blk, physInfH_hasRange n lam i k hk]
    have h := infComm_hasRange_pred (boostOp (physInfH n lam)) (physBoostQ n lam m) hB ih (by omega) (by omega)
    simpa [physBoostQ, infBoostQ, show 2 + (m + 2) - 1 = m + 1 + 2 by omega] using h

/-- Helper: `comm (liftBlock 0 _ A) (liftBlock k _ B)` is `IsTracelessBlock (k + 2)`
when `IsTracelessBlock (k + 1) A` (with `k ≥ 1`) and `IsTracelessBlock 2 B`. -/
lemma isTracelessBlock_comm_overlap_right {n k : ℕ} (hk : 1 ≤ k)
    (A : BlockOp n (k + 1)) (B : BlockOp n 2)
    (hA : IsTracelessBlock (k + 1) A) (hB : IsTracelessBlock 2 B) :
    IsTracelessBlock (k + 2)
      (comm (liftBlock 0 (by omega : 0 + (k + 1) ≤ k + 2) A)
            (liftBlock k (by omega : k + 2 ≤ k + 2) B)) := by
  have htrL_A : trLeft A = 0 := by cases k with | zero => omega | succ k' => exact hA.1
  have htrR_B : trRight B = 0 := hB.2
  -- Show `trLeft` and `trRight` both vanish!
  -- `trLeft (liftBlock 0 A * liftBlock k B) = liftBlock 0 (trLeft A) * liftBlock (k-1) B = 0`!
  -- `trRight (liftBlock 0 A * liftBlock k B) = A * liftBlock (k-1) (trRight B) = 0`!
  have htrL_mul : ∀ (X : BlockOp n (k + 1)) (Y : BlockOp n 2),
      trLeft (liftBlock 0 (by omega : 0 + (k + 1) ≤ k + 2) X *
              liftBlock k (by omega : k + 2 ≤ k + 2) Y) =
      liftBlock 0 (by omega : 0 + k ≤ k + 1) (trLeft X) *
      liftBlock (k - 1) (by omega : (k - 1) + 2 ≤ k + 1) Y := by
    intro X Y; ext σ τ
    simp only [trLeft, Matrix.mul_apply, liftBlock, Matrix.of_apply]
    -- On LHS: `∑ a, ∑ μ, ...` where `μ 0 = a` is forced by `k ≥ 1` (since `0 ∉ [k, k+2)`)!
    have hLHS : (∑ a : Fin (n + 1), ∑ μ : BlockState n (k + 2),
        (if ∀ j : Fin (k + 2), ¬ (0 ≤ j.val ∧ j.val < 0 + (k + 1)) → (Fin.cons a σ : BlockState n (k + 2)) j = μ j then
          X (fun t => (Fin.cons a σ : BlockState n (k + 2)) ⟨0 + t.val, by omega⟩) (fun t => μ ⟨0 + t.val, by omega⟩) else 0) *
        (if ∀ j : Fin (k + 2), ¬ (k ≤ j.val ∧ j.val < k + 2) → μ j = (Fin.cons a τ : BlockState n (k + 2)) j then
          Y (fun t => μ ⟨k + t.val, by omega⟩) (fun t => (Fin.cons a τ : BlockState n (k + 2)) ⟨k + t.val, by omega⟩) else 0)) =
      ∑ a : Fin (n + 1), ∑ ν : BlockState n (k + 1),
        (if ∀ j : Fin (k + 1), ¬ (0 ≤ j.val ∧ j.val < 0 + k) → σ j = ν j then
          X (Fin.cons a (fun t : Fin k => σ ⟨0 + t.val, by omega⟩)) (Fin.cons a (fun t : Fin k => ν ⟨0 + t.val, by omega⟩)) else 0) *
        (if ∀ j : Fin (k + 1), ¬ (k - 1 ≤ j.val ∧ j.val < (k - 1) + 2) → ν j = τ j then
          Y (fun t => ν ⟨(k - 1) + t.val, by omega⟩) (fun t => τ ⟨(k - 1) + t.val, by omega⟩) else 0) := by
      apply Finset.sum_congr rfl; intro a _
      -- Filter `μ` to those with `μ 0 = a`, which biject with `ν : BlockState n (k + 1)` via `μ = Fin.cons a ν`!
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun ν : BlockState n (k + 1) => (Fin.cons a ν : BlockState n (k + 2)))))]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro ν _
          have h1_iff : (∀ j : Fin (k + 2), ¬ (0 ≤ j.val ∧ j.val < 0 + (k + 1)) →
                (Fin.cons a σ : BlockState n (k + 2)) j = (Fin.cons a ν : BlockState n (k + 2)) j) ↔
              (∀ j : Fin (k + 1), ¬ (0 ≤ j.val ∧ j.val < 0 + k) → σ j = ν j) := by
            constructor
            · intro h j hj
              have hjl : j = Fin.last k := Fin.ext (by have := j.isLt; simp; omega)
              subst hjl
              have := h (Fin.last (k + 1)) (by simp)
              have hs : (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k).succ := Fin.ext (by simp)
              rw [hs, Fin.cons_succ, Fin.cons_succ] at this; exact this
            · intro h j hj
              have hjl : j = Fin.last (k + 1) := Fin.ext (by have := j.isLt; simp; omega)
              subst hjl
              have hs : (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k).succ := Fin.ext (by simp)
              rw [hs, Fin.cons_succ, Fin.cons_succ]; exact h (Fin.last k) (by simp)
          have h2_iff : (∀ j : Fin (k + 2), ¬ (k ≤ j.val ∧ j.val < k + 2) →
                (Fin.cons a ν : BlockState n (k + 2)) j = (Fin.cons a τ : BlockState n (k + 2)) j) ↔
              (∀ j : Fin (k + 1), ¬ (k - 1 ≤ j.val ∧ j.val < (k - 1) + 2) → ν j = τ j) := by
            constructor
            · intro h j hj
              have := h j.succ (by dsimp; omega)
              simpa [Fin.cons_succ] using this
            · intro h j hj
              by_cases hj0 : j.val = 0
              · have : j = 0 := Fin.ext hj0; subst this; simp
              · have hs : j = (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (k + 1)).succ := Fin.ext (by dsimp; omega)
                rw [hs, Fin.cons_succ, Fin.cons_succ]; exact h _ (by dsimp; omega)
          have hargX : ∀ u : BlockState n (k + 1),
              (fun t : Fin (k + 1) => (Fin.cons a u : BlockState n (k + 2)) ⟨0 + t.val, by omega⟩) =
              Fin.cons a (fun t : Fin k => u ⟨0 + t.val, by omega⟩) := by
            intro u; funext t
            by_cases ht0 : t.val = 0
            · have : t = 0 := Fin.ext ht0; subst this; simp
            · have hs1 : (⟨0 + t.val, by omega⟩ : Fin (k + 2)) = (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin (k + 1)).succ := Fin.ext (by dsimp; omega)
              have hs2 : t = (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin k).succ := Fin.ext (by dsimp; omega)
              rw [hs1, Fin.cons_succ]; conv_rhs => rw [hs2, Fin.cons_succ]
              congr 1; exact Fin.ext (by dsimp; omega)
          have hargY : ∀ u : BlockState n (k + 1),
              (fun t : Fin 2 => (Fin.cons a u : BlockState n (k + 2)) ⟨k + t.val, by omega⟩) =
              (fun t : Fin 2 => u ⟨(k - 1) + t.val, by omega⟩) := by
            intro u; funext t
            have hs : (⟨k + t.val, by omega⟩ : Fin (k + 2)) = (⟨(k - 1) + t.val, by omega⟩ : Fin (k + 1)).succ :=
              Fin.ext (by dsimp; omega)
            rw [hs, Fin.cons_succ]
          by_cases hc1 : ∀ j : Fin (k + 1), ¬ (0 ≤ j.val ∧ j.val < 0 + k) → σ j = ν j
          · by_cases hc2 : ∀ j : Fin (k + 1), ¬ (k - 1 ≤ j.val ∧ j.val < (k - 1) + 2) → ν j = τ j
            · rw [if_pos (h1_iff.mpr hc1), if_pos (h2_iff.mpr hc2), if_pos hc1, if_pos hc2,
                  hargX σ, hargX ν, hargY ν, hargY τ]
            · rw [if_neg (fun h => hc2 (h2_iff.mp h)), if_neg hc2, mul_zero, mul_zero]
          · rw [if_neg (fun h => hc1 (h1_iff.mp h)), if_neg hc1, zero_mul, zero_mul]
        · intro ν1 _ ν2 _ heq; funext t; have := congr_fun heq t.succ; simpa [Fin.cons_succ] using this
      · intro μ _ hμ
        by_cases h2 : ∀ j : Fin (k + 2), ¬ (k ≤ j.val ∧ j.val < k + 2) →
            μ j = (Fin.cons a τ : BlockState n (k + 2)) j
        · exfalso; apply hμ
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨fun t => μ t.succ, ?_⟩
          funext j
          by_cases hj0 : j.val = 0
          · have : j = 0 := Fin.ext hj0; subst this
            have := h2 0 (by simp; omega); simpa using this.symm
          · have hs : j = (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (k + 1)).succ := Fin.ext (by dsimp; omega)
            rw [hs, Fin.cons_succ]
        · rw [if_neg h2, mul_zero]
    rw [hLHS, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ν _
    rw [← Finset.sum_mul]
    congr 1
    split_ifs with hc
    · rfl
    · simp
  have htrL_mul' : ∀ (X : BlockOp n (k + 1)) (Y : BlockOp n 2),
      trLeft (liftBlock k (by omega : k + 2 ≤ k + 2) Y *
              liftBlock 0 (by omega : 0 + (k + 1) ≤ k + 2) X) =
      liftBlock (k - 1) (by omega : (k - 1) + 2 ≤ k + 1) Y *
      liftBlock 0 (by omega : 0 + k ≤ k + 1) (trLeft X) := by
    intro X Y; ext σ τ
    simp only [trLeft, Matrix.mul_apply, liftBlock, Matrix.of_apply]
    have hLHS : (∑ a : Fin (n + 1), ∑ μ : BlockState n (k + 2),
        (if ∀ j : Fin (k + 2), ¬ (k ≤ j.val ∧ j.val < k + 2) → (Fin.cons a σ : BlockState n (k + 2)) j = μ j then
          Y (fun t => (Fin.cons a σ : BlockState n (k + 2)) ⟨k + t.val, by omega⟩) (fun t => μ ⟨k + t.val, by omega⟩) else 0) *
        (if ∀ j : Fin (k + 2), ¬ (0 ≤ j.val ∧ j.val < 0 + (k + 1)) → μ j = (Fin.cons a τ : BlockState n (k + 2)) j then
          X (fun t => μ ⟨0 + t.val, by omega⟩) (fun t => (Fin.cons a τ : BlockState n (k + 2)) ⟨0 + t.val, by omega⟩) else 0)) =
      ∑ a : Fin (n + 1), ∑ ν : BlockState n (k + 1),
        (if ∀ j : Fin (k + 1), ¬ (k - 1 ≤ j.val ∧ j.val < (k - 1) + 2) → σ j = ν j then
          Y (fun t => σ ⟨(k - 1) + t.val, by omega⟩) (fun t => ν ⟨(k - 1) + t.val, by omega⟩) else 0) *
        (if ∀ j : Fin (k + 1), ¬ (0 ≤ j.val ∧ j.val < 0 + k) → ν j = τ j then
          X (Fin.cons a (fun t : Fin k => ν ⟨0 + t.val, by omega⟩)) (Fin.cons a (fun t : Fin k => τ ⟨0 + t.val, by omega⟩)) else 0) := by
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun ν : BlockState n (k + 1) => (Fin.cons a ν : BlockState n (k + 2)))))]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro ν _
          have h1_iff : (∀ j : Fin (k + 2), ¬ (k ≤ j.val ∧ j.val < k + 2) →
                (Fin.cons a σ : BlockState n (k + 2)) j = (Fin.cons a ν : BlockState n (k + 2)) j) ↔
              (∀ j : Fin (k + 1), ¬ (k - 1 ≤ j.val ∧ j.val < (k - 1) + 2) → σ j = ν j) := by
            constructor
            · intro h j hj; have := h j.succ (by dsimp; omega); simpa [Fin.cons_succ] using this
            · intro h j hj
              by_cases hj0 : j.val = 0
              · have : j = 0 := Fin.ext hj0; subst this; simp
              · have hs : j = (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (k + 1)).succ := Fin.ext (by dsimp; omega)
                rw [hs, Fin.cons_succ, Fin.cons_succ]; exact h _ (by dsimp; omega)
          have h2_iff : (∀ j : Fin (k + 2), ¬ (0 ≤ j.val ∧ j.val < 0 + (k + 1)) →
                (Fin.cons a ν : BlockState n (k + 2)) j = (Fin.cons a τ : BlockState n (k + 2)) j) ↔
              (∀ j : Fin (k + 1), ¬ (0 ≤ j.val ∧ j.val < 0 + k) → ν j = τ j) := by
            constructor
            · intro h j hj
              have hjl : j = Fin.last k := Fin.ext (by have := j.isLt; simp; omega)
              subst hjl
              have := h (Fin.last (k + 1)) (by simp)
              have hs : (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k).succ := Fin.ext (by simp)
              rw [hs, Fin.cons_succ, Fin.cons_succ] at this; exact this
            · intro h j hj
              have hjl : j = Fin.last (k + 1) := Fin.ext (by have := j.isLt; simp; omega)
              subst hjl
              have hs : (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k).succ := Fin.ext (by simp)
              rw [hs, Fin.cons_succ, Fin.cons_succ]; exact h (Fin.last k) (by simp)
          have hargX : ∀ u : BlockState n (k + 1),
              (fun t : Fin (k + 1) => (Fin.cons a u : BlockState n (k + 2)) ⟨0 + t.val, by omega⟩) =
              Fin.cons a (fun t : Fin k => u ⟨0 + t.val, by omega⟩) := by
            intro u; funext t
            by_cases ht0 : t.val = 0
            · have : t = 0 := Fin.ext ht0; subst this; simp
            · have hs1 : (⟨0 + t.val, by omega⟩ : Fin (k + 2)) = (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin (k + 1)).succ := Fin.ext (by dsimp; omega)
              have hs2 : t = (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin k).succ := Fin.ext (by dsimp; omega)
              rw [hs1, Fin.cons_succ]; conv_rhs => rw [hs2, Fin.cons_succ]
              congr 1; exact Fin.ext (by dsimp; omega)
          have hargY : ∀ u : BlockState n (k + 1),
              (fun t : Fin 2 => (Fin.cons a u : BlockState n (k + 2)) ⟨k + t.val, by omega⟩) =
              (fun t : Fin 2 => u ⟨(k - 1) + t.val, by omega⟩) := by
            intro u; funext t
            have hs : (⟨k + t.val, by omega⟩ : Fin (k + 2)) = (⟨(k - 1) + t.val, by omega⟩ : Fin (k + 1)).succ :=
              Fin.ext (by dsimp; omega)
            rw [hs, Fin.cons_succ]
          by_cases hc1 : ∀ j : Fin (k + 1), ¬ (k - 1 ≤ j.val ∧ j.val < (k - 1) + 2) → σ j = ν j
          · by_cases hc2 : ∀ j : Fin (k + 1), ¬ (0 ≤ j.val ∧ j.val < 0 + k) → ν j = τ j
            · rw [if_pos (h1_iff.mpr hc1), if_pos (h2_iff.mpr hc2), if_pos hc1, if_pos hc2,
                  hargX ν, hargX τ, hargY σ, hargY ν]
            · rw [if_neg (fun h => hc2 (h2_iff.mp h)), if_neg hc2, mul_zero, mul_zero]
          · rw [if_neg (fun h => hc1 (h1_iff.mp h)), if_neg hc1, zero_mul, zero_mul]
        · intro ν1 _ ν2 _ heq; funext t; have := congr_fun heq t.succ; simpa [Fin.cons_succ] using this
      · intro μ _ hμ
        by_cases h1 : ∀ j : Fin (k + 2), ¬ (k ≤ j.val ∧ j.val < k + 2) →
            (Fin.cons a σ : BlockState n (k + 2)) j = μ j
        · exfalso; apply hμ
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨fun t => μ t.succ, ?_⟩
          funext j
          by_cases hj0 : j.val = 0
          · have : j = 0 := Fin.ext hj0; subst this
            have := h1 0 (by simp; omega); simpa using this
          · have hs : j = (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (k + 1)).succ := Fin.ext (by dsimp; omega)
            rw [hs, Fin.cons_succ]
        · rw [if_neg h1, zero_mul]
    rw [hLHS, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ν _
    rw [← Finset.mul_sum]
    congr 1
    split_ifs with hc
    · rfl
    · simp
  have htrR_mul : ∀ (X : BlockOp n (k + 1)) (Y : BlockOp n 2),
      trRight (liftBlock 0 (by omega : 0 + (k + 1) ≤ k + 2) X *
               liftBlock k (by omega : k + 2 ≤ k + 2) Y) =
      X * liftBlock k (by omega : k + 1 ≤ k + 1) (trRight Y) := by
    intro X Y; ext σ τ
    simp only [trRight, Matrix.mul_apply, liftBlock, Matrix.of_apply]
    have hLHS : (∑ a : Fin (n + 1), ∑ μ : BlockState n (k + 2),
        (if ∀ j : Fin (k + 2), ¬ (0 ≤ j.val ∧ j.val < 0 + (k + 1)) → (Fin.snoc σ a : BlockState n (k + 2)) j = μ j then
          X (fun t => (Fin.snoc σ a : BlockState n (k + 2)) ⟨0 + t.val, by omega⟩) (fun t => μ ⟨0 + t.val, by omega⟩) else 0) *
        (if ∀ j : Fin (k + 2), ¬ (k ≤ j.val ∧ j.val < k + 2) → μ j = (Fin.snoc τ a : BlockState n (k + 2)) j then
          Y (fun t => μ ⟨k + t.val, by omega⟩) (fun t => (Fin.snoc τ a : BlockState n (k + 2)) ⟨k + t.val, by omega⟩) else 0)) =
      ∑ a : Fin (n + 1), ∑ ν : BlockState n (k + 1),
        X σ ν *
        (if ∀ j : Fin (k + 1), ¬ (k ≤ j.val ∧ j.val < k + 1) → ν j = τ j then
          Y (Fin.snoc (fun t : Fin 1 => ν ⟨k + t.val, by omega⟩) a)
            (Fin.snoc (fun t : Fin 1 => τ ⟨k + t.val, by omega⟩) a) else 0) := by
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun ν => Fin.snoc ν a : BlockState n (k + 1) → BlockState n (k + 2))))]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro ν _
          rw [if_pos (by intro j hj; have : j = Fin.last (k + 1) := Fin.ext (by have := j.isLt; simp; omega); subst this; simp)]
          have h2_iff : (∀ j : Fin (k + 2), ¬ (k ≤ j.val ∧ j.val < k + 2) →
                (Fin.snoc ν a : BlockState n (k + 2)) j = (Fin.snoc τ a : BlockState n (k + 2)) j) ↔
              (∀ j : Fin (k + 1), ¬ (k ≤ j.val ∧ j.val < k + 1) → ν j = τ j) := by
            constructor
            · intro h j hj; have := h j.castSucc (by dsimp; omega); simpa [Fin.snoc_castSucc] using this
            · intro h j hj
              have hcs : j = (⟨j.val, by have := j.isLt; omega⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
              rw [hcs, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact h _ (by dsimp; omega)
          have hargX : ∀ u : BlockState n (k + 1),
              (fun t : Fin (k + 1) => (Fin.snoc u a : BlockState n (k + 2)) ⟨0 + t.val, by omega⟩) = u := by
            intro u; funext t
            have hcs : (⟨0 + t.val, by omega⟩ : Fin (k + 2)) = t.castSucc := Fin.ext (by simp)
            rw [hcs, Fin.snoc_castSucc]
          have hargY : ∀ u : BlockState n (k + 1),
              (fun t : Fin 2 => (Fin.snoc u a : BlockState n (k + 2)) ⟨k + t.val, by omega⟩) =
              Fin.snoc (fun t : Fin 1 => u ⟨k + t.val, by omega⟩) a := by
            intro u; funext t; fin_cases t
            · have hcs : (⟨k + 0, by omega⟩ : Fin (k + 2)) = (⟨k + 0, by omega⟩ : Fin (k + 1)).castSucc := Fin.ext (by simp)
              rw [hcs, Fin.snoc_castSucc]; rfl
            · have hl : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext (by simp)
              rw [hl, Fin.snoc_last]; rfl
          rw [hargX σ, hargX ν]
          by_cases hc2 : ∀ j : Fin (k + 1), ¬ (k ≤ j.val ∧ j.val < k + 1) → ν j = τ j
          · rw [if_pos (h2_iff.mpr hc2), if_pos hc2, hargY ν, hargY τ]
          · rw [if_neg (fun h => hc2 (h2_iff.mp h)), if_neg hc2]
        · intro ν1 _ ν2 _ heq; funext t; have := congr_fun heq t.castSucc; simpa [Fin.snoc_castSucc] using this
      · intro μ _ hμ
        by_cases h1 : ∀ j : Fin (k + 2), ¬ (0 ≤ j.val ∧ j.val < 0 + (k + 1)) →
            (Fin.snoc σ a : BlockState n (k + 2)) j = μ j
        · exfalso; apply hμ
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨fun t => μ t.castSucc, ?_⟩
          funext j
          by_cases hjl : j.val = k + 1
          · have : j = Fin.last (k + 1) := Fin.ext (by simp [hjl]); subst this
            have := h1 (Fin.last (k + 1)) (by simp); simpa using this
          · have hcs : j = (⟨j.val, by have := j.isLt; omega⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
            rw [hcs, Fin.snoc_castSucc]
        · rw [if_neg h1, zero_mul]
    rw [hLHS, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ν _
    rw [← Finset.mul_sum]
    congr 1; split_ifs <;> simp
  have htrR_mul' : ∀ (X : BlockOp n (k + 1)) (Y : BlockOp n 2),
      trRight (liftBlock k (by omega : k + 2 ≤ k + 2) Y *
               liftBlock 0 (by omega : 0 + (k + 1) ≤ k + 2) X) =
      liftBlock k (by omega : k + 1 ≤ k + 1) (trRight Y) * X := by
    intro X Y; ext σ τ
    simp only [trRight, Matrix.mul_apply, liftBlock, Matrix.of_apply]
    have hLHS : (∑ a : Fin (n + 1), ∑ μ : BlockState n (k + 2),
        (if ∀ j : Fin (k + 2), ¬ (k ≤ j.val ∧ j.val < k + 2) → (Fin.snoc σ a : BlockState n (k + 2)) j = μ j then
          Y (fun t => (Fin.snoc σ a : BlockState n (k + 2)) ⟨k + t.val, by omega⟩) (fun t => μ ⟨k + t.val, by omega⟩) else 0) *
        (if ∀ j : Fin (k + 2), ¬ (0 ≤ j.val ∧ j.val < 0 + (k + 1)) → μ j = (Fin.snoc τ a : BlockState n (k + 2)) j then
          X (fun t => μ ⟨0 + t.val, by omega⟩) (fun t => (Fin.snoc τ a : BlockState n (k + 2)) ⟨0 + t.val, by omega⟩) else 0)) =
      ∑ a : Fin (n + 1), ∑ ν : BlockState n (k + 1),
        (if ∀ j : Fin (k + 1), ¬ (k ≤ j.val ∧ j.val < k + 1) → σ j = ν j then
          Y (Fin.snoc (fun t : Fin 1 => σ ⟨k + t.val, by omega⟩) a)
            (Fin.snoc (fun t : Fin 1 => ν ⟨k + t.val, by omega⟩) a) else 0) *
        X ν τ := by
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun ν => Fin.snoc ν a : BlockState n (k + 1) → BlockState n (k + 2))))]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro ν _
          have h1_iff : (∀ j : Fin (k + 2), ¬ (k ≤ j.val ∧ j.val < k + 2) →
                (Fin.snoc σ a : BlockState n (k + 2)) j = (Fin.snoc ν a : BlockState n (k + 2)) j) ↔
              (∀ j : Fin (k + 1), ¬ (k ≤ j.val ∧ j.val < k + 1) → σ j = ν j) := by
            constructor
            · intro h j hj; have := h j.castSucc (by dsimp; omega); simpa [Fin.snoc_castSucc] using this
            · intro h j hj
              have hcs : j = (⟨j.val, by have := j.isLt; omega⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
              rw [hcs, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact h _ (by dsimp; omega)
          have h2_true : ∀ j : Fin (k + 2), ¬ (0 ≤ j.val ∧ j.val < 0 + (k + 1)) →
              (Fin.snoc ν a : BlockState n (k + 2)) j = (Fin.snoc τ a : BlockState n (k + 2)) j := by
            intro j hj; have : j = Fin.last (k + 1) := Fin.ext (by have := j.isLt; simp; omega); subst this; simp
          have hargX : ∀ u : BlockState n (k + 1),
              (fun t : Fin (k + 1) => (Fin.snoc u a : BlockState n (k + 2)) ⟨0 + t.val, by omega⟩) = u := by
            intro u; funext t
            have hcs : (⟨0 + t.val, by omega⟩ : Fin (k + 2)) = t.castSucc := Fin.ext (by simp)
            rw [hcs, Fin.snoc_castSucc]
          have hargY : ∀ u : BlockState n (k + 1),
              (fun t : Fin 2 => (Fin.snoc u a : BlockState n (k + 2)) ⟨k + t.val, by omega⟩) =
              Fin.snoc (fun t : Fin 1 => u ⟨k + t.val, by omega⟩) a := by
            intro u; funext t; fin_cases t
            · have hcs : (⟨k + 0, by omega⟩ : Fin (k + 2)) = (⟨k + 0, by omega⟩ : Fin (k + 1)).castSucc := Fin.ext (by simp)
              rw [hcs, Fin.snoc_castSucc]; rfl
            · have hl : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext (by simp)
              rw [hl, Fin.snoc_last]; rfl
          rw [if_pos h2_true, hargX ν, hargX τ]
          by_cases hc1 : ∀ j : Fin (k + 1), ¬ (k ≤ j.val ∧ j.val < k + 1) → σ j = ν j
          · rw [if_pos (h1_iff.mpr hc1), if_pos hc1, hargY σ, hargY ν]
          · rw [if_neg (fun h => hc1 (h1_iff.mp h)), if_neg hc1]
        · intro ν1 _ ν2 _ heq; funext t; have := congr_fun heq t.castSucc; simpa [Fin.snoc_castSucc] using this
      · intro μ _ hμ
        by_cases h2 : ∀ j : Fin (k + 2), ¬ (0 ≤ j.val ∧ j.val < 0 + (k + 1)) →
            μ j = (Fin.snoc τ a : BlockState n (k + 2)) j
        · exfalso; apply hμ
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨fun t => μ t.castSucc, ?_⟩
          funext j
          by_cases hjl : j.val = k + 1
          · have : j = Fin.last (k + 1) := Fin.ext (by simp [hjl]); subst this
            have := h2 (Fin.last (k + 1)) (by simp); simpa using this.symm
          · have hcs : j = (⟨j.val, by have := j.isLt; omega⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
            rw [hcs, Fin.snoc_castSucc]
        · rw [if_neg h2, mul_zero]
    rw [hLHS, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ν _
    rw [← Finset.sum_mul]
    congr 1; split_ifs <;> simp
  constructor
  · simp only [comm, trLeft_sub, htrL_mul, htrL_mul', htrL_A, liftBlock_zero, zero_mul, mul_zero, sub_self]
  · simp only [comm, trRight_sub, htrR_mul, htrR_mul', htrR_B, liftBlock_zero, zero_mul, mul_zero, sub_self]

/-- Exact leading-range formula for the boost step:
`(infComm (boostOp (physInfH n lam)) Q).blk 0 (m + 3) = ((m + 1 : ℕ) : ℂ) • [h_{m+1,m+2}, Q_{0..m+1}]`! -/
lemma physBoostQ_top_block (n : ℕ) (lam : Fin (n + 1) → ℝ) (m : ℕ) (Q : InfOp n)
    (hQ : Q.HasRange (m + 2)) :
    (infComm (boostOp (physInfH n lam)) Q).blk 0 (m + 3) =
    ((m + 1 : ℕ) : ℂ) •
      comm (liftBlock (m + 1) (by omega : (m + 1) + 2 ≤ m + 3) (mat2ToBlock2 (hTraceless n lam)))
           (liftBlock 0 (by omega : 0 + (m + 2) ≤ m + 3) (Q.blk 0 (m + 2))) := by
  have hB : (boostOp (physInfH n lam)).HasRange 2 := fun i k hk => by
    simp [boostOp_blk, physInfH_hasRange n lam i k hk]
  set P := 2 + (m + 2)
  set b : ℤ := -(P : ℤ)
  set U := P + (m + 3) + P
  rw [infComm_blk_eq_window (boostOp (physInfH n lam)) Q hB hQ 0 (m + 3) (by omega) b U (by omega) (by omega)]
  have hcomm_sum : comm (winOp (boostOp (physInfH n lam)) 2 b U) (winOp Q (m + 2) b U) =
      ∑ p ∈ Finset.Ico b (b + (U : ℤ)), ∑ r ∈ Finset.Icc 1 2,
      ∑ q ∈ Finset.Ico b (b + (U : ℤ)), ∑ s ∈ Finset.Icc 1 (m + 2),
        comm (if hp : (p - b).toNat + r ≤ U then liftBlock (p - b).toNat hp ((boostOp (physInfH n lam)).blk p r) else 0)
             (if hq : (q - b).toNat + s ≤ U then liftBlock (q - b).toNat hq (Q.blk q s) else 0) := by
    simp_rw [winOp, comm_sum_left, comm_sum_right]
  rw [hcomm_sum]; simp only [exactSub_sum]
  -- Only `(p = m + 1, r = 2, q = 0, s = m + 2)` survives (since `(p = 0, r = 2, q = 1, s = m + 2)` has weight `0`!)
  rw [Finset.sum_eq_single ((m + 1 : ℕ) : ℤ)]
  · rw [Finset.sum_eq_single 2]
    · rw [Finset.sum_eq_single (0 : ℤ)]
      · rw [Finset.sum_eq_single (m + 2)]
        · have hp_in : (((m + 1 : ℕ) : ℤ) - b).toNat + 2 ≤ U := by omega
          have hq_in : (0 - b).toNat + (m + 2) ≤ U := by omega
          rw [dif_pos hp_in, dif_pos hq_in, boostOp_blk, physInfH_blk_two]
          -- Lift both to `[0, m + 3)` inside `[b, b + U)`:
          have hu_in : (0 - b).toNat + (m + 3) ≤ U := by omega
          have hlp : liftBlock (((m + 1 : ℕ) : ℤ) - b).toNat hp_in (((((m + 1 : ℕ) : ℤ) : ℂ)) • mat2ToBlock2 (hTraceless n lam)) =
              liftBlock (0 - b).toNat hu_in
                (liftBlock (m + 1) (by omega) (((((m + 1 : ℕ) : ℤ) : ℂ)) • mat2ToBlock2 (hTraceless n lam))) := by
            rw [liftBlock_comp]; congr 1; omega
          have hlq : liftBlock (0 - b).toNat hq_in (Q.blk 0 (m + 2)) =
              liftBlock (0 - b).toNat hu_in (liftBlock 0 (by omega) (Q.blk 0 (m + 2))) := by
            rw [liftBlock_comp]; congr 1
          rw [hlp, hlq, ← liftBlock_comm, exactSub_liftBlock hu_in (by omega) (by omega), dif_pos (by omega)]
          have hsub0 : (0 - b).toNat - (0 - b).toNat = 0 := Nat.sub_self _
          rw [liftBlock_smul]
          have hsmul : comm (((((m + 1 : ℕ) : ℤ) : ℂ)) • liftBlock (m + 1) (by omega : (m + 1) + 2 ≤ m + 3) (mat2ToBlock2 (hTraceless n lam)))
              (liftBlock 0 (by omega : 0 + (m + 2) ≤ m + 3) (Q.blk 0 (m + 2))) =
              ((m + 1 : ℕ) : ℂ) • comm (liftBlock (m + 1) (by omega : (m + 1) + 2 ≤ m + 3) (mat2ToBlock2 (hTraceless n lam)))
                (liftBlock 0 (by omega : 0 + (m + 2) ≤ m + 3) (Q.blk 0 (m + 2))) := by
            simp [comm, smul_sub]
          rw [hsmul, exactSub_smul]
          congr 1
          have htr : IsTracelessBlock (m + 3)
              (comm (liftBlock (m + 1) (by omega : (m + 1) + 2 ≤ m + 3) (mat2ToBlock2 (hTraceless n lam)))
                    (liftBlock 0 (by omega : 0 + (m + 2) ≤ m + 3) (Q.blk 0 (m + 2)))) := by
            have h1 := isTracelessBlock_comm_overlap_right (k := m + 1) (by omega)
              (Q.blk 0 (m + 2)) (mat2ToBlock2 (hTraceless n lam)) (Q.exact 0 (m + 2))
              (hTraceless_block2_traceless n lam)
            have hflip : comm (liftBlock (m + 1) (by omega : (m + 1) + 2 ≤ m + 3) (mat2ToBlock2 (hTraceless n lam)))
                (liftBlock 0 (by omega : 0 + (m + 2) ≤ m + 3) (Q.blk 0 (m + 2))) =
                -comm (liftBlock 0 (by omega : 0 + (m + 2) ≤ m + 3) (Q.blk 0 (m + 2)))
                  (liftBlock (m + 1) (by omega : (m + 1) + 2 ≤ m + 3) (mat2ToBlock2 (hTraceless n lam))) := by
              simp [comm]
            rw [hflip]; exact isTracelessBlock_neg h1
          have hes := exactSub_self _ htr
          rw [← hes]; congr 1
        · intro s hs hne
          simp only [Finset.mem_Icc] at hs
          -- `s < m + 2`, so overlapping union length `≤ 2 + s - 1 < m + 3`!
          by_cases hp_in : (((m + 1 : ℕ) : ℤ) - b).toNat + 2 ≤ U
          · by_cases hq_in : (0 - b).toNat + s ≤ U
            · rw [dif_pos hp_in, dif_pos hq_in]
              by_cases hov : ((m + 1 : ℕ) : ℤ) < (s : ℤ) ∧ (0 : ℤ) < ((m + 1 : ℕ) : ℤ) + 2
              · omega
              · have hdisj : (((m + 1 : ℕ) : ℤ) - b).toNat + 2 ≤ (0 - b).toNat ∨ (0 - b).toNat + s ≤ (((m + 1 : ℕ) : ℤ) - b).toNat := by omega
                rw [liftBlock_comm_disjoint _ _ hp_in hq_in hdisj, exactSub_zero]
            · rw [dif_pos hp_in, dif_neg hq_in]; simp [comm, exactSub_zero]
          · rw [dif_neg hp_in]; simp [comm, exactSub_zero]
        · intro hm; exfalso; apply hm; simp
      · intro q hq hne
        simp only [Finset.mem_Ico] at hq
        apply Finset.sum_eq_zero; intro s hs
        simp only [Finset.mem_Icc] at hs
        by_cases hp_in : (((m + 1 : ℕ) : ℤ) - b).toNat + 2 ≤ U
        · by_cases hq_in : (q - b).toNat + s ≤ U
          · rw [dif_pos hp_in, dif_pos hq_in]
            by_cases hov : ((m + 1 : ℕ) : ℤ) < q + (s : ℤ) ∧ q < ((m + 1 : ℕ) : ℤ) + 2
            · set u := min ((m + 1 : ℕ) : ℤ) q; set v := max (((m + 1 : ℕ) : ℤ) + 2) (q + (s : ℤ))
              have huv_in : (u - b).toNat + (v - u).toNat ≤ U := by omega
              have hlp : liftBlock (((m + 1 : ℕ) : ℤ) - b).toNat hp_in ((boostOp (physInfH n lam)).blk ((m + 1 : ℕ) : ℤ) 2) =
                  liftBlock (u - b).toNat huv_in (liftBlock (((m + 1 : ℕ) : ℤ) - u).toNat (by omega) ((boostOp (physInfH n lam)).blk ((m + 1 : ℕ) : ℤ) 2)) := by
                rw [liftBlock_comp]; congr 1; omega
              have hlq : liftBlock (q - b).toNat hq_in (Q.blk q s) =
                  liftBlock (u - b).toNat huv_in (liftBlock (q - u).toNat (by omega) (Q.blk q s)) := by
                rw [liftBlock_comp]; congr 1; omega
              rw [hlp, hlq, ← liftBlock_comm, exactSub_liftBlock huv_in (by omega) (by omega), dif_neg (by intro hcov; dsimp only [u, v] at hcov; omega)]
            · have hdisj : (((m + 1 : ℕ) : ℤ) - b).toNat + 2 ≤ (q - b).toNat ∨ (q - b).toNat + s ≤ (((m + 1 : ℕ) : ℤ) - b).toNat := by omega
              rw [liftBlock_comm_disjoint _ _ hp_in hq_in hdisj, exactSub_zero]
          · rw [dif_pos hp_in, dif_neg hq_in]; simp [comm, exactSub_zero]
        · rw [dif_neg hp_in]; simp [comm, exactSub_zero]
      · intro hm; exfalso; apply hm; simp only [Finset.mem_Ico]; omega
    · intro r hr hne
      simp only [Finset.mem_Icc] at hr
      apply Finset.sum_eq_zero; intro q _
      apply Finset.sum_eq_zero; intro s _
      rw [boostOp_blk, physInfH_blk_ne_two n lam _ hne, smul_zero]
      split_ifs <;> simp [liftBlock_zero, comm, exactSub_zero]
    · intro hm; exfalso; apply hm; simp
  · intro p hp hne
    simp only [Finset.mem_Ico] at hp
    apply Finset.sum_eq_zero; intro r hr
    simp only [Finset.mem_Icc] at hr
    by_cases hr2 : r = 2
    · subst hr2
      by_cases hp0 : p = 0
      · subst hp0
        apply Finset.sum_eq_zero; intro q _
        apply Finset.sum_eq_zero; intro s _
        simp [boostOp_blk, liftBlock_zero, comm, exactSub_zero]
      · apply Finset.sum_eq_zero; intro q hq
        simp only [Finset.mem_Ico] at hq
        apply Finset.sum_eq_zero; intro s hs
        simp only [Finset.mem_Icc] at hs
        by_cases hp_in : (p - b).toNat + 2 ≤ U
        · by_cases hq_in : (q - b).toNat + s ≤ U
          · rw [dif_pos hp_in, dif_pos hq_in]
            by_cases hov : p < q + (s : ℤ) ∧ q < p + 2
            · set u := min p q; set v := max (p + 2) (q + (s : ℤ))
              have huv_in : (u - b).toNat + (v - u).toNat ≤ U := by omega
              have hlp : liftBlock (p - b).toNat hp_in ((boostOp (physInfH n lam)).blk p 2) =
                  liftBlock (u - b).toNat huv_in (liftBlock (p - u).toNat (by omega) ((boostOp (physInfH n lam)).blk p 2)) := by
                rw [liftBlock_comp]; congr 1; omega
              have hlq : liftBlock (q - b).toNat hq_in (Q.blk q s) =
                  liftBlock (u - b).toNat huv_in (liftBlock (q - u).toNat (by omega) (Q.blk q s)) := by
                rw [liftBlock_comp]; congr 1; omega
              rw [hlp, hlq, ← liftBlock_comm, exactSub_liftBlock huv_in (by omega) (by omega), dif_neg (by intro hcov; dsimp only [u, v] at hcov; omega)]
            · have hdisj : (p - b).toNat + 2 ≤ (q - b).toNat ∨ (q - b).toNat + s ≤ (p - b).toNat := by omega
              rw [liftBlock_comm_disjoint _ _ hp_in hq_in hdisj, exactSub_zero]
          · rw [dif_pos hp_in, dif_neg hq_in]; simp [comm, exactSub_zero]
        · rw [dif_neg hp_in]; simp [comm, exactSub_zero]
    · apply Finset.sum_eq_zero; intro q _
      apply Finset.sum_eq_zero; intro s _
      rw [boostOp_blk, physInfH_blk_ne_two n lam _ hr2, smul_zero]
      split_ifs <;> simp [liftBlock_zero, comm, exactSub_zero]
  · intro hm; exfalso; apply hm; simp only [Finset.mem_Ico]; omega

/-- Bridge: `toRing N (physBoostQ n lam 1) 3 = - ringJ3 n N (hTraceless n lam)` for `N ≥ 7`. -/
lemma toRing_physBoostQ_one (n N : ℕ) [NeZero N] (hN : 7 ≤ N) (lam : Fin (n + 1) → ℝ) :
    toRing N (physBoostQ n lam 1) 3 = -ringJ3 n N (hTraceless n lam) := by
  -- `physBoostQ n lam 1 = infComm (boostOp H) H` has ONLY range-3 block `blk 0 3 = [h_{1,2}, h_{0,1}]`
  -- (Wait: let's check its range-1 and range-2 blocks too! They vanish by `comm [h_{0,1}, h_{0,1}] = 0`
  -- and `isTracelessBlock_comm_overlap_right`!)
  -- Even faster: compute `(physBoostQ n lam 1).blk 0 k` for `k = 1, 2, 3`!
  -- Wait: for `k = 1, 2`, `exactSub 0 k [h_{p,p+1}, h_{q,q+1}]` vanishes because `[h_{p,p+1}, h_{p,p+1}] = 0`
  -- and for `|p - q| = 1`, `[h_{p,p+1}, h_{p+1,p+2}]` is ALREADY `IsTracelessBlock 3`, so its `exactSub`
  -- onto any sub-interval of length `k < 3` is `0`!
  have hblk_lt3 : ∀ k : ℕ, 1 ≤ k → k < 3 → (physBoostQ n lam 1).blk 0 k = 0 := by
    intro k hk1 hk3
    have hB : (boostOp (physInfH n lam)).HasRange 2 := fun i r hr => by
      simp [boostOp_blk, physInfH_hasRange n lam i r hr]
    set b : ℤ := -(4 : ℤ)
    set U := 4 + k + 4
    change (infComm (boostOp (physInfH n lam)) (physInfH n lam)).blk 0 k = 0
    rw [infComm_blk_eq_window (boostOp (physInfH n lam)) (physInfH n lam) hB (physInfH_hasRange n lam) 0 k hk1 b U (by omega) (by omega)]
    have hcomm_sum : comm (winOp (boostOp (physInfH n lam)) 2 b U) (winOp (physInfH n lam) 2 b U) =
        ∑ p ∈ Finset.Ico b (b + (U : ℤ)), ∑ r ∈ Finset.Icc 1 2,
        ∑ q ∈ Finset.Ico b (b + (U : ℤ)), ∑ s ∈ Finset.Icc 1 2,
          comm (if hp : (p - b).toNat + r ≤ U then liftBlock (p - b).toNat hp ((boostOp (physInfH n lam)).blk p r) else 0)
               (if hq : (q - b).toNat + s ≤ U then liftBlock (q - b).toNat hq ((physInfH n lam).blk q s) else 0) := by
      simp_rw [winOp, comm_sum_left, comm_sum_right]
    rw [hcomm_sum]; simp only [exactSub_sum]
    apply Finset.sum_eq_zero; intro p hp
    apply Finset.sum_eq_zero; intro r hr
    apply Finset.sum_eq_zero; intro q hq
    apply Finset.sum_eq_zero; intro s hs
    simp only [Finset.mem_Ico] at hp hq; simp only [Finset.mem_Icc] at hr hs
    by_cases hr2 : r = 2
    · subst hr2
      by_cases hs2 : s = 2
      · subst hs2
        by_cases hp_in : (p - b).toNat + 2 ≤ U
        · by_cases hq_in : (q - b).toNat + 2 ≤ U
          · rw [dif_pos hp_in, dif_pos hq_in, boostOp_blk, physInfH_blk_two, physInfH_blk_two]
            by_cases hpq : p = q
            · subst hpq; simp [liftBlock_smul, comm, smul_sub, exactSub_zero]
            · by_cases hov : p < q + 2 ∧ q < p + 2
              · -- `|p - q| = 1`: commutator is `IsTracelessBlock 3` on `[min p q, min p q + 3)`!
                -- Wait: `extractSub` of an `IsTracelessBlock 3` onto a proper sub-interval of length `< 3` is `0`!
                set u := min p q
                have huv_in : (u - b).toNat + 3 ≤ U := by omega
                have hlp : liftBlock (p - b).toNat hp_in ((p : ℂ) • mat2ToBlock2 (hTraceless n lam)) =
                    liftBlock (u - b).toNat huv_in (liftBlock (p - u).toNat (by omega) ((p : ℂ) • mat2ToBlock2 (hTraceless n lam))) := by
                  rw [liftBlock_comp]; congr 1; omega
                have hlq : liftBlock (q - b).toNat hq_in (mat2ToBlock2 (hTraceless n lam)) =
                    liftBlock (u - b).toNat huv_in (liftBlock (q - u).toNat (by omega) (mat2ToBlock2 (hTraceless n lam))) := by
                  rw [liftBlock_comp]; congr 1; omega
                rw [hlp, hlq, ← liftBlock_comm, exactSub_liftBlock huv_in (by omega) hk1]
                split_ifs with hcov
                · -- Inside `[u, u + 3)`, `M := comm (liftBlock (p - u) _) (liftBlock (q - u) _)` is `IsTracelessBlock 3`!
                  -- So `extractSub a k _ M = 0` for `k < 3` (since `a = 0` traces right, `a > 0` traces left)!
                  set M : BlockOp n 3 := comm (liftBlock (p - u).toNat (by omega) ((p : ℂ) • mat2ToBlock2 (hTraceless n lam)))
                    (liftBlock (q - u).toNat (by omega) (mat2ToBlock2 (hTraceless n lam)))
                  have hM_tr : IsTracelessBlock 3 M := by
                    have hbase := isTracelessBlock_comm_overlap_right (k := 1) (by omega)
                      (mat2ToBlock2 (hTraceless n lam)) (mat2ToBlock2 (hTraceless n lam))
                      (hTraceless_block2_traceless n lam) (hTraceless_block2_traceless n lam)
                    have hpq1 : (p - u).toNat = 0 ∧ (q - u).toNat = 1 ∨ (p - u).toNat = 1 ∧ (q - u).toNat = 0 := by omega
                    rcases hpq1 with ⟨hpu, hqu⟩ | ⟨hpu, hqu⟩
                    · have hlb : ∀ (r1 r2 : ℕ) (h1 : r1 + 2 ≤ 3) (h2 : r2 + 2 ≤ 3), r1 = r2 →
                          liftBlock r1 h1 (mat2ToBlock2 (hTraceless n lam)) = liftBlock r2 h2 (mat2ToBlock2 (hTraceless n lam)) := by
                        rintro _ _ _ _ rfl; rfl
                      have hEq : M = (p : ℂ) • comm (liftBlock 0 (by omega) (mat2ToBlock2 (hTraceless n lam)))
                          (liftBlock 1 (by omega) (mat2ToBlock2 (hTraceless n lam))) := by
                        dsimp [M]; rw [liftBlock_smul]; simp only [comm, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
                        rw [hlb _ 0 _ _ hpu, hlb _ 1 _ _ hqu]
                      rw [hEq]; exact isTracelessBlock_smul _ hbase
                    · have hlb : ∀ (r1 r2 : ℕ) (h1 : r1 + 2 ≤ 3) (h2 : r2 + 2 ≤ 3), r1 = r2 →
                          liftBlock r1 h1 (mat2ToBlock2 (hTraceless n lam)) = liftBlock r2 h2 (mat2ToBlock2 (hTraceless n lam)) := by
                        rintro _ _ _ _ rfl; rfl
                      have hEq : M = (-(p : ℂ)) • comm (liftBlock 0 (by omega) (mat2ToBlock2 (hTraceless n lam)))
                          (liftBlock 1 (by omega) (mat2ToBlock2 (hTraceless n lam))) := by
                        dsimp [M]; rw [liftBlock_smul, hlb _ 1 (by omega) (by omega) hpu, hlb _ 0 (by omega) (by omega) hqu]
                        simp only [comm, neg_smul, smul_sub, Matrix.smul_mul, Matrix.mul_smul, neg_sub]
                        abel
                      rw [hEq]; exact isTracelessBlock_smul _ hbase
                  -- For any `M : BlockOp n 3` with `trLeft M = 0 ∧ trRight M = 0`, `extractSub a k _ M = 0` when `k < 3`!
                  have h0 : extractSub ((0 - b).toNat - (u - b).toNat) k (by omega) M = 0 := by
                    set a := (0 - b).toNat - (u - b).toNat
                    by_cases ha0 : a = 0
                    · -- `a = 0, k ≤ 2`: `extractSub 0 k M` factors through `trRight M = 0`!
                      cases k with
                      | zero => omega
                      | succ k' =>
                        cases k' with
                        | zero =>
                          -- `a = 0, k = 1`: `extractSub 0 1 M = (n+1)⁻¹ • trRight (extractSub 0 2 M)`!
                          have h1 := trRight_extractSub (n := n) (L := 3) (a := 0) (k := 1) (by omega) M
                          have h2 := trRight_extractSub (n := n) (L := 3) (a := 0) (k := 2) (by omega) M
                          rw [extractSub_self, hM_tr.2] at h2
                          have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := nat_succ_cast_ne_zero n
                          have hex02 : extractSub 0 2 (by omega) M = 0 := by
                            have := congr_arg (fun X => (((n + 1 : ℕ) : ℂ)⁻¹) • X) h2
                            simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at this
                            exact this.symm
                          rw [hex02, trRight_zero] at h1
                          have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := nat_succ_cast_ne_zero n
                          have := congr_arg (fun X => (((n + 1 : ℕ) : ℂ)⁻¹) • X) h1
                          simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at this
                          rw [← this.symm]; congr 1
                        | succ k'' =>
                          have hk2 : k'' = 0 := by omega
                          subst hk2
                          have h2 := trRight_extractSub (n := n) (L := 3) (a := 0) (k := 2) (by omega) M
                          rw [extractSub_self, hM_tr.2] at h2
                          have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := nat_succ_cast_ne_zero n
                          have := congr_arg (fun X => (((n + 1 : ℕ) : ℂ)⁻¹) • X) h2
                          simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at this
                          rw [← this.symm]; congr 1
                    · -- `a ≥ 1`: `extractSub a k M` factors through `trLeft M = 0`!
                      have h2 := trLeft_extractSub (n := n) (L := 3) (a := 0) (k := 2) (by omega) M
                      rw [extractSub_self, hM_tr.1] at h2
                      have hex12 : extractSub 1 2 (by omega) M = 0 := by
                        have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := nat_succ_cast_ne_zero n
                        have := congr_arg (fun X => (((n + 1 : ℕ) : ℂ)⁻¹) • X) h2
                        simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at this
                        exact this.symm
                      by_cases hk2 : k = 2
                      · subst hk2; have ha1 : a = 1 := by omega
                        rw [← hex12]; congr 1
                      · have hk1' : k = 1 := by omega
                        subst hk1'
                        by_cases ha1 : a = 1
                        · have h1 := trRight_extractSub (n := n) (L := 3) (a := 1) (k := 1) (by omega) M
                          rw [hex12, trRight_zero] at h1
                          have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := nat_succ_cast_ne_zero n
                          have := congr_arg (fun X => (((n + 1 : ℕ) : ℂ)⁻¹) • X) h1
                          simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at this
                          rw [← this.symm]; congr 1
                        · have ha2 : a = 2 := by omega
                          have h1 := trLeft_extractSub (n := n) (L := 3) (a := 1) (k := 1) (by omega) M
                          rw [hex12, trLeft_zero] at h1
                          have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := nat_succ_cast_ne_zero n
                          have := congr_arg (fun X => (((n + 1 : ℕ) : ℂ)⁻¹) • X) h1
                          simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at this
                          rw [← this.symm]; congr 1
                  rw [exactSub, h0, projExactBlock_zero]
                · rfl
              · have hdisj : (p - b).toNat + 2 ≤ (q - b).toNat ∨ (q - b).toNat + 2 ≤ (p - b).toNat := by omega
                rw [liftBlock_comm_disjoint _ _ hp_in hq_in hdisj, exactSub_zero]
          · rw [dif_pos hp_in, dif_neg hq_in]; simp [comm, exactSub_zero]
        · rw [dif_neg hp_in]; simp [comm, exactSub_zero]
      · rw [physInfH_blk_ne_two n lam _ hs2]; split_ifs <;> simp [liftBlock_zero, comm, exactSub_zero]
    · rw [boostOp_blk, physInfH_blk_ne_two n lam _ hr2, smul_zero]
      split_ifs <;> simp [liftBlock_zero, comm, exactSub_zero]
  simp only [toRing]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  rw [hblk_lt3 1 (by omega) (by omega), hblk_lt3 2 (by omega) (by omega)]
  simp only [embedRing_zero, Finset.sum_const_zero, zero_add]
  have htop := physBoostQ_top_block n lam 0 (physInfH n lam) (physInfH_hasRange n lam)
  simp only [Nat.zero_add, Nat.cast_one, one_smul, physInfH_blk_two] at htop
  change ∑ j : ZMod N, embedRing j ((infComm (boostOp (physInfH n lam)) (physInfH n lam)).blk 0 3) = _
  rw [htop]
  simp only [ringJ3, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [embedRing_comm (by omega), embedRing_liftBlock (by omega), embedRing_liftBlock (by omega),
      Nat.zero_add, physInfH_blk_two, embedRing_mat2ToBlock2, embedRing_mat2ToBlock2]
  simp [comm]

/-- For every `lam` in the five integrable families, `[H, Q_3] = 0` on the infinite chain `ℤ`! -/
theorem physInfH_comm_Q1_eq_zero (n : ℕ) (hn : 1 ≤ n) (lam : Fin (n + 1) → ℝ)
    (hnc : NonconstantSpec lam) (hfam : InFiveFamilies n lam) :
    infComm (physInfH n lam) (physBoostQ n lam 1) = 0 := by
  let N : ℕ := 11
  haveI : NeZero N := ⟨by omega⟩
  have hTI1 : IsTransInv (physBoostQ n lam 1) :=
    isTransInv_boost_comm (physInfH n lam) (physInfH n lam)
      (physInfH_isTransInv n lam) (physInfH_isTransInv n lam) (infComm_self _)
  have hTI_comm : IsTransInv (infComm (physInfH n lam) (physBoostQ n lam 1)) := by
    rw [isTransInv_iff_shift_one, infComm_shift,
        (isTransInv_iff_shift_one _).mp (physInfH_isTransInv n lam),
        (isTransInv_iff_shift_one _).mp hTI1]
  have hR_comm : (infComm (physInfH n lam) (physBoostQ n lam 1)).HasRange 5 :=
    infComm_hasRange (physInfH n lam) (physBoostQ n lam 1) (physInfH_hasRange n lam) (physBoostQ_hasRange n lam 1)
  apply toRing_injective (N := N) _ 5 hTI_comm hR_comm (by omega)
  rw [toRing_infComm (physInfH n lam) (physBoostQ n lam 1) 2 3
        (physInfH_isTransInv n lam) hTI1 (physInfH_hasRange n lam) (physBoostQ_hasRange n lam 1) (by omega)]
  rw [toRing_physInfH, toRing_physBoostQ_one n N (by omega)]
  -- `hTraceless n lam = h - c • 1`, so `ringHam (hTraceless) = ringHam h - (N * c) • 1`
  -- and `ringJ3 (hTraceless) = ringJ3 h`!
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
  have hJ3 : ringJ3 n N (hTraceless n lam) = ringJ3 n N h := by
    dsimp only [hTraceless, ringJ3]
    apply Finset.sum_congr rfl; intro i _
    have hbond : ∀ k : ZMod N, embedBond n N k (h - c • (1 : Mat2 n)) =
        embedBond n N k h - c • (1 : RingOp n N) := by
      intro k; ext σ τ
      simp only [embedBond, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hσ : σ = τ
      · subst hσ; simp
      · rw [if_neg hσ, mul_zero, sub_zero]
        by_cases hall : ∀ j : ZMod N, j ≠ k → j ≠ k + 1 → σ j = τ j
        · rw [if_pos hall, if_pos hall]
          have hne : (σ k, σ (k + 1)) ≠ (τ k, τ (k + 1)) := by
            intro heq; apply hσ; funext j
            by_cases h1 : j = k
            · subst h1; exact congr_arg Prod.fst heq
            · by_cases h2 : j = k + 1
              · subst h2; exact congr_arg Prod.snd heq
              · exact hall j h1 h2
          simp [hne]
        · rw [if_neg hall, if_neg hall]
    rw [hbond i, hbond (i + 1)]
    simp only [comm, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]; abel
  rw [hHam, hJ3]
  have hcons := ring_J3_conserved_of_inFiveFamilies n N hn (by omega) lam hnc hfam
  have hflip : comm (ringHam n N h) (ringJ3 n N h) = 0 := by
    rw [comm_flip, hcons, neg_zero]
  simp only [comm, sub_mul, mul_sub, mul_neg, neg_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one] at hflip ⊢
  rw [show -(ringHam n N h * ringJ3 n N h - ((N : ℂ) * c) • ringJ3 n N h) -
      (-(ringJ3 n N h * ringHam n N h) - -(((N : ℂ) * c) • ringJ3 n N h)) =
      -(ringHam n N h * ringJ3 n N h - ringJ3 n N h * ringHam n N h) by abel, hflip, neg_zero]

/-- **Unconditional Physical Hokkyo Theorem 1 & Corollary 2 on `ℤ`** (Closes `E02-Hboost`):
for every spin `n ≥ 1` and every non-constant SU(2)-invariant interaction `lam` in the five
integrable families I–V, the concrete boost hierarchy `physBoostQ n lam m` (`m : ℕ`) on the
infinite spin chain `ℤ` is:
1. translation-invariant;
2. strictly range-`(m + 2)` (`HasRange (m + 2)` and `(physBoostQ n lam m).blk 0 (m + 2) ≠ 0`);
3. conserved (`[H, Q_{m+2}] = 0`);
4. mutually commuting (`[Q_{m₁+2}, Q_{m₂+2}] = 0`). -/
theorem hokkyo_theorem1_physical (n : ℕ) (hn : 1 ≤ n) (lam : Fin (n + 1) → ℝ)
    (hnc : NonconstantSpec lam) (hfam : InFiveFamilies n lam) :
    (∀ m, IsTransInv (physBoostQ n lam m)) ∧
    (∀ m, (physBoostQ n lam m).HasRange (m + 2)) ∧
    (∀ m, (physBoostQ n lam m).blk 0 (m + 2) ≠ 0) ∧
    (∀ m, infComm (physInfH n lam) (physBoostQ n lam m) = 0) ∧
    (∀ m₁ m₂, infComm (physBoostQ n lam m₁) (physBoostQ n lam m₂) = 0) := by
  have hQ1 := physInfH_comm_Q1_eq_zero n hn lam hnc hfam
  have hThm1 := inf_hokkyo_theorem1 (physInfH n lam) (physInfH_isTransInv n lam)
    (physInfH_isHermitian n lam) hQ1
  refine ⟨hThm1.1, physBoostQ_hasRange n lam, ?_, hThm1.2.1, hThm1.2.2⟩
  intro m
  induction m with
  | zero =>
    intro h0
    apply hTraceless_ne_zero n lam hnc
    ext ⟨a, b⟩ ⟨a', b'⟩
    have h := congrFun (congrFun h0 (Fin.cons a (fun _ => b))) (Fin.cons a' (fun _ => b'))
    simpa [physBoostQ, infBoostQ, physInfH_blk_two, mat2ToBlock2] using h
  | succ m ih =>
    intro h0
    have htop := physBoostQ_top_block n lam m (physBoostQ n lam m) (physBoostQ_hasRange n lam m)
    change (infComm (boostOp (physInfH n lam)) (physBoostQ n lam m)).blk 0 (m + 3) = 0 at h0
    rw [htop] at h0
    have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hcomm0 : comm (liftBlock (m + 1) (by omega : (m + 1) + 2 ≤ m + 3) (mat2ToBlock2 (hTraceless n lam)))
        (liftBlock 0 (by omega : 0 + (m + 2) ≤ m + 3) ((physBoostQ n lam m).blk 0 (m + 2))) = 0 :=
      (smul_eq_zero.mp h0).resolve_left hne
    have hcomm0' : comm (liftBlock 0 (by omega : 0 + (m + 2) ≤ m + 3) ((physBoostQ n lam m).blk 0 (m + 2)))
        (liftBlock (m + 1) (by omega : (m + 1) + 2 ≤ m + 3) (mat2ToBlock2 (hTraceless n lam))) = 0 := by
      rw [comm_flip, hcomm0, neg_zero]
    have htrR : trRight ((physBoostQ n lam m).blk 0 (m + 2)) = 0 :=
      ((physBoostQ n lam m).exact 0 (m + 2)).2
    exact ih (block_endpoint_comm_injective_right hn lam hnc _ htrR hcomm0')

/-- **Unconditional Physical Hokkyo Corollary 2 on Periodic Rings `RingOp n N`**:
for every spin `n ≥ 1`, every non-constant `lam` in the five integrable families I–V, and any
periodic ring size `N`, the wrapped boost charges `Q_m^{(N)} = toRing N (physBoostQ n lam m) (m + 2)`
are nonzero (for `2 * (m + 2) ≤ N`), conserved (`[H^{(N)}, Q_m^{(N)}] = 0` for `2 * (m + 4) < N`),
and mutually commuting (`[Q_{m₁}^{(N)}, Q_{m₂}^{(N)}] = 0` for `2 * (m₁ + m₂ + 4) < N`). -/
theorem hokkyo_corollary2_physical (n N : ℕ) [NeZero N] (hn : 1 ≤ n)
    (lam : Fin (n + 1) → ℝ) (hnc : NonconstantSpec lam) (hfam : InFiveFamilies n lam) :
    (∀ m, 2 * (m + 2) ≤ N → toRing N (physBoostQ n lam m) (m + 2) ≠ 0) ∧
    (∀ m, 2 * (m + 4) < N →
      comm (ringHam n N (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j))
           (toRing N (physBoostQ n lam m) (m + 2)) = 0) ∧
    (∀ m₁ m₂, 2 * (m₁ + m₂ + 4) < N →
      comm (toRing N (physBoostQ n lam m₁) (m₁ + 2))
           (toRing N (physBoostQ n lam m₂) (m₂ + 2)) = 0) := by
  have hT := hokkyo_theorem1_physical n hn lam hnc hfam
  refine ⟨?_, ?_, ?_⟩
  · intro m hN h0
    have hQ0 := toRing_injective (physBoostQ n lam m) (m + 2) (hT.1 m) (hT.2.1 m) hN h0
    exact hT.2.2.1 m (by rw [hQ0]; rfl)
  · intro m hN
    have hcomm := toRing_infComm (N := N) (physInfH n lam) (physBoostQ n lam m) 2 (m + 2)
      (physInfH_isTransInv n lam) (hT.1 m) (physInfH_hasRange n lam) (hT.2.1 m) (by omega)
    rw [hT.2.2.2.1 m, toRing_zero, toRing_physInfH] at hcomm
    -- `ringHam n N (hTraceless) = ringHam n N h - (N * c) • 1`, so `comm` is identical!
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
    rw [hHam] at hcomm
    simp only [comm, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one] at hcomm ⊢
    rw [show ringHam n N h * toRing N (physBoostQ n lam m) (m + 2) -
        toRing N (physBoostQ n lam m) (m + 2) * ringHam n N h =
        (ringHam n N h * toRing N (physBoostQ n lam m) (m + 2) -
          ((N : ℂ) * c) • toRing N (physBoostQ n lam m) (m + 2)) -
        (toRing N (physBoostQ n lam m) (m + 2) * ringHam n N h -
          ((N : ℂ) * c) • toRing N (physBoostQ n lam m) (m + 2)) by abel, ← hcomm]
  · intro m₁ m₂ hN
    have hcomm := toRing_infComm (N := N) (physBoostQ n lam m₁) (physBoostQ n lam m₂) (m₁ + 2) (m₂ + 2)
      (hT.1 m₁) (hT.1 m₂) (hT.2.1 m₁) (hT.2.1 m₂) (by omega)
    rw [hT.2.2.2.2 m₁ m₂, toRing_zero] at hcomm
    exact hcomm.symm

end AllSpin
