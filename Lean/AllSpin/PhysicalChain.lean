import AllSpin.FamilyVPhysical
import AllSpin.LocalCharges
import AllSpin.HokkyoTheorems

/-!
# AllSpin.PhysicalChain

Concrete physical periodic spin-`S` ring (`ZMod N`) and infinite-chain (`ℤ`) operator algebra
formalizing Appendix B (`AllSpin_Classification_Final.tex`, lines 496–547) and Corollary 2
on actual Hilbert spaces `V_S^{\otimes N}`:

1. Concrete periodic ring `RingState n N := ZMod N → Fin (n + 1)` and operator algebra
   `RingOp n N := Matrix (RingState n N) (RingState n N) ℂ`, with site embeddings `embedBond`,
   `embedTriple`, Hamiltonian `ringHam n N h`, and canonical 3-site charge `ringJ3 n N h`.
2. **Concrete C03 (Sufficiency & Converse on `RingOp n N`)**:
   - `ring_comm_J3_H`: `[J₃, H] = ∑ i, embedTriple i (reshetikhinD h₁₂ h₂₃)` on every ring `N ≥ 6`.
   - `ring_J3_conserved_of_physicalRC` & `ring_J3_conserved_of_inFiveFamilies`:
     Every integrable family I–V gives a concrete conserved 3-site charge `[J₃, H] = 0` on every ring `N ≥ 6`.
   - `reshetikhinD_split_implies_physicalRC`: Any 2-site decomposition `D = embed12 X + embed23 Z`
     for an `SU(2)`-invariant real symmetric `h` implies `PhysicalRC n h` via partial traces `tr1`, `tr3`
     and `reversal_odd_to_rc` (zero Haar integration needed).
3. **Concrete C01 (Endpoint Commutator Injectivity & `J₃ ≠ 0`)**:
   - `su2_commutant_scalar`: Any matrix commuting with `SpMat n, SmMat n, SzMat n` is scalar.
   - `endpoint_comm_injective_left`, `endpoint_comm_injective_right`: For any nonconstant real
     `SU(2)`-invariant `h`, `b ↦ [b ⊗ I, h]` and `b ↦ [I ⊗ b, h]` are injective on traceless `b`.
   - `comm_embed12_embed23_ne_zero` & `ringJ3_ne_zero`: `J₃ ≠ 0` on every ring `N ≥ 6`.
-/

open Matrix BigOperators Finset

namespace AllSpin

/-! ### 1. Concrete Periodic Spin-`S` Ring (`ZMod N`) Operator Algebra -/

/-- Basis states of a periodic spin-`S` (`n = 2S`) chain of length `N`: `ZMod N → Fin (n + 1)`. -/
abbrev RingState (n N : ℕ) := ZMod N → Fin (n + 1)

/-- Operator algebra on the periodic spin-`S` ring `V_S^{\otimes N}`. -/
abbrev RingOp (n N : ℕ) := Matrix (RingState n N) (RingState n N) ℂ

/-- Embed a two-site operator `h` on bond `(i, i + 1)` of a periodic ring `ZMod N`. -/
def embedBond (n N : ℕ) [NeZero N] (i : ZMod N) (h : Matrix (Site2 n) (Site2 n) ℂ) : RingOp n N :=
  Matrix.of fun s t =>
    if ∀ j : ZMod N, j ≠ i → j ≠ i + 1 → s j = t j then
      h (s i, s (i + 1)) (t i, t (i + 1))
    else 0

/-- Embed a three-site operator `T` on triple `(i, i + 1, i + 2)` of a periodic ring `ZMod N`. -/
def embedTriple (n N : ℕ) [NeZero N] (i : ZMod N) (T : Matrix (Site3 n) (Site3 n) ℂ) : RingOp n N :=
  Matrix.of fun s t =>
    if ∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → s j = t j then
      T (s i, s (i + 1), s (i + 2)) (t i, t (i + 1), t (i + 2))
    else 0

/-- Periodic-ring nearest-neighbour Hamiltonian `H = ∑_{i ∈ ZMod N} h_{i, i+1}`. -/
def ringHam (n N : ℕ) [NeZero N] (h : Matrix (Site2 n) (Site2 n) ℂ) : RingOp n N :=
  ∑ i : ZMod N, embedBond n N i h

/-- Canonical three-site charge `J₃ = ∑_{i ∈ ZMod N} [h_{i, i+1}, h_{i+1, i+2}]`. -/
def ringJ3 (n N : ℕ) [NeZero N] (h : Matrix (Site2 n) (Site2 n) ℂ) : RingOp n N :=
  ∑ i : ZMod N, comm (embedBond n N i h) (embedBond n N (i + 1) h)

lemma zmod_add_one_ne {N : ℕ} (hN : 2 ≤ N) (i : ZMod N) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : ZMod N) = 0 := by linear_combination h
  have hdv : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h1)
  have := Nat.le_of_dvd (by omega) hdv
  omega

lemma zmod_add_two_ne {N : ℕ} (hN : 3 ≤ N) (i : ZMod N) : i + 2 ≠ i := by
  intro h
  have h2 : (2 : ZMod N) = 0 := by linear_combination h
  have hdv : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h2)
  have := Nat.le_of_dvd (by omega) hdv
  omega

lemma zmod_add_two_ne_add_one {N : ℕ} (hN : 2 ≤ N) (i : ZMod N) : i + 2 ≠ i + 1 := by
  intro h; apply zmod_add_one_ne hN i; linear_combination h

lemma embedBond_eq_embedTriple_12 (n N : ℕ) [NeZero N] (hN : 3 ≤ N) (i : ZMod N)
    (A : Matrix (Site2 n) (Site2 n) ℂ) :
    embedBond n N i A = embedTriple n N i (embed12 n A) := by
  ext s t
  simp only [embedBond, embedTriple, embed12, Matrix.of_apply]
  by_cases h3 : ∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → s j = t j
  · rw [if_pos h3]
    by_cases h2 : s (i + 2) = t (i + 2)
    · rw [if_pos h2, if_pos]
      intro j hj0 hj1
      by_cases hj2 : j = i + 2
      · rw [hj2]; exact h2
      · exact h3 j hj0 hj1 hj2
    · rw [if_neg h2, if_neg]
      intro hall; apply h2
      exact hall (i + 2) (zmod_add_two_ne hN i) (zmod_add_two_ne_add_one (by omega) i)
  · rw [if_neg h3, if_neg]
    intro hall; apply h3
    intro j hj0 hj1 _; exact hall j hj0 hj1

lemma embedBond_eq_embedTriple_23 (n N : ℕ) [NeZero N] (hN : 3 ≤ N) (i : ZMod N)
    (A : Matrix (Site2 n) (Site2 n) ℂ) :
    embedBond n N (i + 1) A = embedTriple n N i (embed23 n A) := by
  ext s t
  simp only [embedBond, embedTriple, embed23, Matrix.of_apply, add_assoc, show (1 : ZMod N) + 1 = 2 by ring]
  by_cases h3 : ∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → s j = t j
  · rw [if_pos h3]
    by_cases h0 : s i = t i
    · rw [if_pos h0, if_pos]
      intro j hj1 hj2
      by_cases hj0 : j = i
      · rw [hj0]; exact h0
      · exact h3 j hj0 hj1 hj2
    · rw [if_neg h0, if_neg]
      intro hall; apply h0
      exact hall i (Ne.symm (zmod_add_one_ne (by omega) i)) (Ne.symm (zmod_add_two_ne hN i))
  · rw [if_neg h3, if_neg]
    intro hall; apply h3
    intro j _ hj1 hj2; exact hall j hj1 hj2

lemma embedTriple_add (n N : ℕ) [NeZero N] (i : ZMod N) (A B : Matrix (Site3 n) (Site3 n) ℂ) :
    embedTriple n N i (A + B) = embedTriple n N i A + embedTriple n N i B := by
  ext s t; simp only [embedTriple, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp

lemma embedTriple_sub (n N : ℕ) [NeZero N] (i : ZMod N) (A B : Matrix (Site3 n) (Site3 n) ℂ) :
    embedTriple n N i (A - B) = embedTriple n N i A - embedTriple n N i B := by
  ext s t; simp only [embedTriple, Matrix.sub_apply, Matrix.of_apply]; split_ifs <;> simp

lemma embedTriple_mul (n N : ℕ) [NeZero N] (hN : 3 ≤ N) (i : ZMod N)
    (A B : Matrix (Site3 n) (Site3 n) ℂ) :
    embedTriple n N i A * embedTriple n N i B = embedTriple n N i (A * B) := by
  have hi01 : i ≠ i + 1 := Ne.symm (zmod_add_one_ne (by omega) i)
  have hi02 : i ≠ i + 2 := Ne.symm (zmod_add_two_ne hN i)
  have hi12 : i + 1 ≠ i + 2 := Ne.symm (zmod_add_two_ne_add_one (by omega) i)
  ext s t
  simp only [Matrix.mul_apply, embedTriple, Matrix.of_apply]
  by_cases hst : ∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → s j = t j
  · rw [if_pos hst]
    let mkState : Site3 n → RingState n N := fun p j =>
      if j = i then p.1 else if j = i + 1 then p.2.1 else if j = i + 2 then p.2.2 else s j
    have hmk_i : ∀ p, mkState p i = p.1 := fun p => by simp [mkState]
    have hmk_1 : ∀ p, mkState p (i + 1) = p.2.1 := fun p => by simp [mkState, hi01.symm]
    have hmk_2 : ∀ p, mkState p (i + 2) = p.2.2 := fun p => by simp [mkState, hi02.symm, hi12.symm]
    have hmk_out : ∀ p j, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → mkState p j = s j := fun p j h0 h1 h2 => by
      simp [mkState, h0, h1, h2]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun u : RingState n N => ∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → s j = u j)]
    have hzero : ∑ u ∈ Finset.univ.filter (fun u : RingState n N => ¬∀ j, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → s j = u j),
        (if ∀ j, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → s j = u j then A (s i, s (i + 1), s (i + 2)) (u i, u (i + 1), u (i + 2)) else 0) *
        (if ∀ j, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → u j = t j then B (u i, u (i + 1), u (i + 2)) (t i, t (i + 1), t (i + 2)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro u hu; simp [(Finset.mem_filter.mp hu).2]
    rw [hzero, add_zero]
    symm
    apply Finset.sum_bij (fun p _ => mkState p)
    · intro p _; apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, fun j h0 h1 h2 => (hmk_out p j h0 h1 h2).symm⟩
    · intro p₁ _ p₂ _ h
      have h0 := congrFun h i; have h1 := congrFun h (i + 1); have h2 := congrFun h (i + 2)
      rw [hmk_i, hmk_i] at h0; rw [hmk_1, hmk_1] at h1; rw [hmk_2, hmk_2] at h2
      exact Prod.ext h0 (Prod.ext h1 h2)
    · intro u hu
      have hsu := (Finset.mem_filter.mp hu).2
      refine ⟨(u i, u (i + 1), u (i + 2)), Finset.mem_univ _, ?_⟩
      funext j; dsimp only [mkState]
      split_ifs with h0 h1 h2
      · rw [h0]
      · rw [h1]
      · rw [h2]
      · exact hsu j h0 h1 h2
    · intro p _
      have hsu : ∀ j, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → s j = mkState p j := fun j h0 h1 h2 => (hmk_out p j h0 h1 h2).symm
      have hut : ∀ j, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → mkState p j = t j := fun j h0 h1 h2 =>
        (hmk_out p j h0 h1 h2).trans (hst j h0 h1 h2)
      rw [if_pos hsu, if_pos hut, hmk_i, hmk_1, hmk_2]
  · rw [if_neg hst]
    apply Finset.sum_eq_zero; intro u _
    by_cases hsu : ∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → s j = u j
    · have hnot : ¬∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → u j = t j := by
        intro hut; apply hst; intro j h0 h1 h2; exact (hsu j h0 h1 h2).trans (hut j h0 h1 h2)
      simp [hnot]
    · simp [hsu]

lemma embedBond_comm_disjoint (n N : ℕ) [NeZero N] (hN : 4 ≤ N) (i j : ZMod N)
    (h0 : j ≠ i) (h1 : j ≠ i + 1) (h2 : j + 1 ≠ i)
    (A B : Matrix (Site2 n) (Site2 n) ℂ) :
    comm (embedBond n N i A) (embedBond n N j B) = 0 := by
  have hi01 : i ≠ i + 1 := Ne.symm (zmod_add_one_ne (by omega) i)
  have hj01 : j ≠ j + 1 := Ne.symm (zmod_add_one_ne (by omega) j)
  have h11 : j + 1 ≠ i + 1 := fun h => h0 (by linear_combination h)
  apply sub_eq_zero.mpr
  ext s t
  simp only [Matrix.mul_apply, embedBond, Matrix.of_apply]
  by_cases hout : ∀ k : ZMod N, k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 → s k = t k
  · -- Only ONE intermediate state `u₁` (matches `t` on `{i, i+1}`, `s` elsewhere) contributes to LHS,
    -- and ONE intermediate state `u₂` (matches `t` on `{j, j+1}`, `s` elsewhere) contributes to RHS!
    let u₁ : RingState n N := fun k => if k = i ∨ k = i + 1 then t k else s k
    let u₂ : RingState n N := fun k => if k = j ∨ k = j + 1 then t k else s k
    rw [Finset.sum_eq_single u₁, Finset.sum_eq_single u₂]
    · have hs1 : ∀ k, k ≠ i → k ≠ i + 1 → s k = u₁ k := fun k ha hb => by simp [u₁, ha, hb]
      have h1t : ∀ k, k ≠ j → k ≠ j + 1 → u₁ k = t k := fun k ha hb => by
        dsimp only [u₁]; split_ifs with hc
        · rfl
        · push_neg at hc; exact hout k hc.1 hc.2 ha hb
      have hs2 : ∀ k, k ≠ j → k ≠ j + 1 → s k = u₂ k := fun k ha hb => by simp [u₂, ha, hb]
      have h2t : ∀ k, k ≠ i → k ≠ i + 1 → u₂ k = t k := fun k ha hb => by
        dsimp only [u₂]; split_ifs with hc
        · rfl
        · push_neg at hc; exact hout k ha hb hc.1 hc.2
      rw [if_pos hs1, if_pos h1t, if_pos hs2, if_pos h2t]
      have hu1i : u₁ i = t i := by simp [u₁]
      have hu1i1 : u₁ (i + 1) = t (i + 1) := by simp [u₁]
      have hu1j : u₁ j = s j := by simp [u₁, h0, h1]
      have hu1j1 : u₁ (j + 1) = s (j + 1) := by simp [u₁, h2, h11]
      have hu2j : u₂ j = t j := by simp [u₂]
      have hu2j1 : u₂ (j + 1) = t (j + 1) := by simp [u₂]
      have hu2i : u₂ i = s i := by simp [u₂, h0.symm, h2.symm]
      have hu2i1 : u₂ (i + 1) = s (i + 1) := by simp [u₂, h1.symm, h11.symm]
      rw [hu1i, hu1i1, hu1j, hu1j1, hu2j, hu2j1, hu2i, hu2i1, mul_comm]
    · intro u _ hu
      by_cases ha : ∀ k, k ≠ j → k ≠ j + 1 → s k = u k
      · by_cases hb : ∀ k, k ≠ i → k ≠ i + 1 → u k = t k
        · exfalso; apply hu; funext k; dsimp only [u₂]; split_ifs with hc
          · rcases hc with hk | hk
            · rw [hk]; exact hb j h0 h1
            · rw [hk]; exact hb (j + 1) h2 h11
          · push_neg at hc; exact (ha k hc.1 hc.2).symm
        · simp [hb]
      · simp [ha]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro u _ hu
      by_cases ha : ∀ k, k ≠ i → k ≠ i + 1 → s k = u k
      · by_cases hb : ∀ k, k ≠ j → k ≠ j + 1 → u k = t k
        · exfalso; apply hu; funext k; dsimp only [u₁]; split_ifs with hc
          · rcases hc with hk | hk
            · rw [hk]; exact hb i h0.symm h2.symm
            · rw [hk]; exact hb (i + 1) h1.symm h11.symm
          · push_neg at hc; exact (ha k hc.1 hc.2).symm
        · simp [hb]
      · simp [ha]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have hL0 : ∀ u : RingState n N,
        (if ∀ k, k ≠ i → k ≠ i + 1 → s k = u k then A (s i, s (i + 1)) (u i, u (i + 1)) else 0) *
        (if ∀ k, k ≠ j → k ≠ j + 1 → u k = t k then B (u j, u (j + 1)) (t j, t (j + 1)) else 0) = 0 := by
      intro u
      by_cases ha : ∀ k, k ≠ i → k ≠ i + 1 → s k = u k
      · have hnot : ¬∀ k, k ≠ j → k ≠ j + 1 → u k = t k := by
          intro hb; apply hout; intro k hki hki1 hkj hkj1
          exact (ha k hki hki1).trans (hb k hkj hkj1)
        simp [hnot]
      · simp [ha]
    have hR0 : ∀ u : RingState n N,
        (if ∀ k, k ≠ j → k ≠ j + 1 → s k = u k then B (s j, s (j + 1)) (u j, u (j + 1)) else 0) *
        (if ∀ k, k ≠ i → k ≠ i + 1 → u k = t k then A (u i, u (i + 1)) (t i, t (i + 1)) else 0) = 0 := by
      intro u
      by_cases ha : ∀ k, k ≠ j → k ≠ j + 1 → s k = u k
      · have hnot : ¬∀ k, k ≠ i → k ≠ i + 1 → u k = t k := by
          intro hb; apply hout; intro k hki hki1 hkj hkj1
          exact (ha k hkj hkj1).trans (hb k hki hki1)
        simp [hnot]
      · simp [ha]
    rw [Finset.sum_eq_zero (fun u _ => hL0 u), Finset.sum_eq_zero (fun u _ => hR0 u)]

/-! ### 2. Concrete Periodic-Ring `[J₃, H]` Identity & Unconditional Sufficiency for Families I–V -/

/-- **Concrete periodic-ring `[J₃, H]` identity (Appendix B, line 533)**:
For any periodic ring of length `N ≥ 6` and any two-site Hamiltonian `h`,
`[J₃, H] = ∑_{i ∈ ZMod N} embedTriple n N i (reshetikhinD (embed12 n h) (embed23 n h))`! -/
theorem ring_comm_J3_H (n N : ℕ) [NeZero N] (hN : 6 ≤ N) (h : Matrix (Site2 n) (Site2 n) ℂ) :
    comm (ringJ3 n N h) (ringHam n N h) =
      ∑ i : ZMod N, embedTriple n N i (reshetikhinD (embed12 n h) (embed23 n h)) := by
  let b : ZMod N → RingOp n N := fun i => embedBond n N i h
  have hcomm_sum : comm (ringJ3 n N h) (ringHam n N h) =
      ∑ i : ZMod N, ∑ j : ZMod N, comm (comm (b i) (b (i + 1))) (b j) := by
    have hmulL : ∀ (X : RingOp n N), X * ringHam n N h = ∑ j : ZMod N, X * b j := fun X => by
      dsimp only [ringHam, b]; exact Finset.mul_sum _ _ _
    have hmulR : ∀ (X : RingOp n N), ringHam n N h * X = ∑ j : ZMod N, b j * X := fun X => by
      dsimp only [ringHam, b]; exact Finset.sum_mul _ _ _
    have hsumL : ringJ3 n N h * ringHam n N h = ∑ i : ZMod N, ∑ j : ZMod N, comm (b i) (b (i + 1)) * b j := by
      rw [ringJ3, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; exact hmulL _
    have hsumR : ringHam n N h * ringJ3 n N h = ∑ i : ZMod N, ∑ j : ZMod N, b j * comm (b i) (b (i + 1)) := by
      rw [ringJ3, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; exact hmulR _
    dsimp only [comm]; rw [hsumL, hsumR, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib]; rfl
  rw [hcomm_sum]
  -- Helper: for any `i`, only `j ∈ {i - 1, i, i + 1, i + 2}` can give a nonzero commutator with `[b i, b (i + 1)]`!
  have hdist : ∀ k : ℕ, 1 ≤ k → k < N → ∀ i : ZMod N, i + (k : ZMod N) ≠ i := by
    intro k hk1 hkN i heq
    have hk0 : (k : ZMod N) = 0 := by
      have := congrArg (· - i) heq; simpa using this
    have hdv : N ∣ k := (ZMod.natCast_eq_zero_iff k N).mp hk0
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hterm : ∀ i : ZMod N,
      ∑ j : ZMod N, comm (comm (b i) (b (i + 1))) (b j) =
        comm (comm (b i) (b (i + 1))) (b (i - 1)) +
        comm (comm (b i) (b (i + 1))) (b i) +
        comm (comm (b i) (b (i + 1))) (b (i + 1)) +
        comm (comm (b i) (b (i + 1))) (b (i + 2)) := by
    intro i
    let S : Finset (ZMod N) := {i - 1, i, i + 1, i + 2}
    have hsub : ∑ j : ZMod N, comm (comm (b i) (b (i + 1))) (b j) =
        ∑ j ∈ S, comm (comm (b i) (b (i + 1))) (b j) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hbi : comm (b j) (b i) = 0 :=
        embedBond_comm_disjoint n N (by omega) j i (Ne.symm hj.2.1)
          (fun h => hj.1 (eq_sub_of_add_eq h.symm)) (Ne.symm hj.2.2.1) h h
      have hbi1 : comm (b j) (b (i + 1)) = 0 :=
        embedBond_comm_disjoint n N (by omega) j (i + 1) (Ne.symm hj.2.2.1)
          (fun h => hj.2.1 (add_right_cancel h.symm))
          (fun h => hj.2.2.2 (by rw [← h, add_assoc]; norm_num)) h h
      have hzero : comm (b j) (comm (b i) (b (i + 1))) = 0 := comm_of_comm_eq_zero _ _ _ hbi hbi1
      have hanti : comm (comm (b i) (b (i + 1))) (b j) = -comm (b j) (comm (b i) (b (i + 1))) := by
        simp only [comm]; abel
      rw [hanti, hzero, neg_zero]
    rw [hsub]
    have hne1 : i - 1 ∉ ({i, i + 1, i + 2} : Finset (ZMod N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hdist 1 (by omega) (by omega) (i - 1) (by rw [Nat.cast_one, sub_add_cancel]; exact h.symm),
              fun h => hdist 2 (by omega) (by omega) (i - 1) (by rw [Nat.cast_ofNat]; exact (show (i - 1) + 2 = i + 1 by ring).trans h.symm),
              fun h => hdist 3 (by omega) (by omega) (i - 1) (by rw [Nat.cast_ofNat]; exact (show (i - 1) + 3 = i + 2 by ring).trans h.symm)⟩
    have hne2 : i ∉ ({i + 1, i + 2} : Finset (ZMod N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hdist 1 (by omega) (by omega) i (by simpa using h.symm),
              fun h => hdist 2 (by omega) (by omega) i (by simpa using h.symm)⟩
    have hne3 : i + 1 ≠ i + 2 := fun h => hdist 1 (by omega) (by omega) (i + 1)
      (by rw [Nat.cast_one]; exact (show (i + 1) + 1 = i + 2 by ring).trans h.symm)
    simp only [S, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3]
    abel
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib]
  -- Cancel the 4-site terms `∑ i, [[b i, b (i+1)], b (i+2)] + ∑ i, [[b i, b (i+1)], b (i-1)] = 0` by shift + Jacobi!
  have hshift : ∑ i : ZMod N, comm (comm (b i) (b (i + 1))) (b (i - 1)) =
      ∑ i : ZMod N, comm (comm (b (i + 1)) (b (i + 2))) (b i) := by
    have h1 := Fintype.sum_equiv (Equiv.addRight (1 : ZMod N))
      (fun i : ZMod N => comm (comm (b (i + 1)) (b (i + 1 + 1))) (b (i + 1 - 1)))
      (fun i : ZMod N => comm (comm (b i) (b (i + 1))) (b (i - 1)))
      (fun _ => rfl)
    rw [← h1]
    apply Finset.sum_congr rfl; intro i _
    have ha : i + 1 + 1 = i + 2 := by ring
    have hb : i + 1 - 1 = i := add_sub_cancel_right i 1
    rw [ha, hb]
  have hcancel4 : (∑ i : ZMod N, comm (comm (b i) (b (i + 1))) (b (i - 1))) +
      (∑ i : ZMod N, comm (comm (b i) (b (i + 1))) (b (i + 2))) = 0 := by
    rw [hshift, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro i _
    have h02 : comm (b i) (b (i + 2)) = 0 :=
      embedBond_comm_disjoint n N (by omega) i (i + 2)
        (fun h => hdist 2 (by omega) (by omega) i (by simpa using h))
        (fun h => hdist 1 (by omega) (by omega) (i + 1) (by rw [Nat.cast_one]; exact (show (i + 1) + 1 = i + 2 by ring).trans h))
        (fun h => hdist 3 (by omega) (by omega) i (by rw [Nat.cast_ofNat]; exact (show i + 3 = (i + 2) + 1 by ring).trans h)) h h
    rw [add_comm]
    exact jacobi_four_site_cancel (b i) (b (i + 1)) (b (i + 2)) h02
  have hrearr :
      (∑ i : ZMod N, comm (comm (b i) (b (i + 1))) (b (i - 1))) +
        (∑ i : ZMod N, comm (comm (b i) (b (i + 1))) (b i)) +
        (∑ i : ZMod N, comm (comm (b i) (b (i + 1))) (b (i + 1))) +
        (∑ i : ZMod N, comm (comm (b i) (b (i + 1))) (b (i + 2))) =
      ((∑ i : ZMod N, comm (comm (b i) (b (i + 1))) (b (i - 1))) +
        (∑ i : ZMod N, comm (comm (b i) (b (i + 1))) (b (i + 2)))) +
      ∑ i : ZMod N, (comm (comm (b i) (b (i + 1))) (b i) + comm (comm (b i) (b (i + 1))) (b (i + 1))) := by
    rw [Finset.sum_add_distrib]; abel
  rw [hrearr, hcancel4, zero_add]
  apply Finset.sum_congr rfl; intro i _
  have hb1 : b i = embedTriple n N i (embed12 n h) := embedBond_eq_embedTriple_12 n N (by omega) i h
  have hb2 : b (i + 1) = embedTriple n N i (embed23 n h) := embedBond_eq_embedTriple_23 n N (by omega) i h
  rw [hb1, hb2]
  simp only [reshetikhinD, comm, Matrix.mul_add, Matrix.add_mul, embedTriple_add, embedTriple_sub,
    ← embedTriple_mul n N (by omega) i]
  abel

/-- **Unconditional concrete ring conservation of `J₃` from `PhysicalRC`**:
On EVERY periodic ring `N ≥ 6`, `PhysicalRC n h` implies `comm (ringJ3 n N h) (ringHam n N h) = 0`! -/
theorem ring_J3_conserved_of_physicalRC (n N : ℕ) [NeZero N] (hN : 6 ≤ N)
    (h : Matrix (Site2 n) (Site2 n) ℂ) (hrc : PhysicalRC n h) :
    comm (ringJ3 n N h) (ringHam n N h) = 0 := by
  rcases hrc with ⟨E, hE⟩
  rw [ring_comm_J3_H n N hN h, hE]
  have hstep : ∀ i : ZMod N,
      embedTriple n N i (embed23 n E - embed12 n E) =
        embedBond n N (i + 1) E - embedBond n N i E := by
    intro i
    rw [embedTriple_sub, ← embedBond_eq_embedTriple_23 n N (by omega) i E,
        ← embedBond_eq_embedTriple_12 n N (by omega) i E]
  simp_rw [hstep]
  exact telescoping_ring_sum N (fun i => embedBond n N i E)

/-- **Unconditional concrete ring conservation of `J₃` for ALL FIVE integrable families I–V**:
For EVERY `n ≥ 1`, EVERY periodic ring `N ≥ 6`, and EVERY nonconstant `lam` in `InFiveFamilies n lam`,
`comm (ringJ3 n N h) (ringHam n N h) = 0`! -/
theorem ring_J3_conserved_of_inFiveFamilies (n N : ℕ) [NeZero N] (hn : 1 ≤ n) (hN : 6 ≤ N)
    (lam : Fin (n + 1) → ℝ) (hnc : NonconstantSpec lam) (hfam : InFiveFamilies n lam) :
    comm (ringJ3 n N (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j))
         (ringHam n N (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j)) = 0 :=
  ring_J3_conserved_of_physicalRC n N hN _ ((theorem1_physical n hn lam hnc).mpr hfam)

/-! ### 3. Concrete Appendix B `C01`: Scalar Commutant & Endpoint Commutator Injectivity -/

/-- Any single-site matrix commuting with `SpMat n`, `SmMat n`, `SzMat n` is a scalar multiple of `1`. -/
theorem su2_commutant_scalar (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hp : comm A (SpMat n) = 0) (_hm : comm A (SmMat n) = 0) (hz : comm A (SzMat n) = 0) :
    ∃ c : ℂ, A = c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  have hdiag : ∀ i j : Fin (n + 1), i ≠ j → A i j = 0 := by
    intro i j hij
    have h := congrFun (congrFun (sub_eq_zero.mp hz) i) j
    simp only [SzMat, spinWeight, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    have hne : ((((n : ℝ) / 2 - (j.val : ℝ) : ℝ) : ℂ) - (((n : ℝ) / 2 - (i.val : ℝ) : ℝ) : ℂ)) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
      have heq : (i.val : ℝ) = (j.val : ℝ) := by linarith
      exact hij (Fin.ext (by exact_mod_cast heq))
    exact (mul_eq_zero.mp (show A i j * _ = 0 by linear_combination h)).resolve_right hne
  have hconst : ∀ k : ℕ, (hk : k < n + 1) → A ⟨k, hk⟩ ⟨k, hk⟩ = A 0 0 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      let i0 : Fin (n + 1) := ⟨k, by omega⟩
      let i1 : Fin (n + 1) := ⟨k + 1, hk⟩
      have h := congrFun (congrFun (sub_eq_zero.mp hp) i0) i1
      simp only [Matrix.mul_apply, SpMat, Matrix.of_apply] at h
      rw [Finset.sum_eq_single i0, Finset.sum_eq_single i1] at h
      · simp only [i0, i1, ↓reduceIte] at h
        have hne : (Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero]; apply ne_of_gt; apply Real.sqrt_pos.mpr
          have hlt : (k : ℝ) < (n : ℝ) := by exact_mod_cast (show k < n by omega)
          nlinarith
        have heq : A i0 i0 = A i1 i1 := by
          have hmul : (A i0 i0 - A i1 i1) * (Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) : ℂ) = 0 := by
            linear_combination h
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)
        exact heq.symm.trans (ih (by omega))
      · intro m _ hm; rw [hdiag m i1 hm, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro m _ hm; rw [hdiag i0 m (Ne.symm hm), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨A 0 0, ?_⟩
  ext i j; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp [hconst i.val i.isLt]
  · simp [hij, hdiag i j hij]

/-- Partial trace over site 1 of a 3-site matrix `M`, producing a 2-site matrix on sites `(2, 3)`. -/
def tr1 (n : ℕ) (M : Matrix (Site3 n) (Site3 n) ℂ) : Matrix (Site2 n) (Site2 n) ℂ :=
  Matrix.of fun p q => ∑ a : Fin (n + 1), M (a, p.1, p.2) (a, q.1, q.2)

/-- Partial trace over site 3 of a 3-site matrix `M`, producing a 2-site matrix on sites `(1, 2)`. -/
def tr3 (n : ℕ) (M : Matrix (Site3 n) (Site3 n) ℂ) : Matrix (Site2 n) (Site2 n) ℂ :=
  Matrix.of fun p q => ∑ c : Fin (n + 1), M (p.1, p.2, c) (q.1, q.2, c)

/-- Partial trace over sites 1 and 3 of a 3-site matrix `M`, producing a 1-site matrix on site 2. -/
def tr13 (n : ℕ) (M : Matrix (Site3 n) (Site3 n) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun b b' => ∑ a : Fin (n + 1), ∑ c : Fin (n + 1), M (a, b, c) (a, b', c)

/-- Partial trace over site 1 of a 2-site matrix `X`, producing a 1-site matrix on site 2. -/
def tr2_1 (n : ℕ) (X : Matrix (Site2 n) (Site2 n) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun b b' => ∑ a : Fin (n + 1), X (a, b) (a, b')

/-- Partial trace over site 2 of a 2-site matrix `Z`, producing a 1-site matrix on site 1. -/
def tr2_2 (n : ℕ) (Z : Matrix (Site2 n) (Site2 n) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun a a' => ∑ b : Fin (n + 1), Z (a, b) (a', b)

lemma tr3_embed12 (n : ℕ) (X : Matrix (Site2 n) (Site2 n) ℂ) :
    tr3 n (embed12 n X) = ((n + 1 : ℕ) : ℂ) • X := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [tr3, embed12, Matrix.of_apply]

lemma tr3_embed23 (n : ℕ) (Z : Matrix (Site2 n) (Site2 n) ℂ) :
    tr3 n (embed23 n Z) = kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (tr2_2 n Z) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [tr3, embed23, kron, tr2_2, Matrix.of_apply, Matrix.one_apply]
  by_cases ha : a = a' <;> simp [ha]

lemma tr1_embed23 (n : ℕ) (Z : Matrix (Site2 n) (Site2 n) ℂ) :
    tr1 n (embed23 n Z) = ((n + 1 : ℕ) : ℂ) • Z := by
  ext ⟨b, c⟩ ⟨b', c'⟩
  simp [tr1, embed23, Matrix.of_apply]

lemma tr1_embed12 (n : ℕ) (X : Matrix (Site2 n) (Site2 n) ℂ) :
    tr1 n (embed12 n X) = kron (tr2_1 n X) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  ext ⟨b, c⟩ ⟨b', c'⟩
  simp only [tr1, embed12, kron, tr2_1, Matrix.of_apply, Matrix.one_apply]
  by_cases hc : c = c' <;> simp [hc]

lemma tr13_embed12_add_embed23 (n : ℕ) (X Z : Matrix (Site2 n) (Site2 n) ℂ) :
    tr13 n (embed12 n X + embed23 n Z) = ((n + 1 : ℕ) : ℂ) • (tr2_1 n X + tr2_2 n Z) := by
  ext b b'
  simp only [tr13, Matrix.add_apply, embed12, embed23, Matrix.of_apply, Matrix.smul_apply,
    tr2_1, tr2_2, smul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  have h1 : ∑ a : Fin (n + 1), ∑ c : Fin (n + 1), X (a, b) (a, b') = ((n + 1 : ℕ) : ℂ) * ∑ a : Fin (n + 1), X (a, b) (a, b') := by
    simp [Finset.mul_sum, mul_comm]
  have h2 : ∑ a : Fin (n + 1), ∑ c : Fin (n + 1), Z (b, c) (b', c) = ((n + 1 : ℕ) : ℂ) * ∑ c : Fin (n + 1), Z (b, c) (b', c) := by
    simp [Finset.mul_sum]
  simp only [↓reduceIte, h1, h2]; ring

/-- If a 3-site matrix `M` commutes with `S3p n`, `S3m n`, `S3z n`, then `tr3 n M` is `SU(2)`-invariant on 2 sites! -/
lemma tr3_su2_invariant (n : ℕ) (M : Matrix (Site3 n) (Site3 n) ℂ)
    (hp : M * S3p n = S3p n * M) (hm : M * S3m n = S3m n * M) (hz : M * S3z n = S3z n * M) :
    IsSU2Invariant2 n (tr3 n M) := by
  have htr_comm : ∀ (A : Matrix (Site2 n) (Site2 n) ℂ) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      M * (embed12 n A + op3 n B) = (embed12 n A + op3 n B) * M →
      comm (tr3 n M) A = 0 := by
    intro A B hAB
    apply sub_eq_zero.mpr
    ext ⟨a, b⟩ ⟨a', b'⟩
    have hsum : ∑ c : Fin (n + 1), (M * (embed12 n A + op3 n B)) (a, b, c) (a', b', c) =
        ∑ c : Fin (n + 1), ((embed12 n A + op3 n B) * M) (a, b, c) (a', b', c) := by
      apply Finset.sum_congr rfl; intro c _
      exact congrFun (congrFun hAB (a, b, c)) (a', b', c)
    have hL1 : ∑ c : Fin (n + 1), (M * embed12 n A) (a, b, c) (a', b', c) = (tr3 n M * A) (a, b) (a', b') := by
      simp only [Matrix.mul_apply, tr3, embed12, Matrix.of_apply, Fintype.sum_prod_type]
      have hinner : ∀ c : Fin (n + 1),
          (∑ x : Fin (n + 1), ∑ y : Fin (n + 1), ∑ c' : Fin (n + 1),
            M (a, b, c) (x, y, c') * (if c' = c then A (x, y) (a', b') else 0)) =
          ∑ x : Fin (n + 1), ∑ y : Fin (n + 1), M (a, b, c) (x, y, c) * A (x, y) (a', b') := by
        intro c; apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
        rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hc'; simp [hc']
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      simp_rw [hinner]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _
      rw [Finset.sum_mul]
    have hR1 : ∑ c : Fin (n + 1), (embed12 n A * M) (a, b, c) (a', b', c) = (A * tr3 n M) (a, b) (a', b') := by
      simp only [Matrix.mul_apply, tr3, embed12, Matrix.of_apply, Fintype.sum_prod_type]
      have hinner : ∀ c : Fin (n + 1),
          (∑ x : Fin (n + 1), ∑ y : Fin (n + 1), ∑ c' : Fin (n + 1),
            (if c = c' then A (a, b) (x, y) else 0) * M (x, y, c') (a', b', c)) =
          ∑ x : Fin (n + 1), ∑ y : Fin (n + 1), A (a, b) (x, y) * M (x, y, c) (a', b', c) := by
        intro c; apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
        rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hc'; simp [Ne.symm hc']
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      simp_rw [hinner]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _
      rw [Finset.mul_sum]
    have hL2 : ∑ c : Fin (n + 1), (M * op3 n B) (a, b, c) (a', b', c) =
        ∑ c : Fin (n + 1), ∑ c' : Fin (n + 1), M (a, b, c) (a', b', c') * B c' c := by
      apply Finset.sum_congr rfl; intro c _
      simp only [Matrix.mul_apply, op3, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a']
      · rw [Finset.sum_eq_single b']
        · apply Finset.sum_congr rfl; intro c' _; simp
        · intro y _ hy; apply Finset.sum_eq_zero; intro c' _; simp [hy]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      · intro x _ hx; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro c' _; simp [hx]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    have hR2 : ∑ c : Fin (n + 1), (op3 n B * M) (a, b, c) (a', b', c) =
        ∑ c : Fin (n + 1), ∑ c' : Fin (n + 1), M (a, b, c) (a', b', c') * B c' c := by
      have h1 : ∑ c : Fin (n + 1), (op3 n B * M) (a, b, c) (a', b', c) =
          ∑ c : Fin (n + 1), ∑ c' : Fin (n + 1), B c c' * M (a, b, c') (a', b', c) := by
        apply Finset.sum_congr rfl; intro c _
        simp only [Matrix.mul_apply, op3, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · apply Finset.sum_congr rfl; intro c' _; simp
          · intro y _ hy; apply Finset.sum_eq_zero; intro c' _; simp [Ne.symm hy]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
        · intro x _ hx; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro c' _; simp [Ne.symm hx]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro c' _; ring
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Finset.sum_add_distrib, hL1, hR1, hL2, hR2] at hsum
    exact add_right_cancel hsum
  rw [IsSU2Invariant2_iff_pmz]
  exact ⟨htr_comm _ _ hp, htr_comm _ _ hm, htr_comm _ _ hz⟩

/-- If a 3-site matrix `M` commutes with `S3p n`, `S3m n`, `S3z n`, then `tr1 n M` is `SU(2)`-invariant on 2 sites! -/
lemma tr1_su2_invariant (n : ℕ) (M : Matrix (Site3 n) (Site3 n) ℂ)
    (hp : M * S3p n = S3p n * M) (hm : M * S3m n = S3m n * M) (hz : M * S3z n = S3z n * M) :
    IsSU2Invariant2 n (tr1 n M) := by
  -- `tr1 n M = swapOp n * tr3 n (reverse3 n * M * reverse3 n) * swapOp n`, and `reverse3` commutes with `S3p, S3m, S3z`!
  have hrev_S3m : reverse3 n * S3m n = S3m n * reverse3 n := by
    have h := congrArg Matrix.conjTranspose (reverse3_mul_S3p n)
    rw [conjTranspose_mul, conjTranspose_mul, S3p_conjTranspose, reverse3_conjTranspose] at h
    exact h.symm
  let M' := reverse3 n * M * reverse3 n
  have hM'_p : M' * S3p n = S3p n * M' := by
    dsimp only [M']
    calc reverse3 n * M * reverse3 n * S3p n = reverse3 n * M * (S3p n * reverse3 n) := by rw [Matrix.mul_assoc, reverse3_mul_S3p]
      _ = reverse3 n * (M * S3p n) * reverse3 n := by simp only [Matrix.mul_assoc]
      _ = reverse3 n * (S3p n * M) * reverse3 n := by rw [hp]
      _ = S3p n * (reverse3 n * M * reverse3 n) := by simp only [← Matrix.mul_assoc, reverse3_mul_S3p]
  have hM'_m : M' * S3m n = S3m n * M' := by
    dsimp only [M']
    calc reverse3 n * M * reverse3 n * S3m n = reverse3 n * M * (S3m n * reverse3 n) := by rw [Matrix.mul_assoc, hrev_S3m]
      _ = reverse3 n * (M * S3m n) * reverse3 n := by simp only [Matrix.mul_assoc]
      _ = reverse3 n * (S3m n * M) * reverse3 n := by rw [hm]
      _ = S3m n * (reverse3 n * M * reverse3 n) := by simp only [← Matrix.mul_assoc, hrev_S3m]
  have hM'_z : M' * S3z n = S3z n * M' := by
    dsimp only [M']
    calc reverse3 n * M * reverse3 n * S3z n = reverse3 n * M * (S3z n * reverse3 n) := by rw [Matrix.mul_assoc, reverse3_mul_S3z]
      _ = reverse3 n * (M * S3z n) * reverse3 n := by simp only [Matrix.mul_assoc]
      _ = reverse3 n * (S3z n * M) * reverse3 n := by rw [hz]
      _ = S3z n * (reverse3 n * M * reverse3 n) := by simp only [← Matrix.mul_assoc, reverse3_mul_S3z]
  have htr3_inv := tr3_su2_invariant n M' hM'_p hM'_m hM'_z
  have htr1_eq : tr1 n M = swapOp n * tr3 n M' * swapOp n := by
    have hconj : ∀ a b c a' b' c', M' (a, b, c) (a', b', c') = M (c, b, a) (c', b', a') := by
      intro a b c a' b' c'
      dsimp only [M']
      rw [mul_reverse3_apply, reverse3_mul_apply]
    ext ⟨b, c⟩ ⟨b', c'⟩
    simp only [tr1, tr3, Matrix.mul_apply, swapOp, Matrix.of_apply]
    rw [Finset.sum_eq_single (c', b')]
    · rw [Finset.sum_eq_single (c, b)]
      · simp only [and_self, ↓reduceIte, one_mul, mul_one]; apply Finset.sum_congr rfl; intro a _
        exact (hconj c b a c' b' a).symm
      · intro ⟨x, y⟩ _ hne; by_cases h1 : b = y <;> by_cases h2 : c = x
        · exact absurd (Prod.ext h2.symm h1.symm) hne
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    · intro ⟨x, y⟩ _ hne; by_cases h1 : x = c' <;> by_cases h2 : y = b'
      · exact absurd (Prod.ext h1 h2) hne
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  -- Since `tr3 n M'` is `SU(2)`-invariant, it commutes with `swapOp n`, so `tr1 n M = tr3 n M'` is `SU(2)`-invariant!
  rcases su2_invariant2_spectral_decomp n (tr3 n M') htr3_inv with ⟨μ, hμ⟩
  have hsw : swapOp n * tr3 n M' * swapOp n = tr3 n M' := by
    rw [hμ, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.mul_smul, Matrix.smul_mul, sub_eq_zero.mp (comm_swapOp_pairProj n j),
        Matrix.mul_assoc, swapOp_sq, Matrix.mul_one]
  rw [htr1_eq, hsw]; exact htr3_inv

/-- If `tr3 n M` is `SU(2)`-invariant on 2 sites, then `tr13 n M` is a scalar multiple of `1`! -/
lemma tr13_scalar_of_su2_invariant (n : ℕ) (M : Matrix (Site3 n) (Site3 n) ℂ)
    (hp : M * S3p n = S3p n * M) (hm : M * S3m n = S3m n * M) (hz : M * S3z n = S3z n * M) :
    ∃ c : ℂ, tr13 n M = c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  have htr3 := tr3_su2_invariant n M hp hm hz
  have h13 : tr13 n M = tr2_1 n (tr3 n M) := by
    ext b b'; simp [tr13, tr2_1, tr3, Matrix.of_apply]
  rw [h13]
  have hcomm : ∀ (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      comm (tr3 n M) (kron B (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) B) = 0 → comm (tr2_1 n (tr3 n M)) B = 0 := by
    intro B hB
    have hBeq := sub_eq_zero.mp hB
    apply sub_eq_zero.mpr
    ext b b'
    have hsum : ∑ a : Fin (n + 1), (tr3 n M * (kron B (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) B)) (a, b) (a, b') =
        ∑ a : Fin (n + 1), ((kron B (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) B) * tr3 n M) (a, b) (a, b') := by
      apply Finset.sum_congr rfl; intro a _; exact congrFun (congrFun hBeq (a, b)) (a, b')
    have hL1 : ∑ a : Fin (n + 1), (tr3 n M * kron B (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) (a, b) (a, b') =
        ∑ a : Fin (n + 1), ∑ x : Fin (n + 1), tr3 n M (a, b) (x, b') * B x a := by
      apply Finset.sum_congr rfl; intro a _
      simp only [Matrix.mul_apply, kron, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_eq_single b']
      · simp
      · intro y _ hy; simp [hy]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    have hR1 : ∑ a : Fin (n + 1), (kron B (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * tr3 n M) (a, b) (a, b') =
        ∑ a : Fin (n + 1), ∑ x : Fin (n + 1), tr3 n M (a, b) (x, b') * B x a := by
      have h1 : ∑ a : Fin (n + 1), (kron B (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * tr3 n M) (a, b) (a, b') =
          ∑ a : Fin (n + 1), ∑ x : Fin (n + 1), B a x * tr3 n M (x, b) (a, b') := by
        apply Finset.sum_congr rfl; intro a _
        simp only [Matrix.mul_apply, kron, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_eq_single b]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro x _; ring
    have hL2 : ∑ a : Fin (n + 1), (tr3 n M * kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) B) (a, b) (a, b') = (tr2_1 n (tr3 n M) * B) b b' := by
      simp only [Matrix.mul_apply, tr2_1, kron, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
      have h1 : ∀ a : Fin (n + 1),
          (∑ x : Fin (n + 1), ∑ y : Fin (n + 1), tr3 n M (a, b) (x, y) * ((if x = a then 1 else 0) * B y b')) =
          ∑ y : Fin (n + 1), tr3 n M (a, b) (a, y) * B y b' := by
        intro a; rw [Finset.sum_eq_single a]
        · apply Finset.sum_congr rfl; intro y _; simp
        · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [hx]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      simp_rw [h1]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_mul]
    have hR2 : ∑ a : Fin (n + 1), (kron (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) B * tr3 n M) (a, b) (a, b') = (B * tr2_1 n (tr3 n M)) b b' := by
      simp only [Matrix.mul_apply, tr2_1, kron, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
      have h1 : ∀ a : Fin (n + 1),
          (∑ x : Fin (n + 1), ∑ y : Fin (n + 1), ((if a = x then 1 else 0) * B b y) * tr3 n M (x, y) (a, b')) =
          ∑ y : Fin (n + 1), B b y * tr3 n M (a, y) (a, b') := by
        intro a; rw [Finset.sum_eq_single a]
        · apply Finset.sum_congr rfl; intro y _; simp
        · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [Ne.symm hx]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      simp_rw [h1]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _; rw [Finset.mul_sum]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Finset.sum_add_distrib, hL1, hR1, hL2, hR2] at hsum
    exact add_left_cancel hsum
  have hpmz := (IsSU2Invariant2_iff_pmz n (tr3 n M)).mp htr3
  exact su2_commutant_scalar n (tr2_1 n (tr3 n M))
    (hcomm (SpMat n) (by simpa [S2p] using hpmz.1))
    (hcomm (SmMat n) (by simpa [S2m] using hpmz.2.1))
    (hcomm (SzMat n) (by simpa [S2z] using hpmz.2.2))

/-- **Concrete Appendix B C03 Converse (lines 533)**:
For ANY `SU(2)`-invariant two-site Hamiltonian `h = ∑ j, (lam j : ℂ) • pairProj n j`,
if `reshetikhinD (embed12 n h) (embed23 n h) = embed12 n X + embed23 n Z` for ANY two-site
operators `X, Z`, then `PhysicalRC n h` holds (`∃ E, D = embed23 n E - embed12 n E`)! -/
theorem reshetikhinD_split_implies_physicalRC (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (X Z : Matrix (Site2 n) (Site2 n) ℂ)
    (hsplit : reshetikhinD
        (embed12 n (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j))
        (embed23 n (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j)) =
      embed12 n X + embed23 n Z) :
    PhysicalRC n (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j) := by
  set h := ∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j
  set D := reshetikhinD (embed12 n h) (embed23 n h)
  have hh_swap : comm (swapOp n) h = 0 := by
    apply sub_eq_zero.mpr; dsimp only [h]; rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.mul_smul, Matrix.smul_mul, sub_eq_zero.mp (comm_swapOp_pairProj n j)]
  have hP_inv : ∀ j : Fin (n + 1), IsSU2Invariant2 n (pairProj n j) := by
    intro j; rw [IsSU2Invariant2_iff_pmz]
    refine ⟨?_, comm_pairProj_S2m n j, ?_⟩
    · have hC := sub_eq_zero.mp (comm_casimir2_S2p n)
      have hlin : ∀ (a c : ℂ), (a • (casimir2 n - c • (1 : Matrix (Site2 n) (Site2 n) ℂ))) * S2p n =
          S2p n * (a • (casimir2 n - c • (1 : Matrix (Site2 n) (Site2 n) ℂ))) := by
        intro a c; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, hC]
      have hprod : ∀ (L : List (Matrix (Site2 n) (Site2 n) ℂ)),
          (∀ A ∈ L, A * S2p n = S2p n * A) → L.prod * S2p n = S2p n * L.prod := by
        intro L hL; induction L with
        | nil => simp
        | cons A rest ih =>
          rw [List.prod_cons, Matrix.mul_assoc, ih (fun X hX => hL X (List.mem_cons_of_mem A hX)),
              ← Matrix.mul_assoc, hL A List.mem_cons_self, Matrix.mul_assoc]
      apply sub_eq_zero.mpr; unfold pairProj; apply hprod; intro X hX; rw [List.mem_map] at hX
      rcases hX with ⟨k, _, rfl⟩; exact hlin _ _
    · have hC := sub_eq_zero.mp (comm_casimir2_S2z n)
      have hlin : ∀ (a c : ℂ), (a • (casimir2 n - c • (1 : Matrix (Site2 n) (Site2 n) ℂ))) * S2z n =
          S2z n * (a • (casimir2 n - c • (1 : Matrix (Site2 n) (Site2 n) ℂ))) := by
        intro a c; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, hC]
      have hprod : ∀ (L : List (Matrix (Site2 n) (Site2 n) ℂ)),
          (∀ A ∈ L, A * S2z n = S2z n * A) → L.prod * S2z n = S2z n * L.prod := by
        intro L hL; induction L with
        | nil => simp
        | cons A rest ih =>
          rw [List.prod_cons, Matrix.mul_assoc, ih (fun X hX => hL X (List.mem_cons_of_mem A hX)),
              ← Matrix.mul_assoc, hL A List.mem_cons_self, Matrix.mul_assoc]
      apply sub_eq_zero.mpr; unfold pairProj; apply hprod; intro X hX; rw [List.mem_map] at hX
      rcases hX with ⟨k, _, rfl⟩; exact hlin _ _
  have hh_inv : IsSU2Invariant2 n h := by
    dsimp only [h]; refine ⟨?_, ?_, ?_⟩
    · simp only [comm, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro j _; rw [← smul_sub]; exact smul_eq_zero_of_right _ (hP_inv j).1
    · simp only [comm, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro j _; rw [← smul_sub]; exact smul_eq_zero_of_right _ (hP_inv j).2.1
    · simp only [comm, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro j _; rw [← smul_sub]; exact smul_eq_zero_of_right _ (hP_inv j).2.2
  have hrev_S3m : reverse3 n * S3m n = S3m n * reverse3 n := by
    have h1 := congrArg Matrix.conjTranspose (reverse3_mul_S3p n)
    rw [conjTranspose_mul, conjTranspose_mul, S3p_conjTranspose, reverse3_conjTranspose] at h1; exact h1.symm
  have hD_comm : ∀ (S3 : Matrix (Site3 n) (Site3 n) ℂ) (S2 : Matrix (Site2 n) (Site2 n) ℂ) (S1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      S3 = embed12 n S2 + op3 n S1 → comm h S2 = 0 → reverse3 n * S3 = S3 * reverse3 n → D * S3 = S3 * D := by
    intro S3 S2 S1 hS3 hS2 hrevS3
    have h12 : embed12 n h * S3 = S3 * embed12 n h := by
      rw [hS3, Matrix.mul_add, Matrix.add_mul, ← embed12_mul, ← embed12_mul, sub_eq_zero.mp hS2, embed12_comm_op3]
    have h23 : embed23 n h * S3 = S3 * embed23 n h := by
      rw [← reverse3_mul_embed12_mul_reverse3 n h hh_swap]
      calc reverse3 n * embed12 n h * reverse3 n * S3
          = reverse3 n * embed12 n h * (S3 * reverse3 n) := by rw [Matrix.mul_assoc, hrevS3]
        _ = reverse3 n * (embed12 n h * S3) * reverse3 n := by simp only [Matrix.mul_assoc]
        _ = reverse3 n * (S3 * embed12 n h) * reverse3 n := by rw [h12]
        _ = S3 * (reverse3 n * embed12 n h * reverse3 n) := by simp only [← Matrix.mul_assoc, hrevS3]
    have hsub_c : ∀ A B, A * S3 = S3 * A → B * S3 = S3 * B → (A - B) * S3 = S3 * (A - B) := fun A B hA hB => by
      rw [Matrix.sub_mul, Matrix.mul_sub, hA, hB]
    have hadd_c : ∀ A B, A * S3 = S3 * A → B * S3 = S3 * B → (A + B) * S3 = S3 * (A + B) := fun A B hA hB => by
      rw [Matrix.add_mul, Matrix.mul_add, hA, hB]
    have hmul_c : ∀ A B, A * S3 = S3 * A → B * S3 = S3 * B → (A * B) * S3 = S3 * (A * B) := fun A B hA hB => by
      rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
    dsimp only [D, reshetikhinD, comm]
    exact hsub_c _ _ (hmul_c _ _ (hsub_c _ _ (hmul_c _ _ h12 h23) (hmul_c _ _ h23 h12)) (hadd_c _ _ h12 h23))
      (hmul_c _ _ (hadd_c _ _ h12 h23) (hsub_c _ _ (hmul_c _ _ h12 h23) (hmul_c _ _ h23 h12)))
  have hpmz := (IsSU2Invariant2_iff_pmz n h).mp hh_inv
  have hDp := hD_comm (S3p n) (S2p n) (SpMat n) rfl hpmz.1 (reverse3_mul_S3p n)
  have hDm := hD_comm (S3m n) (S2m n) (SmMat n) rfl hpmz.2.1 hrev_S3m
  have hDz := hD_comm (S3z n) (S2z n) (SzMat n) rfl hpmz.2.2 (reverse3_mul_S3z n)
  -- Partial traces `X̃ = (1/(n+1)) tr3 D` and `Z̃ = (1/(n+1)) tr1 D` are `SU(2)`-invariant!
  have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  let X' := (((n + 1 : ℕ) : ℂ)⁻¹) • tr3 n D
  let Z' := (((n + 1 : ℕ) : ℂ)⁻¹) • tr1 n D
  rcases tr13_scalar_of_su2_invariant n D hDp hDm hDz with ⟨c, hc⟩
  have htr13_eq : tr2_1 n X + tr2_2 n Z = ((((n + 1 : ℕ) : ℂ)⁻¹) * c) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    have h1 := tr13_embed12_add_embed23 n X Z
    rw [← hsplit] at h1
    change tr13 n D = _ at h1
    rw [hc] at h1
    have h2 := congrArg ((((n + 1 : ℕ) : ℂ)⁻¹) • ·) h1
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hn1_ne, one_smul] at h2
    exact h2.symm
  let c' : ℂ := ((n + 1 : ℕ) : ℂ)⁻¹ * (((n + 1 : ℕ) : ℂ)⁻¹ * c)
  have hD_sym : D = embed12 n (X' - c' • (1 : Matrix (Site2 n) (Site2 n) ℂ)) + embed23 n Z' := by
    have hX' : X' = X + (((n + 1 : ℕ) : ℂ)⁻¹) • kron 1 (tr2_2 n Z) := by
      dsimp only [X']
      have htr3_D : tr3 n D = tr3 n (embed12 n X) + tr3 n (embed23 n Z) := by
        rw [hsplit]; ext ⟨a, b⟩ ⟨a', b'⟩; simp [tr3, Matrix.of_apply, Finset.sum_add_distrib]
      rw [htr3_D, tr3_embed12, tr3_embed23, smul_add, smul_smul, inv_mul_cancel₀ hn1_ne, one_smul]
    have hZ' : Z' = Z + (((n + 1 : ℕ) : ℂ)⁻¹) • kron (tr2_1 n X) 1 := by
      dsimp only [Z']
      have htr1_D : tr1 n D = tr1 n (embed12 n X) + tr1 n (embed23 n Z) := by
        rw [hsplit]; ext ⟨b, c⟩ ⟨b', c'⟩; simp [tr1, Matrix.of_apply, Finset.sum_add_distrib]
      rw [htr1_D, tr1_embed12, tr1_embed23, smul_add, smul_smul, inv_mul_cancel₀ hn1_ne, one_smul, add_comm]
    rw [hX', hZ', hsplit]
    ext ⟨a, b, c0⟩ ⟨a', b', c0'⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, embed12, embed23, kron,
      Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
    by_cases ha : a = a' <;> by_cases hc0 : c0 = c0'
    · subst ha; subst hc0
      have hbb := congrFun (congrFun htr13_eq b) b'
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hbb
      simp only [↓reduceIte, one_mul, mul_one, c']
      by_cases hb : b = b'
      · subst hb; simp only [↓reduceIte, mul_one] at hbb ⊢; linear_combination -(((n + 1 : ℕ) : ℂ)⁻¹) * hbb
      · simp only [hb, ↓reduceIte, mul_zero, Prod.mk.injEq, and_false, and_true] at hbb ⊢
        linear_combination -(((n + 1 : ℕ) : ℂ)⁻¹) * hbb
    · simp [ha, hc0]
    · simp [ha, hc0]
    · simp [ha, hc0]
  -- Both `X' - c' • 1` and `Z'` are `SU(2)`-invariant, hence commute with `swapOp n`!
  have hX'_swap : comm (swapOp n) (X' - c' • (1 : Matrix (Site2 n) (Site2 n) ℂ)) = 0 := by
    rcases su2_invariant2_spectral_decomp n (tr3 n D) (tr3_su2_invariant n D hDp hDm hDz) with ⟨μ, hμ⟩
    have hsw : comm (swapOp n) (tr3 n D) = 0 := by
      apply sub_eq_zero.mpr; rw [hμ, Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [Matrix.mul_smul, Matrix.smul_mul, sub_eq_zero.mp (comm_swapOp_pairProj n j)]
    apply sub_eq_zero.mpr; dsimp only [X']
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      sub_eq_zero.mp hsw]
  have hZ'_swap : comm (swapOp n) Z' = 0 := by
    rcases su2_invariant2_spectral_decomp n (tr1 n D) (tr1_su2_invariant n D hDp hDm hDz) with ⟨μ, hμ⟩
    have hsw : comm (swapOp n) (tr1 n D) = 0 := by
      apply sub_eq_zero.mpr; rw [hμ, Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [Matrix.mul_smul, Matrix.smul_mul, sub_eq_zero.mp (comm_swapOp_pairProj n j)]
    apply sub_eq_zero.mpr; dsimp only [Z']
    simp only [Matrix.mul_smul, Matrix.smul_mul, sub_eq_zero.mp hsw]
  -- Apply `reversal_odd_to_rc` with `rev(M) = reverse3 n * M * reverse3 n`!
  let rev : Matrix (Site3 n) (Site3 n) ℂ →ₗ[ℂ] Matrix (Site3 n) (Site3 n) ℂ :=
    { toFun := fun M => reverse3 n * M * reverse3 n
      map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r A => by change reverse3 n * (r • A) * reverse3 n = r • (reverse3 n * A * reverse3 n); rw [Matrix.mul_smul, Matrix.smul_mul] }
  have hrevD : rev D = -D := by
    dsimp only [rev, D, reshetikhinD, comm]
    have hR2 := reverse3_sq n
    have h12 : reverse3 n * embed12 n h * reverse3 n = embed23 n h := reverse3_mul_embed12_mul_reverse3 n h hh_swap
    have h23 : reverse3 n * embed23 n h * reverse3 n = embed12 n h := by
      rw [← h12]; calc reverse3 n * (reverse3 n * embed12 n h * reverse3 n) * reverse3 n
          = (reverse3 n * reverse3 n) * embed12 n h * (reverse3 n * reverse3 n) := by simp only [Matrix.mul_assoc]
        _ = embed12 n h := by rw [hR2, Matrix.one_mul, Matrix.mul_one]
    have hmulR : ∀ A B, reverse3 n * (A * B) * reverse3 n = (reverse3 n * A * reverse3 n) * (reverse3 n * B * reverse3 n) := by
      intro A B
      calc reverse3 n * (A * B) * reverse3 n
          = reverse3 n * A * (reverse3 n * reverse3 n) * B * reverse3 n := by
              rw [hR2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (reverse3 n * A * reverse3 n) * (reverse3 n * B * reverse3 n) := by
              simp only [Matrix.mul_assoc]
    have hsimp :
        reverse3 n *
          ((embed12 n h * embed23 n h - embed23 n h * embed12 n h) * (embed12 n h + embed23 n h) -
           (embed12 n h + embed23 n h) * (embed12 n h * embed23 n h - embed23 n h * embed12 n h)) *
        reverse3 n =
        (embed23 n h * embed12 n h - embed12 n h * embed23 n h) * (embed23 n h + embed12 n h) -
        (embed23 n h + embed12 n h) * (embed23 n h * embed12 n h - embed12 n h * embed23 n h) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, hmulR, h12, h23]
    exact hsimp.trans (by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, neg_sub, neg_add, sub_neg_eq_add]
      abel)
  have hrevX : rev (embed12 n (X' - c' • 1)) = embed23 n (X' - c' • 1) :=
    reverse3_mul_embed12_mul_reverse3 n _ hX'_swap
  have hrevZ : rev (embed23 n Z') = embed12 n Z' := by
    have h1 := reverse3_mul_embed12_mul_reverse3 n Z' hZ'_swap
    dsimp only [rev]; rw [← h1]
    calc reverse3 n * (reverse3 n * embed12 n Z' * reverse3 n) * reverse3 n
        = (reverse3 n * reverse3 n) * embed12 n Z' * (reverse3 n * reverse3 n) := by simp only [Matrix.mul_assoc]
      _ = embed12 n Z' := by rw [reverse3_sq n, Matrix.one_mul, Matrix.mul_one]
  have hrc_eq := reversal_odd_to_rc D (embed12 n (X' - c' • 1)) (embed23 n (X' - c' • 1))
    (embed12 n Z') (embed23 n Z') rev hD_sym hrevD hrevX hrevZ
  refine ⟨(1 / 2 : ℂ) • (Z' - (X' - c' • 1)), ?_⟩
  have hemb_lin : ∀ (A B : Matrix (Site2 n) (Site2 n) ℂ),
      embed12 n ((1 / 2 : ℂ) • (A - B)) = (1 / 2 : ℂ) • (embed12 n A - embed12 n B) ∧
      embed23 n ((1 / 2 : ℂ) • (A - B)) = (1 / 2 : ℂ) • (embed23 n A - embed23 n B) := by
    intro A B; constructor
    · ext ⟨a, b, c0⟩ ⟨a', b', c0'⟩; by_cases hc0 : c0 = c0' <;> simp [embed12, hc0]
    · ext ⟨a, b, c0⟩ ⟨a', b', c0'⟩; by_cases ha : a = a' <;> simp [embed23, ha]
  rw [(hemb_lin _ _).1, (hemb_lin _ _).2]
  exact hrc_eq


/-! ### 4. Concrete Nonvanishing of `[h₁₂, h₂₃]` & `ringJ3 n N h`, and Unconditional Ring Classification -/

/-- For EVERY `n ≥ 1` and EVERY nonconstant real `SU(2)`-invariant `h = ∑ j, lam j • pairProj n j`,
the three-site density `[h₁₂, h₂₃] = comm (embed12 n h) (embed23 n h)` is NONZERO!
Proved directly on `V_S^{\otimes 3}` using `F_phys_eq_recouplingF`, `recouplingF_first_row_ne_zero`,
and `recouplingF_last_diag`. -/
theorem comm_embed12_embed23_ne_zero (n : ℕ) (hn : 1 ≤ n) (lam : Fin (n + 1) → ℝ)
    (hnc : NonconstantSpec lam) :
    comm (embed12 n (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j))
         (embed23 n (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j)) ≠ 0 := by
  intro hzero
  let a : Fin (n + 1) → ℝ := toDeficit lam
  -- Since `lam` is nonconstant, `∃ d : ℕ, d ≤ n ∧ a ⟨d, _⟩ ≠ a 0`. Pick the minimal such `d`!
  have hex : ∃ d : ℕ, ∃ hd : d ≤ n, a ⟨d, by omega⟩ ≠ a 0 := by
    rcases hnc with ⟨j₁, j₂, hne⟩
    by_cases h1 : lam j₁ = lam ⟨n, by omega⟩
    · refine ⟨n - j₂.val, by omega, ?_⟩
      dsimp only [a, toDeficit]
      have heq1 : (⟨n - (n - j₂.val), by omega⟩ : Fin (n + 1)) = j₂ := Fin.ext (by dsimp; omega)
      have heq0 : (⟨n - (0 : Fin (n + 1)).val, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := rfl
      rw [heq1, heq0]; intro h; exact hne (h1.trans h.symm)
    · refine ⟨n - j₁.val, by omega, ?_⟩
      dsimp only [a, toDeficit]
      have heq1 : (⟨n - (n - j₁.val), by omega⟩ : Fin (n + 1)) = j₁ := Fin.ext (by dsimp; omega)
      have heq0 : (⟨n - (0 : Fin (n + 1)).val, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := rfl
      rw [heq1, heq0]; exact h1
  let d := Nat.find hex
  have hd_spec : ∃ hd : d ≤ n, a ⟨d, by omega⟩ ≠ a 0 := Nat.find_spec hex
  rcases hd_spec with ⟨hd, had_ne⟩
  have hd_pos : 1 ≤ d := by
    by_contra h0; push_neg at h0
    have hd0 : d = 0 := by omega
    apply had_ne; congr 1; exact Fin.ext hd0
  have hprev : ∀ i : Fin (d + 1), i.val < d → a ⟨i.val, by omega⟩ = a 0 := by
    intro i hi
    by_contra hne
    exact Nat.find_min hex hi ⟨by omega, hne⟩
  -- Project `comm (embed12 h) (embed23 h) = 0` onto `H_{n, d}` using `ThreeSiteIdent`!
  have h12 := embed12_spectral_mulVec_e3L n d hd a
  have h23 := embed23_spectral_mulVec_e3L n d hd a
  have hrewrite : (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j) =
      ∑ j : Fin (n + 1), (a ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j := by
    apply Finset.sum_congr rfl; intro j _
    congr 1; dsimp only [a, toDeficit]; congr 2; exact Fin.ext (by dsimp; omega)
  rw [hrewrite] at hzero
  set A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := diagonal (fun i : Fin (d + 1) => a ⟨i.val, by omega⟩)
  set F : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of (recouplingF n d)
  set B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := F * A * F
  have h12_sum : ∀ i : Fin (d + 1),
      embed12 n (∑ j : Fin (n + 1), (a ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j) *ᵥ e3L n d i.val =
      ∑ k : Fin (d + 1), ((A k i : ℝ) : ℂ) • e3L n d k.val := by
    intro i; rw [Finset.sum_eq_single i]
    · simp only [A, diagonal_apply_eq]; exact h12 i
    · intro k _ hk; simp [A, hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hAB_eq : A * B = B * A := by
    have hAB := block_mat_mul hd _ _ A B h12_sum h23
    have hBA := block_mat_mul hd _ _ B A h23 h12_sum
    have hsub : ∀ i : Fin (d + 1),
        (comm (embed12 n (∑ j : Fin (n + 1), (a ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j))
              (embed23 n (∑ j : Fin (n + 1), (a ⟨n - j.val, by omega⟩ : ℂ) • pairProj n j))) *ᵥ e3L n d i.val =
        ∑ k : Fin (d + 1), (((A * B - B * A) k i : ℝ) : ℂ) • e3L n d k.val := by
      intro i; unfold comm; rw [sub_mulVec, hAB i, hBA i, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; rw [← sub_smul]; simp
    apply sub_eq_zero.mp
    exact block_mat_eq_of_mulVec hd (A * B - B * A) 0 (fun i => by rw [← hsub i, hzero, zero_mulVec]; simp)
  -- Evaluate the `(0, d)` entry of `A * B = B * A`:
  let i0 : Fin (d + 1) := ⟨0, by omega⟩
  let id : Fin (d + 1) := ⟨d, by omega⟩
  have h0d := congrFun (congrFun hAB_eq i0) id
  dsimp only [A] at h0d
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h0d
  -- Compute `B i0 id = (a_d - a_0) * F i0 id * F id id`!
  have hB0d : B i0 id = (a ⟨d, by omega⟩ - a 0) * F i0 id * F id id := by
    have hA_split : A = a 0 • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) +
        (a ⟨d, by omega⟩ - a 0) • Matrix.of (fun r s : Fin (d + 1) => if r = id ∧ s = id then (1 : ℝ) else 0) := by
      ext r s
      simp only [A, Matrix.add_apply, Matrix.smul_apply, diagonal_apply, Matrix.one_apply,
        Matrix.of_apply, smul_eq_mul]
      by_cases hrs : r = s
      · subst hrs; simp only [↓reduceIte, mul_one, and_self]
        by_cases hrd : r = id
        · subst hrd; simp only [↓reduceIte, mul_one]; ring
        · simp only [hrd, ↓reduceIte, mul_zero, add_zero]
          exact hprev r (by have := r.isLt; have : r.val ≠ d := fun h => hrd (Fin.ext h); omega)
      · have hnot : ¬(r = id ∧ s = id) := fun ⟨h1, h2⟩ => hrs (h1.trans h2.symm)
        simp [hrs, hnot]
    have hF2 : F * F = 1 := by dsimp only [F]; rw [← F_phys_eq_recouplingF n d hd]; exact F_phys_sq n d hd
    have hB_split : B = a 0 • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) +
        (a ⟨d, by omega⟩ - a 0) • (F * Matrix.of (fun r s : Fin (d + 1) => if r = id ∧ s = id then (1 : ℝ) else 0) * F) := by
      dsimp only [B]; rw [hA_split]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hF2]
    rw [hB_split]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hne0d : i0 ≠ id := fun h => by have := congrArg Fin.val h; dsimp [i0, id] at this; omega
    rw [if_neg hne0d, mul_zero, zero_add, Matrix.mul_apply]
    rw [Finset.sum_eq_single id]
    · rw [Matrix.mul_apply, Finset.sum_eq_single id]
      · simp only [Matrix.of_apply, and_self, ↓reduceIte, mul_one]; ring
      · intro k _ hk; simp [Matrix.of_apply, hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro k _ hk; rw [Matrix.mul_apply]
      have h0 : ∑ m : Fin (d + 1), F i0 m * Matrix.of (fun r s : Fin (d + 1) => if r = id ∧ s = id then (1 : ℝ) else 0) m k = 0 := by
        apply Finset.sum_eq_zero; intro m _; simp [Matrix.of_apply, hk]
      rw [h0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hmul0 : (a 0 - a ⟨d, by omega⟩) * B i0 id = 0 := by
    have hi0 : (⟨i0.val, by omega⟩ : Fin (n + 1)) = 0 := rfl
    have hid : (⟨id.val, by omega⟩ : Fin (n + 1)) = ⟨d, by omega⟩ := rfl
    rw [hi0, hid] at h0d; linarith
  rw [hB0d] at hmul0
  have hF0d_ne : F i0 id ≠ 0 := recouplingF_first_row_ne_zero n d hd id
  have hFdd_ne : F id id ≠ 0 := by
    dsimp only [F, Matrix.of_apply, id]
    rw [recouplingF_last_diag n d hd]
    have hpow : (-1 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hpow (factR_ne_zero _)) (factR_ne_zero _))
      (mul_ne_zero (factR_ne_zero _) (factR_ne_zero _))
  have hdiff_ne : a 0 - a ⟨d, by omega⟩ ≠ 0 := sub_ne_zero.mpr had_ne.symm
  have hdiff_ne' : a ⟨d, by omega⟩ - a 0 ≠ 0 := sub_ne_zero.mpr had_ne
  have hprod_ne : (a 0 - a ⟨d, by omega⟩) * ((a ⟨d, by omega⟩ - a 0) * F i0 id * F id id) ≠ 0 :=
    mul_ne_zero hdiff_ne (mul_ne_zero (mul_ne_zero hdiff_ne' hF0d_ne) hFdd_ne)
  exact hprod_ne hmul0

/-- **Unconditional Concrete Periodic-Ring Nonvanishing of `J₃` (`ringJ3 n N h ≠ 0`)**:
For EVERY `n ≥ 1`, EVERY periodic ring `N ≥ 6`, and EVERY nonconstant real `SU(2)`-invariant
two-site Hamiltonian `h = ∑ j, lam j • pairProj n j`, `ringJ3 n N h ≠ 0`! -/
theorem ringJ3_ne_zero (n N : ℕ) [NeZero N] (hn : 1 ≤ n) (hN : 6 ≤ N)
    (lam : Fin (n + 1) → ℝ) (hnc : NonconstantSpec lam) :
    ringJ3 n N (∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j) ≠ 0 := by
  set h := ∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j
  set C := comm (embed12 n h) (embed23 n h)
  have hC_ne : C ≠ 0 := comm_embed12_embed23_ne_zero n hn lam hnc
  -- Step 1: Subtract a scalar from `h` so `h₀ = h - c • 1` has `tr2_1 h₀ = 0` and `tr2_2 h₀ = 0`!
  have hP_inv : ∀ j : Fin (n + 1), IsSU2Invariant2 n (pairProj n j) := by
    intro j; rw [IsSU2Invariant2_iff_pmz]
    refine ⟨?_, comm_pairProj_S2m n j, ?_⟩
    · have hC0 := sub_eq_zero.mp (comm_casimir2_S2p n)
      have hlin : ∀ (a c : ℂ), (a • (casimir2 n - c • (1 : Matrix (Site2 n) (Site2 n) ℂ))) * S2p n =
          S2p n * (a • (casimir2 n - c • (1 : Matrix (Site2 n) (Site2 n) ℂ))) := by
        intro a c; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, hC0]
      have hprod : ∀ (L : List (Matrix (Site2 n) (Site2 n) ℂ)),
          (∀ A ∈ L, A * S2p n = S2p n * A) → L.prod * S2p n = S2p n * L.prod := by
        intro L hL; induction L with
        | nil => simp
        | cons A rest ih =>
          rw [List.prod_cons, Matrix.mul_assoc, ih (fun X hX => hL X (List.mem_cons_of_mem A hX)),
              ← Matrix.mul_assoc, hL A List.mem_cons_self, Matrix.mul_assoc]
      apply sub_eq_zero.mpr; unfold pairProj; apply hprod; intro X hX; rw [List.mem_map] at hX
      rcases hX with ⟨k, _, rfl⟩; exact hlin _ _
    · have hC0 := sub_eq_zero.mp (comm_casimir2_S2z n)
      have hlin : ∀ (a c : ℂ), (a • (casimir2 n - c • (1 : Matrix (Site2 n) (Site2 n) ℂ))) * S2z n =
          S2z n * (a • (casimir2 n - c • (1 : Matrix (Site2 n) (Site2 n) ℂ))) := by
        intro a c; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, hC0]
      have hprod : ∀ (L : List (Matrix (Site2 n) (Site2 n) ℂ)),
          (∀ A ∈ L, A * S2z n = S2z n * A) → L.prod * S2z n = S2z n * L.prod := by
        intro L hL; induction L with
        | nil => simp
        | cons A rest ih =>
          rw [List.prod_cons, Matrix.mul_assoc, ih (fun X hX => hL X (List.mem_cons_of_mem A hX)),
              ← Matrix.mul_assoc, hL A List.mem_cons_self, Matrix.mul_assoc]
      apply sub_eq_zero.mpr; unfold pairProj; apply hprod; intro X hX; rw [List.mem_map] at hX
      rcases hX with ⟨k, _, rfl⟩; exact hlin _ _
  have hh_inv : IsSU2Invariant2 n h := by
    dsimp only [h]; refine ⟨?_, ?_, ?_⟩
    · simp only [comm, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro j _; rw [← smul_sub]; exact smul_eq_zero_of_right _ (hP_inv j).1
    · simp only [comm, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro j _; rw [← smul_sub]; exact smul_eq_zero_of_right _ (hP_inv j).2.1
    · simp only [comm, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro j _; rw [← smul_sub]; exact smul_eq_zero_of_right _ (hP_inv j).2.2
  -- Show `tr1 n C = 0` and `tr3 n C = 0`!
  -- Because `tr3 n (embed12 h * embed23 h - embed23 h * embed12 h) = h * kron 1 (tr2_2 h) - kron 1 (tr2_2 h) * h = 0`
  -- since `tr2_2 h` is a scalar multiple of `1`!!
  have htr2_2_scalar : ∃ c : ℂ, tr2_2 n h = c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    have htr13 := tr13_scalar_of_su2_invariant n (embed23 n h)
      (by
        have hh_swap : comm (swapOp n) h = 0 := by
          apply sub_eq_zero.mpr; dsimp only [h]; rw [Matrix.mul_sum, Matrix.sum_mul]
          apply Finset.sum_congr rfl; intro j _
          rw [Matrix.mul_smul, Matrix.smul_mul, sub_eq_zero.mp (comm_swapOp_pairProj n j)]
        have hpmz := (IsSU2Invariant2_iff_pmz n h).mp hh_inv
        have h12 : embed12 n h * S3p n = S3p n * embed12 n h := by
          rw [S3p, Matrix.mul_add, Matrix.add_mul, ← embed12_mul, ← embed12_mul, sub_eq_zero.mp hpmz.1, embed12_comm_op3]
        rw [← reverse3_mul_embed12_mul_reverse3 n h hh_swap]
        calc reverse3 n * embed12 n h * reverse3 n * S3p n
            = reverse3 n * embed12 n h * (S3p n * reverse3 n) := by rw [Matrix.mul_assoc, reverse3_mul_S3p]
          _ = reverse3 n * (embed12 n h * S3p n) * reverse3 n := by simp only [Matrix.mul_assoc]
          _ = reverse3 n * (S3p n * embed12 n h) * reverse3 n := by rw [h12]
          _ = S3p n * (reverse3 n * embed12 n h * reverse3 n) := by simp only [← Matrix.mul_assoc, reverse3_mul_S3p])
      (by
        have hh_swap : comm (swapOp n) h = 0 := by
          apply sub_eq_zero.mpr; dsimp only [h]; rw [Matrix.mul_sum, Matrix.sum_mul]
          apply Finset.sum_congr rfl; intro j _
          rw [Matrix.mul_smul, Matrix.smul_mul, sub_eq_zero.mp (comm_swapOp_pairProj n j)]
        have hpmz := (IsSU2Invariant2_iff_pmz n h).mp hh_inv
        have h12 : embed12 n h * S3m n = S3m n * embed12 n h := by
          rw [S3m, Matrix.mul_add, Matrix.add_mul, ← embed12_mul, ← embed12_mul, sub_eq_zero.mp hpmz.2.1, embed12_comm_op3]
        have hrev_S3m : reverse3 n * S3m n = S3m n * reverse3 n := by
          have h1 := congrArg Matrix.conjTranspose (reverse3_mul_S3p n)
          rw [conjTranspose_mul, conjTranspose_mul, S3p_conjTranspose, reverse3_conjTranspose] at h1; exact h1.symm
        rw [← reverse3_mul_embed12_mul_reverse3 n h hh_swap]
        calc reverse3 n * embed12 n h * reverse3 n * S3m n
            = reverse3 n * embed12 n h * (S3m n * reverse3 n) := by rw [Matrix.mul_assoc, hrev_S3m]
          _ = reverse3 n * (embed12 n h * S3m n) * reverse3 n := by simp only [Matrix.mul_assoc]
          _ = reverse3 n * (S3m n * embed12 n h) * reverse3 n := by rw [h12]
          _ = S3m n * (reverse3 n * embed12 n h * reverse3 n) := by simp only [← Matrix.mul_assoc, hrev_S3m])
      (by
        have hh_swap : comm (swapOp n) h = 0 := by
          apply sub_eq_zero.mpr; dsimp only [h]; rw [Matrix.mul_sum, Matrix.sum_mul]
          apply Finset.sum_congr rfl; intro j _
          rw [Matrix.mul_smul, Matrix.smul_mul, sub_eq_zero.mp (comm_swapOp_pairProj n j)]
        have hpmz := (IsSU2Invariant2_iff_pmz n h).mp hh_inv
        have h12 : embed12 n h * S3z n = S3z n * embed12 n h := by
          rw [S3z, Matrix.mul_add, Matrix.add_mul, ← embed12_mul, ← embed12_mul, sub_eq_zero.mp hpmz.2.2, embed12_comm_op3]
        rw [← reverse3_mul_embed12_mul_reverse3 n h hh_swap]
        calc reverse3 n * embed12 n h * reverse3 n * S3z n
            = reverse3 n * embed12 n h * (S3z n * reverse3 n) := by rw [Matrix.mul_assoc, reverse3_mul_S3z]
          _ = reverse3 n * (embed12 n h * S3z n) * reverse3 n := by simp only [Matrix.mul_assoc]
          _ = reverse3 n * (S3z n * embed12 n h) * reverse3 n := by rw [h12]
          _ = S3z n * (reverse3 n * embed12 n h * reverse3 n) := by simp only [← Matrix.mul_assoc, reverse3_mul_S3z])
    rcases htr13 with ⟨c, hc⟩
    have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine ⟨(((n + 1 : ℕ) : ℂ)⁻¹) * c, ?_⟩
    have h1 := tr13_embed12_add_embed23 n 0 h
    simp only [show embed12 n (0 : Matrix (Site2 n) (Site2 n) ℂ) = 0 by ext p q; simp [embed12],
      zero_add, show tr2_1 n (0 : Matrix (Site2 n) (Site2 n) ℂ) = 0 by ext p q; simp [tr2_1]] at h1
    rw [hc] at h1
    have h2 := congrArg ((((n + 1 : ℕ) : ℂ)⁻¹) • ·) h1
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hn1_ne, one_smul] at h2
    exact h2.symm
  have htr2_1_scalar : ∃ c : ℂ, tr2_1 n h = c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    have htr13 := tr13_scalar_of_su2_invariant n (embed12 n h)
      (by have hpmz := (IsSU2Invariant2_iff_pmz n h).mp hh_inv
          rw [S3p, Matrix.mul_add, Matrix.add_mul, ← embed12_mul, ← embed12_mul, sub_eq_zero.mp hpmz.1, embed12_comm_op3])
      (by have hpmz := (IsSU2Invariant2_iff_pmz n h).mp hh_inv
          rw [S3m, Matrix.mul_add, Matrix.add_mul, ← embed12_mul, ← embed12_mul, sub_eq_zero.mp hpmz.2.1, embed12_comm_op3])
      (by have hpmz := (IsSU2Invariant2_iff_pmz n h).mp hh_inv
          rw [S3z, Matrix.mul_add, Matrix.add_mul, ← embed12_mul, ← embed12_mul, sub_eq_zero.mp hpmz.2.2, embed12_comm_op3])
    rcases htr13 with ⟨c, hc⟩
    have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine ⟨(((n + 1 : ℕ) : ℂ)⁻¹) * c, ?_⟩
    have h1 := tr13_embed12_add_embed23 n h 0
    simp only [show embed23 n (0 : Matrix (Site2 n) (Site2 n) ℂ) = 0 by ext p q; simp [embed23],
      add_zero, show tr2_2 n (0 : Matrix (Site2 n) (Site2 n) ℂ) = 0 by ext p q; simp [tr2_2]] at h1
    rw [hc] at h1
    have h2 := congrArg ((((n + 1 : ℕ) : ℂ)⁻¹) • ·) h1
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hn1_ne, one_smul] at h2
    exact h2.symm
  have htr3_C : tr3 n C = 0 := by
    rcases htr2_2_scalar with ⟨c, hc⟩
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [tr3, C, comm, Matrix.sub_apply, Matrix.mul_apply, embed12, embed23, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.zero_apply]
    have h1 : ∑ x : Fin (n + 1), ∑ x₁ : Fin (n + 1), ∑ x₂ : Fin (n + 1), ∑ x₃ : Fin (n + 1),
        (if x = x₃ then h (a, b) (x₁, x₂) else 0) * (if x₁ = a' then h (x₂, x₃) (b', x) else 0) =
        c * h (a, b) (a', b') := by
      have hinner : ∀ x : Fin (n + 1),
          (∑ x₁ : Fin (n + 1), ∑ x₂ : Fin (n + 1), ∑ x₃ : Fin (n + 1),
            (if x = x₃ then h (a, b) (x₁, x₂) else 0) * (if x₁ = a' then h (x₂, x₃) (b', x) else 0)) =
          ∑ x₂ : Fin (n + 1), h (a, b) (a', x₂) * h (x₂, x) (b', x) := by
        intro x; rw [Finset.sum_eq_single a']
        · apply Finset.sum_congr rfl; intro x₂ _
          rw [Finset.sum_eq_single x]
          · simp
          · intro x₃ _ hx3; simp [Ne.symm hx3]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x₁ _ hx1; apply Finset.sum_eq_zero; intro x₂ _; apply Finset.sum_eq_zero; intro x₃ _; simp [hx1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hinner]; rw [Finset.sum_comm]
      have hcol : ∀ x₂ : Fin (n + 1), ∑ x : Fin (n + 1), h (a, b) (a', x₂) * h (x₂, x) (b', x) =
          h (a, b) (a', x₂) * (if x₂ = b' then c else 0) := by
        intro x₂; rw [← Finset.mul_sum]
        have htr := congrFun (congrFun hc x₂) b'
        simp only [tr2_2, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at htr
        rw [htr]
      simp_rw [hcol]; rw [Finset.sum_eq_single b']
      · simp [mul_comm]
      · intro x₂ _ hx2; simp [hx2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2 : ∑ x : Fin (n + 1), ∑ x₁ : Fin (n + 1), ∑ x₂ : Fin (n + 1), ∑ x₃ : Fin (n + 1),
        (if a = x₁ then h (b, x) (x₂, x₃) else 0) * (if x₃ = x then h (x₁, x₂) (a', b') else 0) =
        c * h (a, b) (a', b') := by
      have hinner : ∀ x : Fin (n + 1),
          (∑ x₁ : Fin (n + 1), ∑ x₂ : Fin (n + 1), ∑ x₃ : Fin (n + 1),
            (if a = x₁ then h (b, x) (x₂, x₃) else 0) * (if x₃ = x then h (x₁, x₂) (a', b') else 0)) =
          ∑ x₂ : Fin (n + 1), h (b, x) (x₂, x) * h (a, x₂) (a', b') := by
        intro x; rw [Finset.sum_eq_single a]
        · apply Finset.sum_congr rfl; intro x₂ _
          rw [Finset.sum_eq_single x]
          · simp
          · intro x₃ _ hx3; simp [hx3]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x₁ _ hx1; apply Finset.sum_eq_zero; intro x₂ _; apply Finset.sum_eq_zero; intro x₃ _; simp [Ne.symm hx1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hinner]; rw [Finset.sum_comm]
      have hcol : ∀ x₂ : Fin (n + 1), ∑ x : Fin (n + 1), h (b, x) (x₂, x) * h (a, x₂) (a', b') =
          (if b = x₂ then c else 0) * h (a, x₂) (a', b') := by
        intro x₂; rw [← Finset.sum_mul]
        have htr := congrFun (congrFun hc b) x₂
        simp only [tr2_2, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at htr
        rw [htr]
      simp_rw [hcol]; rw [Finset.sum_eq_single b]
      · simp
      · intro x₂ _ hx2; simp [Ne.symm hx2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Finset.sum_sub_distrib, h1, h2, sub_self]
  have htr1_C : tr1 n C = 0 := by
    rcases htr2_1_scalar with ⟨c, hc⟩
    ext ⟨b, c0⟩ ⟨b', c0'⟩
    simp only [tr1, C, comm, Matrix.sub_apply, Matrix.mul_apply, embed12, embed23, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.zero_apply]
    have h1 : ∑ x : Fin (n + 1), ∑ x₁ : Fin (n + 1), ∑ x₂ : Fin (n + 1), ∑ x₃ : Fin (n + 1),
        (if c0 = x₃ then h (x, b) (x₁, x₂) else 0) * (if x₁ = x then h (x₂, x₃) (b', c0') else 0) =
        c * h (b, c0) (b', c0') := by
      have hinner : ∀ x : Fin (n + 1),
          (∑ x₁ : Fin (n + 1), ∑ x₂ : Fin (n + 1), ∑ x₃ : Fin (n + 1),
            (if c0 = x₃ then h (x, b) (x₁, x₂) else 0) * (if x₁ = x then h (x₂, x₃) (b', c0') else 0)) =
          ∑ x₂ : Fin (n + 1), h (x, b) (x, x₂) * h (x₂, c0) (b', c0') := by
        intro x; rw [Finset.sum_eq_single x]
        · apply Finset.sum_congr rfl; intro x₂ _
          rw [Finset.sum_eq_single c0]
          · simp
          · intro x₃ _ hx3; simp [Ne.symm hx3]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x₁ _ hx1; apply Finset.sum_eq_zero; intro x₂ _; apply Finset.sum_eq_zero; intro x₃ _; simp [hx1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hinner]; rw [Finset.sum_comm]
      have hcol : ∀ x₂ : Fin (n + 1), ∑ x : Fin (n + 1), h (x, b) (x, x₂) * h (x₂, c0) (b', c0') =
          (if b = x₂ then c else 0) * h (x₂, c0) (b', c0') := by
        intro x₂; rw [← Finset.sum_mul]
        have htr := congrFun (congrFun hc b) x₂
        simp only [tr2_1, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at htr
        rw [htr]
      simp_rw [hcol]; rw [Finset.sum_eq_single b]
      · simp
      · intro x₂ _ hx2; simp [Ne.symm hx2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2 : ∑ x : Fin (n + 1), ∑ x₁ : Fin (n + 1), ∑ x₂ : Fin (n + 1), ∑ x₃ : Fin (n + 1),
        (if x = x₁ then h (b, c0) (x₂, x₃) else 0) * (if x₃ = c0' then h (x₁, x₂) (x, b') else 0) =
        c * h (b, c0) (b', c0') := by
      have hinner : ∀ x : Fin (n + 1),
          (∑ x₁ : Fin (n + 1), ∑ x₂ : Fin (n + 1), ∑ x₃ : Fin (n + 1),
            (if x = x₁ then h (b, c0) (x₂, x₃) else 0) * (if x₃ = c0' then h (x₁, x₂) (x, b') else 0)) =
          ∑ x₂ : Fin (n + 1), h (b, c0) (x₂, c0') * h (x, x₂) (x, b') := by
        intro x; rw [Finset.sum_eq_single x]
        · apply Finset.sum_congr rfl; intro x₂ _
          rw [Finset.sum_eq_single c0']
          · simp
          · intro x₃ _ hx3; simp [hx3]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x₁ _ hx1; apply Finset.sum_eq_zero; intro x₂ _; apply Finset.sum_eq_zero; intro x₃ _; simp [Ne.symm hx1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hinner]; rw [Finset.sum_comm]
      have hcol : ∀ x₂ : Fin (n + 1), ∑ x : Fin (n + 1), h (b, c0) (x₂, c0') * h (x, x₂) (x, b') =
          h (b, c0) (x₂, c0') * (if x₂ = b' then c else 0) := by
        intro x₂; rw [← Finset.mul_sum]
        have htr := congrFun (congrFun hc x₂) b'
        simp only [tr2_1, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at htr
        rw [htr]
      simp_rw [hcol]; rw [Finset.sum_eq_single b']
      · simp [mul_comm]
      · intro x₂ _ hx2; simp [hx2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Finset.sum_sub_distrib, h1, h2, sub_self]
  -- Step 2: `ringJ3 n N h = ∑ i : ZMod N, embedTriple n N i C`.
  -- If `ringJ3 n N h = 0`, contract with `(embedTriple n N 0 C)ᴴ` via trace:
  -- For every `i ≠ 0`, `Tr((embedTriple n N 0 C)ᴴ * embedTriple n N i C) = 0` because either `0 ∉ {i,i+1,i+2}`
  -- or `2 ∉ {i,i+1,i+2}` (since `N ≥ 6`!), hitting `tr1 n C = 0` or `tr3 n C = 0`!
  intro hJ3_0
  have hJ3_eq : ringJ3 n N h = ∑ i : ZMod N, embedTriple n N i C := by
    unfold ringJ3; apply Finset.sum_congr rfl; intro i _
    rw [embedBond_eq_embedTriple_12 n N (by omega) i h, embedBond_eq_embedTriple_23 n N (by omega) i h]
    simp only [C, comm, ← embedTriple_mul n N (by omega) i, embedTriple_sub]
  have htr_zero : ((embedTriple n N 0 C)ᴴ * ringJ3 n N h).trace = 0 := by
    rw [hJ3_0, Matrix.mul_zero, Matrix.trace_zero]
  rw [hJ3_eq, Finset.mul_sum, Matrix.trace_sum] at htr_zero
  -- Helper: trace of `(embedTriple 0 C)ᴴ * embedTriple i C` vanishes for `i ≠ 0` and is positive for `i = 0`!
  have horth : ∀ i : ZMod N, i ≠ 0 → ((embedTriple n N 0 C)ᴴ * embedTriple n N i C).trace = 0 := by
    intro i hi
    have hmiss : (0 ≠ i ∧ 0 ≠ i + 1 ∧ 0 ≠ i + 2) ∨ ((2 : ZMod N) ≠ i ∧ (2 : ZMod N) ≠ i + 1 ∧ (2 : ZMod N) ≠ i + 2) := by
      have hdist : ∀ k : ℕ, 1 ≤ k → k < N → (k : ZMod N) ≠ 0 := by
        intro k hk1 hkN hk0; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k N).mp hk0); omega
      by_cases h0 : 0 = i ∨ 0 = i + 1 ∨ 0 = i + 2
      · right; rcases h0 with rfl | h0 | h0
        · exact absurd rfl hi
        · have hi1 : i = -1 := eq_neg_of_add_eq_zero_left h0.symm
          rw [hi1]; refine ⟨fun h => hdist 3 (by omega) (by omega) (by rw [Nat.cast_ofNat]; linear_combination h),
                            fun h => hdist 2 (by omega) (by omega) (by rw [Nat.cast_ofNat]; linear_combination h),
                            fun h => hdist 1 (by omega) (by omega) (by rw [Nat.cast_one]; linear_combination h)⟩
        · have hi2 : i = -2 := eq_neg_of_add_eq_zero_left h0.symm
          rw [hi2]; refine ⟨fun h => hdist 4 (by omega) (by omega) (by rw [Nat.cast_ofNat]; linear_combination h),
                            fun h => hdist 3 (by omega) (by omega) (by rw [Nat.cast_ofNat]; linear_combination h),
                            fun h => hdist 2 (by omega) (by omega) (by rw [Nat.cast_ofNat]; linear_combination h)⟩
      · left; push Not at h0; exact h0
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
    have h01 : (0 : ZMod N) ≠ 1 := by simpa using Ne.symm (zmod_add_one_ne (by omega) (0 : ZMod N))
    have h02 : (0 : ZMod N) ≠ 2 := by simpa using Ne.symm (zmod_add_two_ne (by omega) (0 : ZMod N))
    have h12 : (1 : ZMod N) ≠ 2 := by simpa using Ne.symm (zmod_add_two_ne_add_one (by omega) (0 : ZMod N))
    -- Helper: split a `RingState` at a single coordinate `k : ZMod N`
    let splitAt (k : ZMod N) : (Fin (n + 1) × {f : ZMod N → Fin (n + 1) // f k = 0}) ≃ RingState n N :=
      { toFun := fun p => Function.update p.2.1 k p.1
        invFun := fun s => (s k, ⟨Function.update s k 0, Function.update_self k 0 s⟩)
        left_inv := fun ⟨a, ⟨f, hf⟩⟩ =>
          Prod.ext (by simp) (Subtype.ext (funext fun j => by by_cases hj : j = k <;> simp [hj, hf]))
        right_inv := fun s => by funext j; by_cases hj : j = k <;> simp [hj] }
    rcases hmiss with ⟨h0a, h0b, h0c⟩ | ⟨h2a, h2b, h2c⟩
    · -- Missed site `k = 0`: `embedTriple i C` enforces `t 0 = s 0` and is independent of `s 0`,
      -- so summing `star (embedTriple 0 C t s)` over `s 0 = t 0` yields `star (tr1 n C ...) = 0`!
      rw [← Equiv.sum_comp (splitAt 0)]
      simp_rw [← Equiv.sum_comp (splitAt 0), Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro r _
      -- Swap `∑ a` inside `∑ b, ∑ q` -> `∑ q, ∑ a, ∑ b`
      have hswap : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ q : {f : ZMod N → Fin (n + 1) // f 0 = 0},
            star (embedTriple n N 0 C (splitAt 0 (b, q)) (splitAt 0 (a, r))) *
            embedTriple n N i C (splitAt 0 (b, q)) (splitAt 0 (a, r))) =
          ∑ q : {f : ZMod N → Fin (n + 1) // f 0 = 0}, ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            star (embedTriple n N 0 C (splitAt 0 (b, q)) (splitAt 0 (a, r))) *
            embedTriple n N i C (splitAt 0 (b, q)) (splitAt 0 (a, r)) := by
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hswap]; apply Finset.sum_eq_zero; intro q _
      have hdiag_b : ∀ a : Fin (n + 1),
          (∑ b : Fin (n + 1),
            star (embedTriple n N 0 C (splitAt 0 (b, q)) (splitAt 0 (a, r))) *
            embedTriple n N i C (splitAt 0 (b, q)) (splitAt 0 (a, r))) =
          star (embedTriple n N 0 C (splitAt 0 (a, q)) (splitAt 0 (a, r))) *
            embedTriple n N i C (splitAt 0 (0, q)) (splitAt 0 (0, r)) := by
        intro a; rw [Finset.sum_eq_single a]
        · congr 1
          simp only [embedTriple, Matrix.of_apply, splitAt, Equiv.coe_fn_mk]
          have hcond : (∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → Function.update q.1 0 a j = Function.update r.1 0 a j) ↔
              (∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → Function.update q.1 0 0 j = Function.update r.1 0 0 j) := by
            constructor <;> intro hall j hj0 hj1 hj2
            · by_cases h0 : j = 0
              · subst h0; simp
              · have := hall j hj0 hj1 hj2; simpa [h0] using this
            · by_cases h0 : j = 0
              · subst h0; simp
              · have := hall j hj0 hj1 hj2; simpa [h0] using this
          by_cases hc : ∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → Function.update q.1 0 0 j = Function.update r.1 0 0 j
          · rw [if_pos (hcond.mpr hc), if_pos hc]
            simp [h0a.symm, h0b.symm, h0c.symm]
          · rw [if_neg (mt hcond.mp hc), if_neg hc]
        · intro b _ hba
          have h0 : embedTriple n N i C (splitAt 0 (b, q)) (splitAt 0 (a, r)) = 0 := by
            simp only [embedTriple, Matrix.of_apply, splitAt, Equiv.coe_fn_mk]
            rw [if_neg]; intro hall
            have := hall 0 h0a h0b h0c; simp at this; exact hba this
          rw [h0, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hdiag_b]; rw [← Finset.sum_mul]
      have htr0 : ∑ a : Fin (n + 1), star (embedTriple n N 0 C (splitAt 0 (a, q)) (splitAt 0 (a, r))) = 0 := by
        by_cases hout : ∀ j : ZMod N, j ≠ 0 → j ≠ 1 → j ≠ 2 → q.1 j = r.1 j
        · have heq : ∀ a : Fin (n + 1),
              embedTriple n N 0 C (splitAt 0 (a, q)) (splitAt 0 (a, r)) = C (a, q.1 1, q.1 2) (a, r.1 1, r.1 2) := by
            intro a; simp only [embedTriple, Matrix.of_apply, zero_add, splitAt, Equiv.coe_fn_mk]
            rw [if_pos (fun j hj0 hj1 hj2 => by simp [hj0, hout j hj0 hj1 hj2])]
            simp [h01.symm, h02.symm]
          simp_rw [heq, ← star_sum]
          have h1 := congrFun (congrFun htr1_C (q.1 1, q.1 2)) (r.1 1, r.1 2)
          simp only [tr1, Matrix.of_apply, Matrix.zero_apply] at h1
          rw [h1, star_zero]
        · apply Finset.sum_eq_zero; intro a _
          have h0 : embedTriple n N 0 C (splitAt 0 (a, q)) (splitAt 0 (a, r)) = 0 := by
            simp only [embedTriple, Matrix.of_apply, zero_add, splitAt, Equiv.coe_fn_mk]
            rw [if_neg]; intro hall; apply hout; intro j hj0 hj1 hj2
            have := hall j hj0 hj1 hj2; simpa [hj0] using this
          rw [h0, star_zero]
      rw [htr0, zero_mul]
    · -- Missed site `k = 2`: identical argument using `tr3 n C = 0`!
      rw [← Equiv.sum_comp (splitAt 2)]
      simp_rw [← Equiv.sum_comp (splitAt 2), Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro r _
      have hswap : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ q : {f : ZMod N → Fin (n + 1) // f 2 = 0},
            star (embedTriple n N 0 C (splitAt 2 (b, q)) (splitAt 2 (a, r))) *
            embedTriple n N i C (splitAt 2 (b, q)) (splitAt 2 (a, r))) =
          ∑ q : {f : ZMod N → Fin (n + 1) // f 2 = 0}, ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            star (embedTriple n N 0 C (splitAt 2 (b, q)) (splitAt 2 (a, r))) *
            embedTriple n N i C (splitAt 2 (b, q)) (splitAt 2 (a, r)) := by
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hswap]; apply Finset.sum_eq_zero; intro q _
      have hdiag_b : ∀ a : Fin (n + 1),
          (∑ b : Fin (n + 1),
            star (embedTriple n N 0 C (splitAt 2 (b, q)) (splitAt 2 (a, r))) *
            embedTriple n N i C (splitAt 2 (b, q)) (splitAt 2 (a, r))) =
          star (embedTriple n N 0 C (splitAt 2 (a, q)) (splitAt 2 (a, r))) *
            embedTriple n N i C (splitAt 2 (0, q)) (splitAt 2 (0, r)) := by
        intro a; rw [Finset.sum_eq_single a]
        · congr 1
          simp only [embedTriple, Matrix.of_apply, splitAt, Equiv.coe_fn_mk]
          have hcond : (∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → Function.update q.1 2 a j = Function.update r.1 2 a j) ↔
              (∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → Function.update q.1 2 0 j = Function.update r.1 2 0 j) := by
            constructor <;> intro hall j hj0 hj1 hj2
            · by_cases h2 : j = 2
              · subst h2; simp
              · have := hall j hj0 hj1 hj2; simpa [h2] using this
            · by_cases h2 : j = 2
              · subst h2; simp
              · have := hall j hj0 hj1 hj2; simpa [h2] using this
          by_cases hc : ∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → Function.update q.1 2 0 j = Function.update r.1 2 0 j
          · rw [if_pos (hcond.mpr hc), if_pos hc]
            simp [h2a.symm, h2b.symm, h2c.symm]
          · rw [if_neg (mt hcond.mp hc), if_neg hc]
        · intro b _ hba
          have h0 : embedTriple n N i C (splitAt 2 (b, q)) (splitAt 2 (a, r)) = 0 := by
            simp only [embedTriple, Matrix.of_apply, splitAt, Equiv.coe_fn_mk]
            rw [if_neg]; intro hall
            have := hall 2 h2a h2b h2c; simp at this; exact hba this
          rw [h0, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hdiag_b]; rw [← Finset.sum_mul]
      have htr0 : ∑ a : Fin (n + 1), star (embedTriple n N 0 C (splitAt 2 (a, q)) (splitAt 2 (a, r))) = 0 := by
        by_cases hout : ∀ j : ZMod N, j ≠ 0 → j ≠ 1 → j ≠ 2 → q.1 j = r.1 j
        · have heq : ∀ a : Fin (n + 1),
              embedTriple n N 0 C (splitAt 2 (a, q)) (splitAt 2 (a, r)) = C (q.1 0, q.1 1, a) (r.1 0, r.1 1, a) := by
            intro a; simp only [embedTriple, Matrix.of_apply, zero_add, splitAt, Equiv.coe_fn_mk]
            rw [if_pos (fun j hj0 hj1 hj2 => by simp [hj2, hout j hj0 hj1 hj2])]
            simp [h02, h12]
          simp_rw [heq, ← star_sum]
          have h1 := congrFun (congrFun htr3_C (q.1 0, q.1 1)) (r.1 0, r.1 1)
          simp only [tr3, Matrix.of_apply, Matrix.zero_apply] at h1
          rw [h1, star_zero]
        · apply Finset.sum_eq_zero; intro a _
          have h0 : embedTriple n N 0 C (splitAt 2 (a, q)) (splitAt 2 (a, r)) = 0 := by
            simp only [embedTriple, Matrix.of_apply, zero_add, splitAt, Equiv.coe_fn_mk]
            rw [if_neg]; intro hall; apply hout; intro j hj0 hj1 hj2
            have := hall j hj0 hj1 hj2; simpa [hj2] using this
          rw [h0, star_zero]
      rw [htr0, zero_mul]
  rw [Finset.sum_eq_single 0] at htr_zero
  · have hre_pos : 0 < (((embedTriple n N 0 C)ᴴ * embedTriple n N 0 C).trace).re := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
      have hterm_nn : ∀ s t : RingState n N,
          0 ≤ (star (embedTriple n N 0 C t s) * embedTriple n N 0 C t s).re := by
        intro s t
        have h := Complex.mul_conj (embedTriple n N 0 C t s)
        rw [mul_comm] at h
        rw [show star (embedTriple n N 0 C t s) = (starRingEnd ℂ) (embedTriple n N 0 C t s) from rfl, h, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
      have hex_entry : ∃ p q : Site3 n, C p q ≠ 0 := by
        by_contra hall; push Not at hall; apply hC_ne; ext p q; exact hall p q
      rcases hex_entry with ⟨⟨p1, p2, p3⟩, ⟨q1, q2, q3⟩, hpq⟩
      let s0 : RingState n N := fun k => if k = 0 then q1 else if k = 1 then q2 else if k = 2 then q3 else 0
      let t0 : RingState n N := fun k => if k = 0 then p1 else if k = 1 then p2 else if k = 2 then p3 else 0
      have h01 : (0 : ZMod N) ≠ 1 := by simpa using Ne.symm (zmod_add_one_ne (by omega) (0 : ZMod N))
      have h02 : (0 : ZMod N) ≠ 2 := by simpa using Ne.symm (zmod_add_two_ne (by omega) (0 : ZMod N))
      have h12 : (1 : ZMod N) ≠ 2 := by simpa using Ne.symm (zmod_add_two_ne_add_one (by omega) (0 : ZMod N))
      have hentry : embedTriple n N 0 C t0 s0 = C (p1, p2, p3) (q1, q2, q3) := by
        simp only [embedTriple, Matrix.of_apply, zero_add]
        rw [if_pos (fun j h0 h1 h2 => by simp [s0, t0, h0, h1, h2])]
        simp [s0, t0, h01.symm, h02.symm, h12.symm]
      have hpos0 : 0 < (star (embedTriple n N 0 C t0 s0) * embedTriple n N 0 C t0 s0).re := by
        have h := Complex.mul_conj (embedTriple n N 0 C t0 s0)
        rw [mul_comm] at h
        rw [show star (embedTriple n N 0 C t0 s0) = (starRingEnd ℂ) (embedTriple n N 0 C t0 s0) from rfl,
            h, Complex.ofReal_re, hentry]
        exact Complex.normSq_pos.mpr hpq
      have hle1 : (star (embedTriple n N 0 C t0 s0) * embedTriple n N 0 C t0 s0).re ≤
          ∑ t : RingState n N, (star (embedTriple n N 0 C t s0) * embedTriple n N 0 C t s0).re :=
        Finset.single_le_sum (fun t _ => hterm_nn s0 t) (Finset.mem_univ t0)
      have hle2 : (∑ t : RingState n N, (star (embedTriple n N 0 C t s0) * embedTriple n N 0 C t s0).re) ≤
          ∑ s : RingState n N, ∑ t : RingState n N, (star (embedTriple n N 0 C t s) * embedTriple n N 0 C t s).re :=
        Finset.single_le_sum (f := fun s => ∑ t, (star (embedTriple n N 0 C t s) * embedTriple n N 0 C t s).re)
          (fun s _ => Finset.sum_nonneg (fun t _ => hterm_nn s t)) (Finset.mem_univ s0)
      linarith
    rw [htr_zero, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  · intro i _ hi; exact horth i hi
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **UNCONDITIONAL CONCRETE PERIODIC-RING RANGE-3 CLASSIFICATION**:
For EVERY positive spin `S = n/2` (`n ≥ 1`), EVERY periodic ring of length `N ≥ 6`, and EVERY
nonconstant real `SU(2)`-invariant two-site Hamiltonian `h = ∑ j, lam j • pairProj n j`:
`comm (ringJ3 n N h) (ringHam n N h) = 0 ∧ ringJ3 n N h ≠ 0 ↔ InFiveFamilies n lam`! -/
theorem corollary2_physical_ring_range3 (n N : ℕ) [NeZero N] (hn : 1 ≤ n) (hN : 6 ≤ N)
    (lam : Fin (n + 1) → ℝ) (hnc : NonconstantSpec lam) :
    let h := ∑ j : Fin (n + 1), (lam j : ℂ) • pairProj n j
    (comm (ringJ3 n N h) (ringHam n N h) = 0 ∧ ringJ3 n N h ≠ 0) ↔ InFiveFamilies n lam := by
  intro h
  constructor
  · rintro ⟨hcomm, _⟩
    set D := reshetikhinD (embed12 n h) (embed23 n h)
    have hsum0 : ∑ i : ZMod N, embedTriple n N i D = 0 := by
      rw [← ring_comm_J3_H n N hN h]; exact hcomm
    -- Trace out all sites outside `{0, 1, 2}`:
    let Out012 := {f : ZMod N → Fin (n + 1) // f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0}
    let put012 (f : Out012) (p : Site3 n) : RingState n N :=
      fun j => if j = 0 then p.1 else if j = 1 then p.2.1 else if j = 2 then p.2.2 else f.1 j
    let trOut012 (M : RingOp n N) : Matrix (Site3 n) (Site3 n) ℂ :=
      Matrix.of fun p q => ∑ f : Out012, M (put012 f p) (put012 f q)
    have h01 : (0 : ZMod N) ≠ 1 := by simpa using Ne.symm (zmod_add_one_ne (by omega) (0 : ZMod N))
    have h02 : (0 : ZMod N) ≠ 2 := by simpa using Ne.symm (zmod_add_two_ne (by omega) (0 : ZMod N))
    have h12 : (1 : ZMod N) ≠ 2 := by simpa using Ne.symm (zmod_add_two_ne_add_one (by omega) (0 : ZMod N))
    have htr_sum : ∑ i : ZMod N, trOut012 (embedTriple n N i D) = 0 := by
      ext p q
      simp only [trOut012, Matrix.sum_apply, Matrix.of_apply, Matrix.zero_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro f _
      have := congrFun (congrFun hsum0 (put012 f p)) (put012 f q)
      simpa only [Matrix.sum_apply, Matrix.zero_apply] using this
    -- For `i = 0`: `trOut012 (embedTriple 0 D) = (Fintype.card Out012 : ℂ) • D`!
    have htr0 : trOut012 (embedTriple n N 0 D) = (Fintype.card Out012 : ℂ) • D := by
      ext ⟨a, b, c⟩ ⟨a', b', c'⟩
      simp only [trOut012, embedTriple, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, zero_add]
      have hterm : ∀ f : Out012,
          (if ∀ j : ZMod N, j ≠ 0 → j ≠ 1 → j ≠ 2 → put012 f (a, b, c) j = put012 f (a', b', c') j
           then D (put012 f (a, b, c) 0, put012 f (a, b, c) 1, put012 f (a, b, c) 2)
                  (put012 f (a', b', c') 0, put012 f (a', b', c') 1, put012 f (a', b', c') 2)
           else 0) = D (a, b, c) (a', b', c') := by
        intro f
        rw [if_pos (fun j hj0 hj1 hj2 => by simp [put012, hj0, hj1, hj2])]
        simp [put012, h01.symm, h02.symm, h12.symm]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    -- For `i ≠ 0`: either `2 ∉ {i, i+1, i+2}` (so `trOut012 (embedTriple i D) = embed12 n X_i`)
    -- or `0 ∉ {i, i+1, i+2}` (so `trOut012 (embedTriple i D) = embed23 n Z_i`)!
    have htr_other : ∀ i : ZMod N, i ≠ 0 →
        ∃ X Z : Matrix (Site2 n) (Site2 n) ℂ, trOut012 (embedTriple n N i D) = embed12 n X + embed23 n Z := by
      intro i hi
      have hdist : ∀ k : ℕ, 1 ≤ k → k < N → (k : ZMod N) ≠ 0 := by
        intro k hk1 hkN hk0; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k N).mp hk0); omega
      by_cases h0 : 0 = i ∨ 0 = i + 1 ∨ 0 = i + 2
      · -- Then `2 ∉ {i, i+1, i+2}`: `trOut012 (embedTriple i D)` is `embed12 n X`!
        have h2miss : (2 : ZMod N) ≠ i ∧ (2 : ZMod N) ≠ i + 1 ∧ (2 : ZMod N) ≠ i + 2 := by
          rcases h0 with rfl | h0 | h0
          · exact absurd rfl hi
          · have hi1 : i = -1 := eq_neg_of_add_eq_zero_left h0.symm
            rw [hi1]; refine ⟨fun h => hdist 3 (by omega) (by omega) (by rw [Nat.cast_ofNat]; linear_combination h),
                              fun h => hdist 2 (by omega) (by omega) (by rw [Nat.cast_ofNat]; linear_combination h),
                              fun h => hdist 1 (by omega) (by omega) (by rw [Nat.cast_one]; linear_combination h)⟩
          · have hi2 : i = -2 := eq_neg_of_add_eq_zero_left h0.symm
            rw [hi2]; refine ⟨fun h => hdist 4 (by omega) (by omega) (by rw [Nat.cast_ofNat]; linear_combination h),
                              fun h => hdist 3 (by omega) (by omega) (by rw [Nat.cast_ofNat]; linear_combination h),
                              fun h => hdist 2 (by omega) (by omega) (by rw [Nat.cast_ofNat]; linear_combination h)⟩
        refine ⟨Matrix.of fun p q => trOut012 (embedTriple n N i D) (p.1, p.2, 0) (q.1, q.2, 0), 0, ?_⟩
        ext ⟨a, b, c⟩ ⟨a', b', c'⟩
        simp only [Matrix.add_apply, embed12, embed23, Matrix.of_apply, Matrix.zero_apply, ite_self, add_zero]
        by_cases hc : c = c'
        · subst hc; simp only [↓reduceIte, trOut012, embedTriple, Matrix.of_apply]
          apply Finset.sum_congr rfl; intro f _
          have hcond : (∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → put012 f (a, b, c) j = put012 f (a', b', c) j) ↔
              (∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → put012 f (a, b, 0) j = put012 f (a', b', 0) j) := by
            constructor <;> intro hall j hj0 hj1 hj2
            · by_cases h2 : j = 2
              · subst h2; simp [put012, h02.symm, h12.symm]
              · have := hall j hj0 hj1 hj2; simpa [put012, h2] using this
            · by_cases h2 : j = 2
              · subst h2; simp [put012, h02.symm, h12.symm]
              · have := hall j hj0 hj1 hj2; simpa [put012, h2] using this
          by_cases hcond0 : ∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → put012 f (a, b, 0) j = put012 f (a', b', 0) j
          · rw [if_pos (hcond.mpr hcond0), if_pos hcond0]
            have hp : ∀ k : ZMod N, k ≠ 2 → put012 f (a, b, c) k = put012 f (a, b, 0) k := fun k hk => by simp [put012, hk]
            have hq : ∀ k : ZMod N, k ≠ 2 → put012 f (a', b', c) k = put012 f (a', b', 0) k := fun k hk => by simp [put012, hk]
            rw [hp i h2miss.1.symm, hp (i + 1) h2miss.2.1.symm, hp (i + 2) h2miss.2.2.symm,
                hq i h2miss.1.symm, hq (i + 1) h2miss.2.1.symm, hq (i + 2) h2miss.2.2.symm]
          · rw [if_neg (mt hcond.mp hcond0), if_neg hcond0]
        · rw [if_neg hc]; simp only [trOut012, embedTriple, Matrix.of_apply]
          apply Finset.sum_eq_zero; intro f _
          rw [if_neg]; intro hall
          have h2 := hall 2 h2miss.1 h2miss.2.1 h2miss.2.2
          simp [put012, h02.symm, h12.symm] at h2; exact hc h2
      · -- `0 ∉ {i, i+1, i+2}`: `trOut012 (embedTriple i D)` is `embed23 n Z`!
        push Not at h0
        refine ⟨0, Matrix.of fun p q => trOut012 (embedTriple n N i D) (0, p.1, p.2) (0, q.1, q.2), ?_⟩
        ext ⟨a, b, c⟩ ⟨a', b', c'⟩
        simp only [Matrix.add_apply, embed12, embed23, Matrix.of_apply, Matrix.zero_apply, ite_self, zero_add]
        by_cases ha : a = a'
        · subst ha; simp only [↓reduceIte, trOut012, embedTriple, Matrix.of_apply]
          apply Finset.sum_congr rfl; intro f _
          have hcond : (∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → put012 f (a, b, c) j = put012 f (a, b', c') j) ↔
              (∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → put012 f (0, b, c) j = put012 f (0, b', c') j) := by
            constructor <;> intro hall j hj0 hj1 hj2
            · by_cases h0j : j = 0
              · subst h0j; simp [put012]
              · have := hall j hj0 hj1 hj2; simpa [put012, h0j] using this
            · by_cases h0j : j = 0
              · subst h0j; simp [put012]
              · have := hall j hj0 hj1 hj2; simpa [put012, h0j] using this
          by_cases hcond0 : ∀ j : ZMod N, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → put012 f (0, b, c) j = put012 f (0, b', c') j
          · rw [if_pos (hcond.mpr hcond0), if_pos hcond0]
            have hp : ∀ k : ZMod N, k ≠ 0 → put012 f (a, b, c) k = put012 f (0, b, c) k := fun k hk => by simp [put012, hk]
            have hq : ∀ k : ZMod N, k ≠ 0 → put012 f (a, b', c') k = put012 f (0, b', c') k := fun k hk => by simp [put012, hk]
            rw [hp i h0.1.symm, hp (i + 1) h0.2.1.symm, hp (i + 2) h0.2.2.symm,
                hq i h0.1.symm, hq (i + 1) h0.2.1.symm, hq (i + 2) h0.2.2.symm]
          · rw [if_neg (mt hcond.mp hcond0), if_neg hcond0]
        · rw [if_neg ha]; simp only [trOut012, embedTriple, Matrix.of_apply]
          apply Finset.sum_eq_zero; intro f _
          rw [if_neg]; intro hall
          have h0' := hall 0 h0.1 h0.2.1 h0.2.2
          simp [put012] at h0'; exact ha h0'
    -- Combine `htr_sum`, `htr0`, and `htr_other` to get `D = embed12 n X + embed23 n Z`!
    have hcard_ne : (Fintype.card Out012 : ℂ) ≠ 0 := by
      haveI : Nonempty Out012 := ⟨⟨fun _ => 0, rfl, rfl, rfl⟩⟩
      exact Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
    choose Xf Zf hXZ using htr_other
    let Xsum : Matrix (Site2 n) (Site2 n) ℂ :=
      (-(Fintype.card Out012 : ℂ)⁻¹) • ∑ i ∈ Finset.univ.erase (0 : ZMod N),
        if hi : i ≠ 0 then Xf i hi else 0
    let Zsum : Matrix (Site2 n) (Site2 n) ℂ :=
      (-(Fintype.card Out012 : ℂ)⁻¹) • ∑ i ∈ Finset.univ.erase (0 : ZMod N),
        if hi : i ≠ 0 then Zf i hi else 0
    have hD_split : D = embed12 n Xsum + embed23 n Zsum := by
      have hsplit0 := Finset.add_sum_erase Finset.univ (fun i : ZMod N => trOut012 (embedTriple n N i D)) (Finset.mem_univ (0 : ZMod N))
      rw [htr_sum, htr0] at hsplit0
      have hrest : ∑ i ∈ Finset.univ.erase (0 : ZMod N), trOut012 (embedTriple n N i D) =
          embed12 n (∑ i ∈ Finset.univ.erase (0 : ZMod N), if hi : i ≠ 0 then Xf i hi else 0) +
          embed23 n (∑ i ∈ Finset.univ.erase (0 : ZMod N), if hi : i ≠ 0 then Zf i hi else 0) := by
        have h12_sum : ∀ (S : Finset (ZMod N)) (g : ZMod N → Matrix (Site2 n) (Site2 n) ℂ),
            embed12 n (∑ i ∈ S, g i) = ∑ i ∈ S, embed12 n (g i) := by
          intro S g; ext ⟨a, b, c⟩ ⟨a', b', c'⟩
          simp only [embed12, Matrix.of_apply, Matrix.sum_apply]; by_cases hc : c = c' <;> simp [hc]
        have h23_sum : ∀ (S : Finset (ZMod N)) (g : ZMod N → Matrix (Site2 n) (Site2 n) ℂ),
            embed23 n (∑ i ∈ S, g i) = ∑ i ∈ S, embed23 n (g i) := by
          intro S g; ext ⟨a, b, c⟩ ⟨a', b', c'⟩
          simp only [embed23, Matrix.of_apply, Matrix.sum_apply]; by_cases ha : a = a' <;> simp [ha]
        rw [h12_sum, h23_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i hi
        have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
        rw [dif_pos hne, dif_pos hne]; exact hXZ i hne
      rw [hrest] at hsplit0
      have hmul := congrArg ((-(Fintype.card Out012 : ℂ)⁻¹) • ·) hsplit0
      have h12_smul : ∀ (c : ℂ) (A : Matrix (Site2 n) (Site2 n) ℂ), embed12 n (c • A) = c • embed12 n A := by
        intro c A; ext ⟨a, b, c0⟩ ⟨a', b', c0'⟩; by_cases hc : c0 = c0' <;> simp [embed12, hc]
      have h23_smul : ∀ (c : ℂ) (A : Matrix (Site2 n) (Site2 n) ℂ), embed23 n (c • A) = c • embed23 n A := by
        intro c A; ext ⟨a, b, c0⟩ ⟨a', b', c0'⟩; by_cases ha : a = a' <;> simp [embed23, ha]
      rw [smul_zero, smul_add, smul_smul, neg_mul, inv_mul_cancel₀ hcard_ne, neg_one_smul,
          smul_add, ← h12_smul, ← h23_smul] at hmul
      exact (eq_of_sub_eq_zero (by dsimp only [Xsum, Zsum]; rw [sub_eq_add_neg, add_comm]; exact hmul)).symm
    have hrc : PhysicalRC n h := reshetikhinD_split_implies_physicalRC n lam Xsum Zsum hD_split
    exact (theorem1_physical n hn lam hnc).mp hrc
  · intro hfam
    exact ⟨ring_J3_conserved_of_inFiveFamilies n N hn hN lam hnc hfam, ringJ3_ne_zero n N hn hN lam hnc⟩

end AllSpin
