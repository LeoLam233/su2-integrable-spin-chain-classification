import AllSpin.RationalXXXSpectrum
import AllSpin.SU2Bridge

/-!
# AllSpin.RationalXXXSufficiency

Unconditional proof of:
1. Exact Kulish–Reshetikhin–Sklyanin (KRS) eigenvalue ratio `(j + w) λ_{j-1}(w) = (j - w) λ_j(w)`
   for `R_braid n w` on `V_S ⊗ V_S` (`R_braid_eigenvalue_ratio`).
2. Exact spectral decomposition `R_braid n (-z) = cXXX n (-z) • ∑ j, rhoXXX n j z • pairProj n j`
   for `z : ℝ` with `|z| < 1` (`R_braid_eq_sum_pairProj`).
3. Unconditional physical Reshetikhin condition sufficiency for **Family III (rational XXX /
   Takhtajan–Babujian)** for ALL `n ≥ 1` on full `V_S^{\otimes 3}` (`physicalRC_familyIII`),
   closing `E01-XXX` completely.
-/

noncomputable section

open Matrix BigOperators Finset

namespace AllSpin

/-! ## 1. Hermiticity of `pairProj` -/

lemma casimir2_conjTranspose (n : ℕ) : (casimir2 n)ᴴ = casimir2 n := by
  have hx : (S2x n)ᴴ = S2x n := by
    simp [S2x, kron_conjTranspose, conjTranspose_add, SxMat_conjTranspose]
  have hy : (S2y n)ᴴ = S2y n := by
    simp [S2y, kron_conjTranspose, conjTranspose_add, SyMat_conjTranspose]
  have hz : (S2z n)ᴴ = S2z n := by
    simp [S2z, kron_conjTranspose, conjTranspose_add, SzMat_conjTranspose]
  simp [casimir2, sq, conjTranspose_add, conjTranspose_mul, hx, hy, hz]

lemma pairProj_conjTranspose (n : ℕ) (m : Fin (n + 1)) : (pairProj n m)ᴴ = pairProj n m := by
  unfold pairProj
  have hcomm_cas : ∀ (c : ℂ) (M : Matrix (Site2 n) (Site2 n) ℂ),
      M * casimir2 n = casimir2 n * M →
      M * (casimir2 n - c • 1) = (casimir2 n - c • 1) * M := by
    intro c M hM
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, hM]
  let f : Fin (n + 1) → Matrix (Site2 n) (Site2 n) ℂ := fun k =>
    ((1 : ℂ) / (((m.val : ℂ) * ((m.val : ℂ) + 1)) - ((k.val : ℂ) * ((k.val : ℂ) + 1)))) •
      (casimir2 n - (((k.val : ℂ) * ((k.val : ℂ) + 1)) • (1 : Matrix (Site2 n) (Site2 n) ℂ)))
  have hlist : ∀ (L : List (Fin (n + 1))),
      ((L.map f).prod)ᴴ = (L.map f).prod ∧ (L.map f).prod * casimir2 n = casimir2 n * (L.map f).prod := by
    intro L
    induction L with
    | nil => simp
    | cons k L ih =>
      rcases ih with ⟨ih_h, ih_c⟩
      have hfk_h : (f k)ᴴ = f k := by
        dsimp only [f]
        rw [conjTranspose_smul, conjTranspose_sub, casimir2_conjTranspose, conjTranspose_smul,
          conjTranspose_one]
        congr 1
        · simp [Complex.star_def]
        · congr 1; simp [Complex.star_def]
      have hfk_c : f k * casimir2 n = casimir2 n * f k := by
        dsimp only [f]
        rw [Matrix.smul_mul, Matrix.mul_smul]
        congr 1
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]
      have hcomm_L : (L.map f).prod * f k = f k * (L.map f).prod := by
        dsimp only [f]
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        exact hcomm_cas _ _ ih_c
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons, conjTranspose_mul, ih_h, hfk_h]
        exact hcomm_L
      · simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih_c]; rw [← Matrix.mul_assoc, hfk_c, Matrix.mul_assoc]
  exact (hlist _).1

/-! ## 2. KRS `(0, 1)`-Block Intertwining Relation on `Site2 n` -/

theorem R_braid_krs_intertwine (n : ℕ) (hn : 1 ≤ n) (w : ℂ) :
    let Sz1 : Matrix (Site2 n) (Site2 n) ℂ := kron (SzMat n) 1
    let Sz2 : Matrix (Site2 n) (Site2 n) ℂ := kron 1 (SzMat n)
    let Sm1 : Matrix (Site2 n) (Site2 n) ℂ := kron (SmMat n) 1
    let Sm2 : Matrix (Site2 n) (Site2 n) ℂ := kron 1 (SmMat n)
    R_braid n w * (w • (Sm2 - Sm1) + (2 : ℂ) • (Sz1 * Sm2 - Sm1 * Sz2)) =
    (-(w • (Sm2 - Sm1)) + (2 : ℂ) • (Sz1 * Sm2 - Sm1 * Sz2)) * R_braid n w := by
  intro Sz1 Sz2 Sm1 Sm2
  have h0 := R_braid_L_intertwine n hn w 0
  have hsu2 := (IsSU2Invariant2_iff_pmz n (R_braid n w)).mp (R_braid_su2_invariant n hn w)
  have hcomm_Sm : R_braid n w * (Sm1 + Sm2) = (Sm1 + Sm2) * R_braid n w := sub_eq_zero.mp hsu2.2.1
  have hblock01 : ∀ (u v : ℂ) (p q : Site2 n),
      (lax1 n u * lax2 n v) (0, p) (1, q) =
      ((u + (n : ℂ) / 2) • Sm2 + (v + (n : ℂ) / 2) • Sm1 + (Sz1 * Sm2 - Sm1 * Sz2)) p q := by
    intro u v p q
    simp only [mul_apply, lax1, lax2, laxMat, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one]
    have ht0 : (∑ a1 : Fin (n + 1), ∑ a2 : Fin (n + 1),
        (if p.2 = a2 then if p.1 = a1 then u + ((n - p.1.val : ℕ) : ℂ) else 0 else 0) *
        (if a1 = q.1 then SmMat n a2 q.2 else 0)) =
        (if p.1 = q.1 then (u + ((n - p.1.val : ℕ) : ℂ)) * SmMat n p.2 q.2 else 0) := by
      rw [Finset.sum_eq_single p.1]
      · rw [Finset.sum_eq_single p.2]
        · by_cases h : p.1 = q.1 <;> simp [h]
        · intro a2 _ ha2; simp [Ne.symm ha2]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro a1 _ ha1; apply Finset.sum_eq_zero; intro a2 _; simp [Ne.symm ha1]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have ht1 : (∑ a1 : Fin (n + 1), ∑ a2 : Fin (n + 1),
        (if p.2 = a2 then SmMat n p.1 a1 else 0) *
        (if a1 = q.1 then if a2 = q.2 then v + (a2.val : ℂ) else 0 else 0)) =
        (if p.2 = q.2 then SmMat n p.1 q.1 * (v + (q.2.val : ℂ)) else 0) := by
      rw [Finset.sum_eq_single q.1]
      · rw [Finset.sum_eq_single p.2]
        · by_cases h : p.2 = q.2 <;> simp [h]
        · intro a2 _ ha2; simp [Ne.symm ha2]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro a1 _ ha1; apply Finset.sum_eq_zero; intro a2 _; simp [ha1]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [ht0, ht1]
    have hSz1Sm2 : (Sz1 * Sm2) p q = if p.1 = q.1 then ((n : ℂ) / 2 - (p.1.val : ℂ)) * SmMat n p.2 q.2 else 0 := by
      simp only [Sz1, Sm2, kron, SzMat, mul_apply, Matrix.of_apply, one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p.1]
      · rw [Finset.sum_eq_single p.2]
        · by_cases h : p.1 = q.1 <;> simp [h, spinWeight]
        · intro a2 _ ha2; simp [Ne.symm ha2]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro a1 _ ha1; apply Finset.sum_eq_zero; intro a2 _; simp [Ne.symm ha1]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hSm1Sz2 : (Sm1 * Sz2) p q = if p.2 = q.2 then SmMat n p.1 q.1 * ((n : ℂ) / 2 - (q.2.val : ℂ)) else 0 := by
      simp only [Sm1, Sz2, kron, SzMat, mul_apply, Matrix.of_apply, one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single q.1]
      · rw [Finset.sum_eq_single q.2]
        · by_cases h : p.2 = q.2 <;> simp [h, spinWeight]
        · intro a2 _ ha2; simp [ha2]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro a1 _ ha1; apply Finset.sum_eq_zero; intro a2 _; simp [ha1]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hSz1Sm2, hSm1Sz2]
    have hSm2e : Sm2 p q = if p.1 = q.1 then SmMat n p.2 q.2 else 0 := by
      simp [Sm2, kron, one_apply]
    have hSm1e : Sm1 p q = if p.2 = q.2 then SmMat n p.1 q.1 else 0 := by
      simp [Sm1, kron, one_apply]
    rw [hSm2e, hSm1e]
    have hp1 : ((n - p.1.val : ℕ) : ℂ) = (n : ℂ) - (p.1.val : ℂ) :=
      Nat.cast_sub (Nat.lt_succ_iff.mp p.1.isLt)
    rw [hp1]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2] <;> ring
  have hmat01 :
      R_braid n w * ((w + (n : ℂ) / 2) • Sm2 + ((n : ℂ) / 2) • Sm1 + (Sz1 * Sm2 - Sm1 * Sz2)) =
      (((n : ℂ) / 2) • Sm2 + (w + (n : ℂ) / 2) • Sm1 + (Sz1 * Sm2 - Sm1 * Sz2)) * R_braid n w := by
    ext p q
    have h := congrFun (congrFun h0 (0, p)) (1, q)
    rw [Matrix.mul_assoc (liftAux2 n (R_braid n w))] at h
    have hL : (liftAux2 n (R_braid n w) * (lax1 n (w + 0) * lax2 n 0)) (0, p) (1, q) =
        (R_braid n w * ((w + (n : ℂ) / 2) • Sm2 + ((n : ℂ) / 2) • Sm1 + (Sz1 * Sm2 - Sm1 * Sz2))) p q := by
      rw [mul_apply, mul_apply]
      simp only [liftAux2, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : Fin 2)]
      · apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        simp only [↓reduceIte, add_zero, hblock01 w 0 (a, b) q, zero_add]
      · intro x _ hx; apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm hx]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hR : (lax1 n 0 * lax2 n (w + 0) * liftAux2 n (R_braid n w)) (0, p) (1, q) =
        ((((n : ℂ) / 2) • Sm2 + (w + (n : ℂ) / 2) • Sm1 + (Sz1 * Sm2 - Sm1 * Sz2)) * R_braid n w) p q := by
      rw [mul_apply, mul_apply]
      simp only [liftAux2, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (1 : Fin 2)]
      · apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        simp only [↓reduceIte, add_zero, hblock01 0 w p (a, b), zero_add]
      · intro x _ hx; apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _; simp [hx]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hL, hR] at h; exact h
  have h2 := congrArg ((2 : ℂ) • ·) hmat01
  have hsub := congrArg ((w + (n : ℂ)) • ·) hcomm_Sm
  have hfin : (2 : ℂ) • (R_braid n w * ((w + (n : ℂ) / 2) • Sm2 + ((n : ℂ) / 2) • Sm1 + (Sz1 * Sm2 - Sm1 * Sz2))) -
      (w + (n : ℂ)) • (R_braid n w * (Sm1 + Sm2)) =
      (2 : ℂ) • ((((n : ℂ) / 2) • Sm2 + (w + (n : ℂ) / 2) • Sm1 + (Sz1 * Sm2 - Sm1 * Sz2)) * R_braid n w) -
      (w + (n : ℂ)) • ((Sm1 + Sm2) * R_braid n w) := by rw [h2, hsub]
  have hLHS : (2 : ℂ) • (R_braid n w * ((w + (n : ℂ) / 2) • Sm2 + ((n : ℂ) / 2) • Sm1 + (Sz1 * Sm2 - Sm1 * Sz2))) -
      (w + (n : ℂ)) • (R_braid n w * (Sm1 + Sm2)) =
      R_braid n w * (w • (Sm2 - Sm1) + (2 : ℂ) • (Sz1 * Sm2 - Sm1 * Sz2)) := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_add,
      smul_sub, smul_smul]
    ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hRHS : (2 : ℂ) • ((((n : ℂ) / 2) • Sm2 + (w + (n : ℂ) / 2) • Sm1 + (Sz1 * Sm2 - Sm1 * Sz2)) * R_braid n w) -
      (w + (n : ℂ)) • ((Sm1 + Sm2) * R_braid n w) =
      (-(w • (Sm2 - Sm1)) + (2 : ℂ) • (Sz1 * Sm2 - Sm1 * Sz2)) * R_braid n w := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_sub, smul_smul]
    ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  rw [hLHS, hRHS] at hfin; exact hfin

/-! ## 3. Exact Eigenvalue Recursion on `hwVec` -/

lemma two_SzSm_identity (n : ℕ) :
    let Sz1 : Matrix (Site2 n) (Site2 n) ℂ := kron (SzMat n) 1
    let Sz2 : Matrix (Site2 n) (Site2 n) ℂ := kron 1 (SzMat n)
    let Sm1 : Matrix (Site2 n) (Site2 n) ℂ := kron (SmMat n) 1
    let Sm2 : Matrix (Site2 n) (Site2 n) ℂ := kron 1 (SmMat n)
    (2 : ℂ) • (Sz1 * Sm2 - Sm1 * Sz2) =
    (S2z n + 1) * (Sm2 - Sm1) + S2m n * (Sz1 - Sz2) := by
  intro Sz1 Sz2 Sm1 Sm2
  have hcomm12_z : Sz1 * Sm2 = Sm2 * Sz1 := by
    simp only [Sz1, Sm2, kron_mul, Matrix.mul_one, Matrix.one_mul]
  have hcomm21_z : Sz2 * Sm1 = Sm1 * Sz2 := by
    simp only [Sz2, Sm1, kron_mul, Matrix.mul_one, Matrix.one_mul]
  have hcomm_z1m1 : Sm1 * Sz1 - Sz1 * Sm1 = Sm1 := by
    have h := comm_Sz_Sm n
    have h' : SmMat n * SzMat n - SzMat n * SmMat n = SmMat n := by
      unfold comm at h
      have hneg := congrArg Neg.neg h
      simpa [neg_sub] using hneg
    calc Sm1 * Sz1 - Sz1 * Sm1
        = kron (SmMat n * SzMat n) 1 - kron (SzMat n * SmMat n) 1 := by
            simp only [Sm1, Sz1, kron_mul, Matrix.mul_one]
      _ = kron (SmMat n * SzMat n - SzMat n * SmMat n) 1 := by
            ext p q; simp [kron]; ring
      _ = Sm1 := by rw [h']
  have hcomm_z2m2 : Sz2 * Sm2 - Sm2 * Sz2 = -Sm2 := by
    have h := comm_Sz_Sm n
    calc Sz2 * Sm2 - Sm2 * Sz2
        = kron 1 (SzMat n * SmMat n) - kron 1 (SmMat n * SzMat n) := by
            simp only [Sm2, Sz2, kron_mul, Matrix.mul_one]
      _ = kron 1 (SzMat n * SmMat n - SmMat n * SzMat n) := by
            ext p q; simp [kron]; ring
      _ = -Sm2 := by
            change kron 1 (comm (SzMat n) (SmMat n)) = -Sm2
            rw [h]; ext p q; simp [Sm2, kron]
  have hS2z : S2z n = Sz1 + Sz2 := rfl
  have hS2m : S2m n = Sm1 + Sm2 := rfl
  rw [hS2z, hS2m]
  have h1 : (Sz1 + Sz2 + 1) * (Sm2 - Sm1) + (Sm1 + Sm2) * (Sz1 - Sz2) =
      (Sz1 * Sm2 + Sm2 * Sz1) - (Sz2 * Sm1 + Sm1 * Sz2) +
      (Sm1 * Sz1 - Sz1 * Sm1) + (Sz2 * Sm2 - Sm2 * Sz2) + (Sm2 - Sm1) := by
    noncomm_ring
  rw [h1, hcomm12_z, hcomm21_z, hcomm_z1m1, hcomm_z2m2]
  ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul]; ring

lemma hwVec_Sm_diff_ne_zero (n k : ℕ) (hk : k < n) :
    (fun p => star (hwVec n (k + 1) p)) ⬝ᵥ ((kron 1 (SmMat n) - kron (SmMat n) 1) *ᵥ hwVec n k) ≠ 0 := by
  have hreal_nonneg : ∀ p : Site2 n,
      0 ≤ (star (hwVec n (k + 1) p) * ((kron 1 (SmMat n) - kron (SmMat n) 1) *ᵥ hwVec n k) p).re := by
    intro p; rcases p with ⟨a, b⟩
    by_cases hab : a.val + b.val = k + 1
    · have hterm2 : (kron 1 (SmMat n) *ᵥ hwVec n k) (a, b) =
          if hb : 0 < b.val then
            (Real.sqrt (((b.val - 1 : ℕ) + 1 : ℝ) * ((n : ℝ) - (b.val - 1 : ℕ))) : ℂ) *
              hwVec n k (a, ⟨b.val - 1, by omega⟩)
          else 0 := by
        simp only [mulVec, dotProduct, kron, SmMat, SpMat, Matrix.of_apply, one_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · by_cases hb : 0 < b.val
          · rw [dif_pos hb]
            rw [Finset.sum_eq_single (⟨b.val - 1, by omega⟩ : Fin (n + 1))]
            · have heq : (b.val - 1) + 1 = b.val := by omega
              simp [heq]
            · intro b' _ hb'
              have hne : b'.val + 1 ≠ b.val := fun h => hb' (Fin.ext (by dsimp only; omega))
              simp [hne]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · rw [dif_neg hb]
            apply Finset.sum_eq_zero; intro b' _
            have hne : b'.val + 1 ≠ b.val := by omega
            simp [hne]
        · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; simp [Ne.symm ha']
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hterm1 : (kron (SmMat n) 1 *ᵥ hwVec n k) (a, b) =
          if ha : 0 < a.val then
            (Real.sqrt (((a.val - 1 : ℕ) + 1 : ℝ) * ((n : ℝ) - (a.val - 1 : ℕ))) : ℂ) *
              hwVec n k (⟨a.val - 1, by omega⟩, b)
          else 0 := by
        simp only [mulVec, dotProduct, kron, SmMat, SpMat, Matrix.of_apply, one_apply,
          Fintype.sum_prod_type]
        by_cases ha : 0 < a.val
        · rw [dif_pos ha]
          rw [Finset.sum_eq_single (⟨a.val - 1, by omega⟩ : Fin (n + 1))]
          · rw [Finset.sum_eq_single b]
            · have heq : (a.val - 1) + 1 = a.val := by omega
              simp [heq]
            · intro b' _ hb'; simp [Ne.symm hb']
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro a' _ ha'
            apply Finset.sum_eq_zero; intro b' _
            have hne : a'.val + 1 ≠ a.val := fun h => ha' (Fin.ext (by dsimp only; omega))
            simp [hne]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · rw [dif_neg ha]
          apply Finset.sum_eq_zero; intro a' _
          apply Finset.sum_eq_zero; intro b' _
          have hne : a'.val + 1 ≠ a.val := by omega
          simp [hne]
      rw [sub_mulVec, Pi.sub_apply, hterm2, hterm1]
      have hhw_pos : ∀ (m : ℕ) (x y : Fin (n + 1)),
          ∃ r : ℝ, 0 ≤ r ∧ hwVec n m (x, y) = (-1 : ℂ) ^ x.val * (r : ℂ) := by
        intro m x y
        by_cases hm : x.val + y.val = m
        · refine ⟨Real.sqrt (((Nat.factorial (n - x.val) : ℝ) * (Nat.factorial (n - y.val) : ℝ)) /
            ((Nat.factorial x.val : ℝ) * (Nat.factorial y.val : ℝ))), Real.sqrt_nonneg _, ?_⟩
          simp [hwVec, hm]
        · refine ⟨0, le_rfl, ?_⟩
          simp [hwVec, hm]
      rcases hhw_pos (k + 1) a b with ⟨r0, hr0, h0eq⟩
      rw [h0eq]
      have hsign_sq : star ((-1 : ℂ) ^ a.val) * (-1 : ℂ) ^ a.val = 1 := by
        rw [star_pow, show star (-1 : ℂ) = (-1 : ℂ) by simp, ← mul_pow]; simp
      have h1_nonneg : 0 ≤ (star ((-1 : ℂ) ^ a.val * (r0 : ℂ)) *
          (if hb : 0 < b.val then
            (Real.sqrt (((b.val - 1 : ℕ) + 1 : ℝ) * ((n : ℝ) - (b.val - 1 : ℕ))) : ℂ) *
              hwVec n k (a, ⟨b.val - 1, by omega⟩)
          else 0)).re := by
        split_ifs with hb
        · rcases hhw_pos k a ⟨b.val - 1, by omega⟩ with ⟨r2, hr2, h2eq⟩
          rw [h2eq]
          have hcalc : star ((-1 : ℂ) ^ a.val * (r0 : ℂ)) *
              ((Real.sqrt (((b.val - 1 : ℕ) + 1 : ℝ) * ((n : ℝ) - (b.val - 1 : ℕ))) : ℂ) *
                ((-1 : ℂ) ^ a.val * (r2 : ℂ))) =
              ((r0 * Real.sqrt (((b.val - 1 : ℕ) + 1 : ℝ) * ((n : ℝ) - (b.val - 1 : ℕ))) * r2 : ℝ) : ℂ) := by
            rw [star_mul', show star (r0 : ℂ) = (r0 : ℂ) from Complex.conj_ofReal r0]
            calc star ((-1 : ℂ) ^ a.val) * (r0 : ℂ) *
                  ((Real.sqrt _ : ℂ) * ((-1 : ℂ) ^ a.val * (r2 : ℂ)))
                = (star ((-1 : ℂ) ^ a.val) * (-1 : ℂ) ^ a.val) * ((r0 : ℂ) * (Real.sqrt _ : ℂ) * (r2 : ℂ)) := by ring
              _ = _ := by rw [hsign_sq, one_mul]; push_cast; ring
          rw [hcalc, Complex.ofReal_re]; positivity
        · simp
      have h2_nonneg : 0 ≤ (-(star ((-1 : ℂ) ^ a.val * (r0 : ℂ)) *
          (if ha : 0 < a.val then
            (Real.sqrt (((a.val - 1 : ℕ) + 1 : ℝ) * ((n : ℝ) - (a.val - 1 : ℕ))) : ℂ) *
              hwVec n k (⟨a.val - 1, by omega⟩, b)
          else 0))).re := by
        split_ifs with ha
        · rcases hhw_pos k ⟨a.val - 1, by omega⟩ b with ⟨r1, hr1, h1eq⟩
          rw [h1eq]
          have hsign_opp : -(star ((-1 : ℂ) ^ a.val) * (-1 : ℂ) ^ (a.val - 1)) = 1 := by
            rw [star_pow, show star (-1 : ℂ) = (-1 : ℂ) by simp]
            have ha_eq : a.val = (a.val - 1) + 1 := by omega
            have hpow : (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ (a.val - 1) * (-1 : ℂ) := by conv_lhs => rw [ha_eq]; rw [pow_succ]
            rw [hpow]
            rw [mul_right_comm, ← mul_pow]; simp
          have hcalc : -(star ((-1 : ℂ) ^ a.val * (r0 : ℂ)) *
              ((Real.sqrt (((a.val - 1 : ℕ) + 1 : ℝ) * ((n : ℝ) - (a.val - 1 : ℕ))) : ℂ) *
                ((-1 : ℂ) ^ (a.val - 1) * (r1 : ℂ)))) =
              ((r0 * Real.sqrt (((a.val - 1 : ℕ) + 1 : ℝ) * ((n : ℝ) - (a.val - 1 : ℕ))) * r1 : ℝ) : ℂ) := by
            rw [star_mul', show star (r0 : ℂ) = (r0 : ℂ) from Complex.conj_ofReal r0]
            calc -(star ((-1 : ℂ) ^ a.val) * (r0 : ℂ) *
                  ((Real.sqrt _ : ℂ) * ((-1 : ℂ) ^ (a.val - 1) * (r1 : ℂ))))
                = (-(star ((-1 : ℂ) ^ a.val) * (-1 : ℂ) ^ (a.val - 1))) *
                  ((r0 : ℂ) * (Real.sqrt _ : ℂ) * (r1 : ℂ)) := by ring
              _ = _ := by rw [hsign_opp, one_mul]; push_cast; ring
          rw [hcalc, Complex.ofReal_re]; positivity
        · simp
      rw [mul_sub, Complex.sub_re]
      rw [Complex.neg_re] at h2_nonneg
      linarith
    · simp [hwVec, hab]
  let p0 : Site2 n := (⟨0, by omega⟩, ⟨k + 1, by omega⟩)
  have hpos0 : 0 < (star (hwVec n (k + 1) p0) * ((kron 1 (SmMat n) - kron (SmMat n) 1) *ᵥ hwVec n k) p0).re := by
    have hhw0 : hwVec n (k + 1) p0 =
        (Real.sqrt (((Nat.factorial n : ℝ) * (Nat.factorial (n - (k + 1)) : ℝ)) /
          (Nat.factorial (k + 1) : ℝ)) : ℂ) := by
      simp [hwVec, p0]
    have hsm1_0 : (kron (SmMat n) 1 *ᵥ hwVec n k) p0 = 0 := by
      simp only [mulVec, dotProduct, kron, SmMat, SpMat, Matrix.of_apply, one_apply, p0,
        Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro a' _
      apply Finset.sum_eq_zero; intro b' _
      simp
    have hsm2_0 : (kron 1 (SmMat n) *ᵥ hwVec n k) p0 =
        (Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) : ℂ) *
          (Real.sqrt (((Nat.factorial n : ℝ) * (Nat.factorial (n - k) : ℝ)) /
            (Nat.factorial k : ℝ)) : ℂ) := by
      simp only [mulVec, dotProduct, kron, SmMat, SpMat, Matrix.of_apply, one_apply, p0,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n + 1))]
      · rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (n + 1))]
        · simp [hwVec]
        · intro b' _ hb'
          have hne : b'.val ≠ k := fun h => hb' (Fin.ext h)
          simp [hne]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _
        have hne : (0 : Fin (n + 1)) ≠ a' := fun h => ha' (Fin.ext (by simpa using congrArg Fin.val h.symm))
        simp [hne]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [sub_mulVec, Pi.sub_apply, hhw0, hsm2_0, hsm1_0, sub_zero]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    have hf1 : 0 < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hf2 : 0 < (Nat.factorial (n - (k + 1)) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hf3 : 0 < (Nat.factorial (k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hf4 : 0 < (Nat.factorial (n - k) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hf5 : 0 < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h3 : 0 < ((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) := by
      have hkn : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk
      have hsub : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr hkn
      positivity
    positivity
  intro hzero
  have hre := congrArg Complex.re hzero
  simp only [dotProduct, Complex.re_sum, Complex.zero_re] at hre
  have hsum_pos : 0 < ∑ x : Site2 n,
      (star (hwVec n (k + 1) x) * ((kron 1 (SmMat n) - kron (SmMat n) 1) *ᵥ hwVec n k) x).re :=
    Finset.sum_pos' (fun x _ => hreal_nonneg x) ⟨p0, Finset.mem_univ p0, hpos0⟩
  linarith

/-- Helper: adjoint identity `(star u) ⬝ᵥ (M *ᵥ v) = (star (Mᴴ *ᵥ u)) ⬝ᵥ v`. -/
lemma dotProduct_star_mulVec {α : Type*} [Fintype α] (M : Matrix α α ℂ) (u v : α → ℂ) :
    (fun i => star (u i)) ⬝ᵥ (M *ᵥ v) = (fun i => star ((Mᴴ *ᵥ u) i)) ⬝ᵥ v := by
  simp only [dotProduct, mulVec, conjTranspose_apply, star_sum, star_mul', star_star]
  calc ∑ i, star (u i) * ∑ j, M i j * v j
      = ∑ i, ∑ j, star (u i) * (M i j * v j) := by
          apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
    _ = ∑ j, ∑ i, star (u i) * (M i j * v j) := Finset.sum_comm
    _ = ∑ j, (∑ i, star (u i) * M i j) * v j := by
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    _ = ∑ j, (∑ i, M i j * star (u i)) * v j := by
          apply Finset.sum_congr rfl; intro j _; congr 1
          apply Finset.sum_congr rfl; intro i _; ring

/-- **Exact KRS Eigenvalue Ratio**: If `R_braid n w = ∑ j, lam j • pairProj n j`, then
for every `j` with `1 ≤ j ≤ n`:
`((j : ℂ) + w) * lam ⟨j - 1, _⟩ = ((j : ℂ) - w) * lam ⟨j, _⟩`. -/
theorem R_braid_eigenvalue_ratio (n : ℕ) (hn : 1 ≤ n) (w : ℂ)
    (lam : Fin (n + 1) → ℂ)
    (hspec : R_braid n w = ∑ j : Fin (n + 1), lam j • pairProj n j)
    (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ((j : ℂ) + w) * lam ⟨j - 1, by omega⟩ = ((j : ℂ) - w) * lam ⟨j, by omega⟩ := by
  let k : ℕ := n - j
  have hk_lt : k < n := by omega
  have hkn : k ≤ n := le_of_lt hk_lt
  have hk1n : k + 1 ≤ n := by omega
  have hR_hw : ∀ (m : Fin (n + 1)), R_braid n w *ᵥ hwVec n (n - m.val) = lam m • hwVec n (n - m.val) := by
    intro m
    rw [hspec, sum_mulVec, Finset.sum_eq_single m]
    · rw [smul_mulVec]
      have hcg : hwVec n (n - m.val) = cgVec n ⟨m, ⟨0, by omega⟩⟩ := by simp [cgVec]
      rw [hcg, pairProj_mulVec_cgVec]; simp
    · intro m' _ hm'
      rw [smul_mulVec]
      have hcg : hwVec n (n - m.val) = cgVec n ⟨m, ⟨0, by omega⟩⟩ := by simp [cgVec]
      rw [hcg, pairProj_mulVec_cgVec]; simp [hm', Ne.symm hm']
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hR_j : R_braid n w *ᵥ hwVec n k = lam ⟨j, by omega⟩ • hwVec n k := hR_hw ⟨j, by omega⟩
  have hR_herm_j1 : (R_braid n w)ᴴ *ᵥ hwVec n (k + 1) = star (lam ⟨j - 1, by omega⟩) • hwVec n (k + 1) := by
    have hRh : (R_braid n w)ᴴ = ∑ m : Fin (n + 1), star (lam m) • pairProj n m := by
      rw [hspec, conjTranspose_sum]
      apply Finset.sum_congr rfl; intro m _
      rw [conjTranspose_smul, pairProj_conjTranspose]
    rw [hRh, sum_mulVec, Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin (n + 1))]
    · rw [smul_mulVec]
      have heq : k + 1 = n - (j - 1) := by omega
      have hcg : hwVec n (k + 1) = cgVec n ⟨⟨j - 1, by omega⟩, ⟨0, by omega⟩⟩ := by simp [cgVec, heq]
      rw [hcg, pairProj_mulVec_cgVec]; simp
    · intro m' _ hm'
      rw [smul_mulVec]
      have heq : k + 1 = n - (j - 1) := by omega
      have hcg : hwVec n (k + 1) = cgVec n ⟨⟨j - 1, by omega⟩, ⟨0, by omega⟩⟩ := by simp [cgVec, heq]
      rw [hcg, pairProj_mulVec_cgVec]; simp [hm', Ne.symm hm']
    · intro h0; exact absurd (Finset.mem_univ _) h0
  let Sz1 : Matrix (Site2 n) (Site2 n) ℂ := kron (SzMat n) 1
  let Sz2 : Matrix (Site2 n) (Site2 n) ℂ := kron 1 (SzMat n)
  let Sm1 : Matrix (Site2 n) (Site2 n) ℂ := kron (SmMat n) 1
  let Sm2 : Matrix (Site2 n) (Site2 n) ℂ := kron 1 (SmMat n)
  let u : Site2 n → ℂ := hwVec n (k + 1)
  let v : Site2 n → ℂ := hwVec n k
  let D : ℂ := (fun p => star (u p)) ⬝ᵥ ((Sm2 - Sm1) *ᵥ v)
  -- Key sandwich evaluation: ⟨u | 2(Sz1 Sm2 - Sm1 Sz2) | v⟩ = j * D!
  have hSzSm : (fun p => star (u p)) ⬝ᵥ (((2 : ℂ) • (Sz1 * Sm2 - Sm1 * Sz2)) *ᵥ v) = (j : ℂ) * D := by
    rw [two_SzSm_identity n, add_mulVec, dotProduct_add]
    -- Second term: ⟨u | S2m * (Sz1 - Sz2) | v⟩ = ⟨S2p u | (Sz1 - Sz2) v⟩ = 0!
    have ht2 : (fun p => star (u p)) ⬝ᵥ ((S2m n * (Sz1 - Sz2)) *ᵥ v) = 0 := by
      rw [← mulVec_mulVec, dotProduct_star_mulVec, S2m_conjTranspose, S2p_mulVec_hwVec n (k + 1) hk1n]
      simp [dotProduct]
    -- First term: ⟨u | (S2z + 1) * (Sm2 - Sm1) | v⟩ = j * D!
    have hS2z_h : (S2z n + 1)ᴴ = S2z n + 1 := by
      simp [S2z, kron_conjTranspose, conjTranspose_add, SzMat_conjTranspose]
    have ht1 : (fun p => star (u p)) ⬝ᵥ (((S2z n + 1) * (Sm2 - Sm1)) *ᵥ v) = (j : ℂ) * D := by
      rw [← mulVec_mulVec, dotProduct_star_mulVec, hS2z_h, add_mulVec, one_mulVec,
        S2z_mulVec_hwVec n (k + 1) hk1n]
      have hj_eq : (((n - (k + 1) : ℕ) : ℂ) + 1) = (j : ℂ) := by
        have hnat : n - (k + 1) + 1 = j := by omega
        exact_mod_cast hnat
      have hu_eq : (((n - (k + 1) : ℕ) : ℂ) • u + u) = (j : ℂ) • u := by
        rw [← hj_eq, add_smul, one_smul]
      rw [hu_eq]
      simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_natCast,
        dotProduct, Finset.mul_sum, D]
      apply Finset.sum_congr rfl; intro p _; ring
    rw [ht1, ht2, add_zero]
  -- Now sandwich R_braid_krs_intertwine between star u and v!
  have hinter := R_braid_krs_intertwine n hn w
  have hsand := congrArg (fun M => (fun p => star (u p)) ⬝ᵥ (M *ᵥ v)) hinter
  -- Evaluate LHS of hsand:
  have hLHS : (fun p => star (u p)) ⬝ᵥ
      ((R_braid n w * (w • (Sm2 - Sm1) + (2 : ℂ) • (Sz1 * Sm2 - Sm1 * Sz2))) *ᵥ v) =
      lam ⟨j - 1, by omega⟩ * (w * D + (j : ℂ) * D) := by
    rw [← mulVec_mulVec, dotProduct_star_mulVec, hR_herm_j1]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', star_star, add_mulVec, smul_mulVec]
    have hpull : (fun i => lam ⟨j - 1, by omega⟩ * star (u i)) ⬝ᵥ
        (w • ((Sm2 - Sm1) *ᵥ v) + (2 : ℂ) • ((Sz1 * Sm2 - Sm1 * Sz2) *ᵥ v)) =
        lam ⟨j - 1, by omega⟩ * ((fun p => star (u p)) ⬝ᵥ
          (w • ((Sm2 - Sm1) *ᵥ v) + ((2 : ℂ) • (Sz1 * Sm2 - Sm1 * Sz2)) *ᵥ v)) := by
      simp only [dotProduct, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_mulVec, smul_eq_mul]
      apply Finset.sum_congr rfl; intro p _; ring
    rw [hpull, dotProduct_add, dotProduct_smul, smul_eq_mul, hSzSm]
  -- Evaluate RHS of hsand:
  have hRHS : (fun p => star (u p)) ⬝ᵥ
      (((-(w • (Sm2 - Sm1)) + (2 : ℂ) • (Sz1 * Sm2 - Sm1 * Sz2)) * R_braid n w) *ᵥ v) =
      lam ⟨j, by omega⟩ * (-(w * D) + (j : ℂ) * D) := by
    rw [← mulVec_mulVec, hR_j, mulVec_smul, dotProduct_smul, smul_eq_mul, add_mulVec,
      neg_mulVec, smul_mulVec, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul, hSzSm]
  rw [hLHS, hRHS] at hsand
  have hD_ne : D ≠ 0 := hwVec_Sm_diff_ne_zero n k hk_lt
  have hfac : (((j : ℂ) + w) * lam ⟨j - 1, by omega⟩ - ((j : ℂ) - w) * lam ⟨j, by omega⟩) * D = 0 := by
    linear_combination hsand
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hD_ne)

/-! ## 4. Top Eigenvalue `cXXX n w` and Exact Spectral Decomposition `R_braid n (-z) = cXXX n (-z) • R_xxx n z` -/

/-- Exact top (`j = n`) eigenvalue of `R_braid n w`:
`cXXX n w = ∏ b ∈ range n, ∏ a ∈ range n, (w - b + a + 1)`. -/
def cXXX (n : ℕ) (w : ℂ) : ℂ :=
  ∏ b ∈ Finset.range n, ∏ a ∈ Finset.range n, (w - (b : ℂ) + (a : ℂ) + 1)

/-- For any real `z ∈ (0, 1)`, `cXXX n (-z) ≠ 0` (since all roots of `cXXX n` are integers). -/
lemma cXXX_neg_real_ne_zero (n : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    cXXX n (-(z : ℂ)) ≠ 0 := by
  unfold cXXX
  rw [Finset.prod_ne_zero_iff]; intro b _
  rw [Finset.prod_ne_zero_iff]; intro a _ h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
    Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
  have hlt1 : ((a + 1 : ℤ) - (b : ℤ) : ℤ) < 1 := by
    have : (((a + 1 : ℤ) - (b : ℤ) : ℤ) : ℝ) < (1 : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hgt0 : (0 : ℤ) < ((a + 1 : ℤ) - (b : ℤ) : ℤ) := by
    have : ((0 : ℤ) : ℝ) < (((a + 1 : ℤ) - (b : ℤ) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- Action of `R_braid n w` on `|0, 0⟩` yields the top (`j = n`) eigenvalue `cXXX n w`. -/
lemma R_braid_top_eigenvalue (n : ℕ) (w : ℂ) (lam : Fin (n + 1) → ℂ)
    (hspec : R_braid n w = ∑ j : Fin (n + 1), lam j • pairProj n j) :
    lam ⟨n, Nat.lt_succ_self n⟩ = cXXX n w := by
  let p00 : Site2 n := (0, 0)
  have hhw0 : hwVec n 0 = ((Nat.factorial n : ℝ) : ℂ) • Pi.single p00 (1 : ℂ) := by
    ext p; rcases p with ⟨a, b⟩
    simp only [hwVec, Pi.smul_apply, Pi.single_apply, smul_eq_mul, p00]
    by_cases h : a.val + b.val = 0
    · have ha : a = 0 := Fin.ext (by change a.val = 0; omega)
      have hb : b = 0 := Fin.ext (by change b.val = 0; omega)
      subst ha; subst hb
      simp only [Fin.val_zero, add_zero, ↓reduceIte, pow_zero, one_mul, tsub_zero,
        Nat.factorial_zero, Nat.cast_one, mul_one, div_one, Prod.mk.injEq, and_self]
      rw [← sq, Real.sqrt_sq (Nat.cast_nonneg _)]
    · have hne : ¬ (a = 0 ∧ b = 0) := by rintro ⟨rfl, rfl⟩; exact h rfl
      simp [h, hne]
  have hspec_00 : (R_braid n w) p00 p00 = lam ⟨n, Nat.lt_succ_self n⟩ := by
    have hmul : R_braid n w *ᵥ hwVec n 0 = lam ⟨n, Nat.lt_succ_self n⟩ • hwVec n 0 := by
      rw [hspec, sum_mulVec, Finset.sum_eq_single (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))]
      · rw [smul_mulVec]
        have hcg : hwVec n 0 = cgVec n ⟨⟨n, Nat.lt_succ_self n⟩, ⟨0, by omega⟩⟩ := by simp [cgVec]
        rw [hcg, pairProj_mulVec_cgVec]; simp
      · intro m _ hm
        rw [smul_mulVec]
        have hcg : hwVec n 0 = cgVec n ⟨⟨n, Nat.lt_succ_self n⟩, ⟨0, by omega⟩⟩ := by simp [cgVec]
        rw [hcg, pairProj_mulVec_cgVec]; simp [Ne.symm hm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hhw0, mulVec_smul, smul_comm] at hmul
    have hfac_ne : ((Nat.factorial n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hsingle : R_braid n w *ᵥ Pi.single p00 (1 : ℂ) = lam ⟨n, Nat.lt_succ_self n⟩ • Pi.single p00 (1 : ℂ) :=
      smul_right_injective _ hfac_ne hmul
    simpa [mulVec_single] using congrFun hsingle p00
  have hsw_00 : (R_braid n w) p00 p00 = (R_phys n w) p00 p00 := by
    simp only [R_braid, mul_apply, swapOp, Matrix.of_apply, p00, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp
      · intro b _ hb; simp [hb, Ne.symm hb]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [ha, Ne.symm ha]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  let z0 : Qubits (2 * n) := fun _ => 0
  have hsym2_00 : ∀ x : Qubits (2 * n), symIso2 n x p00 = if x = z0 then 1 else 0 := by
    intro x
    simp only [symIso2, symIso, p00, Matrix.of_apply, Fin.val_zero, Nat.choose_zero_right,
      Nat.cast_one, Real.sqrt_one, div_one, Complex.ofReal_one]
    have hiff : (popcount (split2 x).1 = 0 ∧ popcount (split2 x).2 = 0) ↔ x = z0 := by
      constructor
      · rintro ⟨h1, h2⟩
        funext i
        by_cases hi : i.val < n
        · have h0 : (split2 x).1 ⟨i.val, hi⟩ ≠ 1 := by
            intro h1'
            have hpos : 0 < popcount (split2 x).1 :=
              Finset.card_pos.mpr ⟨⟨i.val, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩⟩
            omega
          simp only [split2] at h0
          change x i = 0
          generalize hv : x i = v; fin_cases v
          · rfl
          · exact absurd hv h0
        · have h0 : (split2 x).2 ⟨i.val - n, by omega⟩ ≠ 1 := by
            intro h1'
            have hpos : 0 < popcount (split2 x).2 :=
              Finset.card_pos.mpr ⟨⟨i.val - n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩⟩
            omega
          simp only [split2] at h0
          have hi_eq : (⟨n + (i.val - n), by omega⟩ : Fin (2 * n)) = i := Fin.ext (by dsimp only; omega)
          rw [hi_eq] at h0
          change x i = 0
          generalize hv : x i = v; fin_cases v
          · rfl
          · exact absurd hv h0
      · intro h; subst h
        constructor <;> (unfold popcount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; simp [split2, z0])
    by_cases hx : x = z0
    · have hp := hiff.mpr hx
      rw [if_pos hx, if_pos hp.1, if_pos hp.2, mul_one]
    · rw [if_neg hx]
      by_cases h1 : popcount (split2 x).1 = 0
      · have h2 : popcount (split2 x).2 ≠ 0 := fun h2 => hx (hiff.mp ⟨h1, h2⟩)
        simp [h1, h2]
      · simp [h1]
  have hphys_00 : (R_phys n w) p00 p00 =
      R_list2 (2 * n) (blockList (2 * n) 0 n (by omega)) (blockList (2 * n) n n (by omega)) w z0 z0 := by
    simp only [R_phys, mul_apply, conjTranspose_apply]
    simp_rw [hsym2_00]
    rw [Finset.sum_eq_single z0]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single z0]
      · simp
      · intro x _ hx; simp [hx]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro y _ hy; simp [hy]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hRpair_z0 : ∀ (a b : Fin (2 * n)) (t : ℂ),
      Rpair (2 * n) a b t *ᵥ Pi.single z0 (1 : ℂ) = (t + 1) • Pi.single z0 (1 : ℂ) := by
    intro a b t; ext x
    simp only [Rpair, add_mulVec, smul_mulVec, one_mulVec, mulVec, dotProduct, swapPair,
      Matrix.of_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsw : swapBits a b x = z0 ↔ x = z0 := by
      constructor
      · intro h; funext i
        have := congrFun h (if i = a then b else if i = b then a else i)
        simp only [swapBits, z0] at this
        by_cases h1 : i = a
        · subst h1
          by_cases h2 : i = b
          · subst h2; simpa using this
          · simpa [h2, Ne.symm h2] using this
        · by_cases h2 : i = b
          · subst h2; simpa [h1, Ne.symm h1] using this
          · simpa [h1, h2] using this
      · intro h; subst h; funext i; simp [swapBits, z0]
    by_cases hx : x = z0
    · subst hx; simp only [Matrix.add_apply, Matrix.smul_apply, one_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte, mul_one]; rw [if_pos (hsw.mpr rfl).symm]
    · have hne : z0 ≠ swapBits a b x := fun h => hx (hsw.mp h.symm)
      simp [hx, hne]
  have hR1_z0 : ∀ (As : List (Fin (2 * n))) (b : Fin (2 * n)) (t : ℂ),
      R_list1 (2 * n) As b t *ᵥ Pi.single z0 (1 : ℂ) =
      (∏ a ∈ Finset.range As.length, (t + (a : ℂ) + 1)) • Pi.single z0 (1 : ℂ) := by
    intro As
    induction As with
    | nil => intro b t; simp only [R_list1, List.length_nil, Finset.range_zero, Finset.prod_empty, one_smul, one_mulVec]
    | cons a As ih =>
      intro b t
      rw [R_list1, ← mulVec_mulVec, ih b (t + 1), mulVec_smul, hRpair_z0, smul_smul]
      congr 1
      simp only [List.length_cons]
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      congr 1
      apply Finset.prod_congr rfl; intro r _; ring
  have hR2_z0 : ∀ (As Bs : List (Fin (2 * n))) (t : ℂ),
      R_list2 (2 * n) As Bs t *ᵥ Pi.single z0 (1 : ℂ) =
      (∏ b ∈ Finset.range Bs.length, ∏ a ∈ Finset.range As.length, (t - (b : ℂ) + (a : ℂ) + 1)) •
        Pi.single z0 (1 : ℂ) := by
    intro As Bs
    induction Bs with
    | nil => intro t; simp only [R_list2, List.length_nil, Finset.range_zero, Finset.prod_empty, one_smul, one_mulVec]
    | cons b Bs ih =>
      intro t
      rw [R_list2, ← mulVec_mulVec, hR1_z0, mulVec_smul, ih (t - 1), smul_smul]
      congr 1
      simp only [List.length_cons]
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]; congr 1
      apply Finset.prod_congr rfl; intro r _
      apply Finset.prod_congr rfl; intro a _; ring
  have hmul_z0 := congrFun (hR2_z0 (blockList (2 * n) 0 n (by omega)) (blockList (2 * n) n n (by omega)) w) z0
  have hlen1 : (blockList (2 * n) 0 n (by omega)).length = n := by simp [blockList]
  have hlen2 : (blockList (2 * n) n n (by omega)).length = n := by simp [blockList]
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hlen1, hlen2] at hmul_z0
  rw [← hspec_00, hsw_00, hphys_00, hmul_z0]
  rfl

/-- Normalized physical rational XXX `R`-matrix on `Site2 n`:
`R_xxx n z = ∑ j : Fin (n + 1), (rhoXXX n j.val z : ℂ) • pairProj n j`. -/
def R_xxx (n : ℕ) (z : ℝ) : Matrix (Site2 n) (Site2 n) ℂ :=
  ∑ j : Fin (n + 1), (rhoXXX n j.val z : ℂ) • pairProj n j

/-- For all `n ≥ 1` and `z ∈ (0, 1)`: `R_braid n (-z) = cXXX n (-z) • R_xxx n z`. -/
theorem R_braid_eq_cXXX_mul_Rxxx (n : ℕ) (hn : 1 ≤ n) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    R_braid n (-(z : ℂ)) = cXXX n (-(z : ℂ)) • R_xxx n z := by
  rcases su2_invariant2_spectral_decomp n (R_braid n (-(z : ℂ))) (R_braid_su2_invariant n hn _)
    with ⟨lam, hspec⟩
  have htop : lam ⟨n, Nat.lt_succ_self n⟩ = cXXX n (-(z : ℂ)) :=
    R_braid_top_eigenvalue n _ lam hspec
  have hlam : ∀ (d : ℕ) (hd : d ≤ n),
      lam ⟨n - d, by omega⟩ = cXXX n (-(z : ℂ)) * (rhoXXX n (n - d) z : ℂ) := by
    intro d
    induction d with
    | zero => intro _; simp [htop, rhoXXX]
    | succ d ih =>
      intro hd
      have hratio := R_braid_eigenvalue_ratio n hn (-(z : ℂ)) lam hspec (n - d) (by omega) (by omega)
      have hih := ih (by omega)
      have hsub_eq : n - d - 1 = n - (d + 1) := by omega
      have hlam_eq : (⟨n - d - 1, by omega⟩ : Fin (n + 1)) = ⟨n - (d + 1), by omega⟩ := Fin.ext hsub_eq
      rw [hlam_eq, hih] at hratio
      have hden_ne : ((n - d : ℕ) : ℂ) + -(z : ℂ) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.natCast_re, Complex.neg_re, Complex.ofReal_re,
          Complex.zero_re] at hre
        have h1 : (1 : ℝ) ≤ ((n - d : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - d by omega)
        linarith
      have hrho_step : rhoXXX n (n - (d + 1)) z =
          (((n - d : ℕ) : ℝ) + z) / (((n - d : ℕ) : ℝ) - z) * rhoXXX n (n - d) z := by
        unfold rhoXXX
        have hIco : Finset.Ico (n - (d + 1) + 1) (n + 1) = insert (n - d) (Finset.Ico (n - d + 1) (n + 1)) := by
          ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.prod_insert]
        simp only [Finset.mem_Ico]; omega
      have hden_r : (((n - d : ℕ) : ℂ) - (z : ℂ)) ≠ 0 := by simpa [sub_eq_add_neg] using hden_ne
      have hstep_c : (((n - d : ℕ) : ℂ) - (z : ℂ)) * (rhoXXX n (n - (d + 1)) z : ℂ) =
          (((n - d : ℕ) : ℂ) + (z : ℂ)) * (rhoXXX n (n - d) z : ℂ) := by
        rw [hrho_step]; push_cast; field_simp [hden_r]
      have hhr : (((n - d : ℕ) : ℂ) - (z : ℂ)) * lam ⟨n - (d + 1), by omega⟩ =
          (((n - d : ℕ) : ℂ) - (z : ℂ)) * (cXXX n (-(z : ℂ)) * (rhoXXX n (n - (d + 1)) z : ℂ)) := by
        calc (((n - d : ℕ) : ℂ) - (z : ℂ)) * lam ⟨n - (d + 1), by omega⟩
            = (((n - d : ℕ) : ℂ) + -(z : ℂ)) * lam ⟨n - (d + 1), by omega⟩ := by ring
          _ = (((n - d : ℕ) : ℂ) - -(z : ℂ)) * (cXXX n (-(z : ℂ)) * (rhoXXX n (n - d) z : ℂ)) := hratio
          _ = cXXX n (-(z : ℂ)) * ((((n - d : ℕ) : ℂ) + (z : ℂ)) * (rhoXXX n (n - d) z : ℂ)) := by ring
          _ = cXXX n (-(z : ℂ)) * ((((n - d : ℕ) : ℂ) - (z : ℂ)) * (rhoXXX n (n - (d + 1)) z : ℂ)) := by rw [← hstep_c]
          _ = _ := by ring
      exact mul_left_cancel₀ hden_r hhr
  rw [hspec, R_xxx, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro j _
  have hj_eq : j = ⟨n - (n - j.val), by omega⟩ := Fin.ext (by dsimp only; omega)
  have hval := hlam (n - j.val) (Nat.sub_le n j.val)
  have hsub : n - (n - j.val) = j.val := by omega
  rw [hj_eq, hval, smul_smul]

/-- **Braided YBE for `R_xxx n`** on `(0, 1/4)`. -/
theorem R_xxx_ybe_pos (n : ℕ) (hn : 1 ≤ n) {s z : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1 / 4) (hz0 : 0 < z) (hz1 : z < 1 / 4) :
    embed12 n (R_xxx n s) * embed23 n (R_xxx n (s + z)) * embed12 n (R_xxx n z) =
    embed23 n (R_xxx n z) * embed12 n (R_xxx n (s + z)) * embed23 n (R_xxx n s) := by
  have hybe := R_braid_ybe n (-(s + z : ℝ) : ℂ) (-(z : ℂ))
  have hsub : (-(s + z : ℝ) : ℂ) - (-(z : ℂ)) = (-(s : ℝ) : ℂ) := by push_cast; ring
  rw [hsub] at hybe
  have h1 := R_braid_eq_cXXX_mul_Rxxx n hn hs0 (by linarith)
  have h2 := R_braid_eq_cXXX_mul_Rxxx n hn (by linarith : 0 < s + z) (by linarith : s + z < 1)
  have h3 := R_braid_eq_cXXX_mul_Rxxx n hn hz0 (by linarith)
  have hem12_smul : ∀ (c : ℂ) (M : Matrix (Site2 n) (Site2 n) ℂ),
      embed12 n (c • M) = c • embed12 n M := by
    intro c M; ext p q; simp [embed12]
  have hem23_smul : ∀ (c : ℂ) (M : Matrix (Site2 n) (Site2 n) ℂ),
      embed23 n (c • M) = c • embed23 n M := by
    intro c M; ext p q; simp [embed23]
  rw [h1, h2, h3, hem12_smul, hem23_smul, hem12_smul, hem23_smul, hem12_smul, hem23_smul] at hybe
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at hybe
  have hne : cXXX n (-(z : ℂ)) * (cXXX n (-((s + z : ℝ) : ℂ)) * cXXX n (-(s : ℂ))) ≠ 0 :=
    mul_ne_zero (cXXX_neg_real_ne_zero n hz0 (by linarith))
      (mul_ne_zero (cXXX_neg_real_ne_zero n (by linarith) (by linarith))
        (cXXX_neg_real_ne_zero n hs0 (by linarith)))
  have hybe' :
      (cXXX n (-(z : ℂ)) * (cXXX n (-((s + z : ℝ) : ℂ)) * cXXX n (-(s : ℂ)))) •
        (embed12 n (R_xxx n s) * embed23 n (R_xxx n (s + z)) * embed12 n (R_xxx n z)) =
      (cXXX n (-(z : ℂ)) * (cXXX n (-((s + z : ℝ) : ℂ)) * cXXX n (-(s : ℂ)))) •
        (embed23 n (R_xxx n z) * embed12 n (R_xxx n (s + z)) * embed23 n (R_xxx n s)) := by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hybe
  exact smul_right_injective _ hne hybe'

/-! ## 5. Unconditional Physical Sufficiency of Family III (`physicalRC_familyIII`) -/

/-- Exact 3rd-order Taylor expansion of `rhoXXX n j z` on `[0, 1/2]` with `O(z⁴)` remainder
and unitary 2nd-order coefficient `c₂ = c₁² / 2`. -/
lemma rhoXXX_taylor3 (n j : ℕ) (hjn : j ≤ n) :
    ∃ (r3 : ℝ) (C : ℝ), 0 ≤ C ∧
      ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 →
        |rhoXXX n j z - (1 + (2 * (harmonic n - harmonic j)) * z +
          ((2 * (harmonic n - harmonic j)) ^ 2 / 2) * z ^ 2 + (r3 / 6) * z ^ 3)| ≤ C * z ^ 4 := by
  have hprod_step : ∀ (a1 a3 b1 b3 Ca Cb : ℝ), 0 ≤ Ca → 0 ≤ Cb →
      ∀ (f g : ℝ → ℝ),
        (∀ z, 0 ≤ z → z ≤ 1 / 2 → |f z - (1 + a1 * z + (a1 ^ 2 / 2) * z ^ 2 + (a3 / 6) * z ^ 3)| ≤ Ca * z ^ 4) →
        (∀ z, 0 ≤ z → z ≤ 1 / 2 → |g z - (1 + b1 * z + (b1 ^ 2 / 2) * z ^ 2 + (b3 / 6) * z ^ 3)| ≤ Cb * z ^ 4) →
        ∃ (c3 C : ℝ), 0 ≤ C ∧
          ∀ z, 0 ≤ z → z ≤ 1 / 2 →
            |f z * g z - (1 + (a1 + b1) * z + ((a1 + b1) ^ 2 / 2) * z ^ 2 + (c3 / 6) * z ^ 3)| ≤ C * z ^ 4 := by
    intro a1 a3 b1 b3 Ca Cb hCa hCb f g hf hg
    let c3 : ℝ := a3 + b3 + 3 * a1 * b1 * (a1 + b1)
    let Pa : ℝ → ℝ := fun z => 1 + a1 * z + (a1 ^ 2 / 2) * z ^ 2 + (a3 / 6) * z ^ 3
    let Pb : ℝ → ℝ := fun z => 1 + b1 * z + (b1 ^ 2 / 2) * z ^ 2 + (b3 / 6) * z ^ 3
    let Pc : ℝ → ℝ := fun z => 1 + (a1 + b1) * z + ((a1 + b1) ^ 2 / 2) * z ^ 2 + (c3 / 6) * z ^ 3
    let q0 : ℝ := a1 ^ 2 * b1 ^ 2 / 4 + a1 * b3 / 6 + a3 * b1 / 6
    let q1 : ℝ := a1 ^ 2 * b3 / 12 + a3 * b1 ^ 2 / 12
    let q2 : ℝ := a3 * b3 / 36
    have hpoly : ∀ z : ℝ, Pa z * Pb z - Pc z = z ^ 4 * (q0 + q1 * z + q2 * z ^ 2) := by
      intro z; dsimp only [Pa, Pb, Pc, c3, q0, q1, q2]; ring
    let Ma : ℝ := 1 + |a1| + a1 ^ 2 / 2 + |a3| / 6 + Ca
    let Mb : ℝ := 1 + |b1| + b1 ^ 2 / 2 + |b3| / 6 + Cb
    let C : ℝ := Ma * Cb + Mb * Ca + (|q0| + |q1| + |q2|)
    refine ⟨c3, C, by positivity, ?_⟩
    intro z hz0 hz1
    have hz_le1 : z ≤ 1 := by linarith
    have hz2_le1 : z ^ 2 ≤ 1 := by nlinarith
    have hz3_le1 : z ^ 3 ≤ 1 := by nlinarith
    have hz4_le1 : z ^ 4 ≤ 1 := by nlinarith
    have hPa_bd : |Pa z| ≤ 1 + |a1| + a1 ^ 2 / 2 + |a3| / 6 := by
      dsimp only [Pa]
      have t1 := abs_add_le ((1 : ℝ) + a1 * z + a1 ^ 2 / 2 * z ^ 2) (a3 / 6 * z ^ 3)
      have t2 := abs_add_le ((1 : ℝ) + a1 * z) (a1 ^ 2 / 2 * z ^ 2)
      have t3 := abs_add_le (1 : ℝ) (a1 * z)
      have h2 : |a1 * z| ≤ |a1| := by rw [abs_mul, abs_of_nonneg hz0]; nlinarith [abs_nonneg a1]
      have h3 : |a1 ^ 2 / 2 * z ^ 2| ≤ a1 ^ 2 / 2 := by
        rw [abs_of_nonneg (by positivity)]; simpa using mul_le_mul_of_nonneg_left hz2_le1 (show 0 ≤ a1 ^ 2 / 2 by positivity)
      have h4 : |a3 / 6 * z ^ 3| ≤ |a3| / 6 := by
        rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_nonneg (by positivity : 0 ≤ z ^ 3)]
        simpa using mul_le_mul_of_nonneg_left hz3_le1 (show 0 ≤ |a3| / 6 by positivity)
      simp only [abs_one] at t3; linarith
    have hPb_bd : |Pb z| ≤ Mb := by
      dsimp only [Pb, Mb]
      have t1 := abs_add_le ((1 : ℝ) + b1 * z + b1 ^ 2 / 2 * z ^ 2) (b3 / 6 * z ^ 3)
      have t2 := abs_add_le ((1 : ℝ) + b1 * z) (b1 ^ 2 / 2 * z ^ 2)
      have t3 := abs_add_le (1 : ℝ) (b1 * z)
      have h2 : |b1 * z| ≤ |b1| := by rw [abs_mul, abs_of_nonneg hz0]; nlinarith [abs_nonneg b1]
      have h3 : |b1 ^ 2 / 2 * z ^ 2| ≤ b1 ^ 2 / 2 := by
        rw [abs_of_nonneg (by positivity)]; simpa using mul_le_mul_of_nonneg_left hz2_le1 (show 0 ≤ b1 ^ 2 / 2 by positivity)
      have h4 : |b3 / 6 * z ^ 3| ≤ |b3| / 6 := by
        rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_nonneg (by positivity : 0 ≤ z ^ 3)]
        simpa using mul_le_mul_of_nonneg_left hz3_le1 (show 0 ≤ |b3| / 6 by positivity)
      simp only [abs_one] at t3; linarith
    have hf_bd : |f z| ≤ Ma := by
      have hfz := hf z hz0 hz1
      have htri : |f z| ≤ |f z - Pa z| + |Pa z| := by
        simpa [sub_add_cancel] using abs_add_le (f z - Pa z) (Pa z)
      dsimp only [Ma]; nlinarith
    have hq_bd : |q0 + q1 * z + q2 * z ^ 2| ≤ |q0| + |q1| + |q2| := by
      have h1 : |q0 + q1 * z + q2 * z ^ 2| ≤ |q0| + |q1 * z| + |q2 * z ^ 2| := by
        linarith [abs_add_le (q0 + q1 * z) (q2 * z ^ 2), abs_add_le q0 (q1 * z)]
      have h2 : |q1 * z| ≤ |q1| := by rw [abs_mul, abs_of_nonneg hz0]; nlinarith [abs_nonneg q1]
      have h3 : |q2 * z ^ 2| ≤ |q2| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg z)]; nlinarith [abs_nonneg q2]
      linarith
    have hsplit : f z * g z - Pc z = f z * (g z - Pb z) + (f z - Pa z) * Pb z + (Pa z * Pb z - Pc z) := by ring
    rw [hsplit, hpoly]
    have htri : |f z * (g z - Pb z) + (f z - Pa z) * Pb z + z ^ 4 * (q0 + q1 * z + q2 * z ^ 2)| ≤
        |f z * (g z - Pb z)| + |(f z - Pa z) * Pb z| + |z ^ 4 * (q0 + q1 * z + q2 * z ^ 2)| := by
      linarith [abs_add_le (f z * (g z - Pb z) + (f z - Pa z) * Pb z) (z ^ 4 * (q0 + q1 * z + q2 * z ^ 2)),
        abs_add_le (f z * (g z - Pb z)) ((f z - Pa z) * Pb z)]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ z ^ 4)] at htri
    have hg' := hg z hz0 hz1
    have hf' := hf z hz0 hz1
    have h1 : |f z| * |g z - Pb z| ≤ Ma * (Cb * z ^ 4) :=
      mul_le_mul hf_bd hg' (abs_nonneg _) (by positivity)
    have h2 : |f z - Pa z| * |Pb z| ≤ (Ca * z ^ 4) * Mb :=
      mul_le_mul hf' hPb_bd (abs_nonneg _) (by positivity)
    have h3 : z ^ 4 * |q0 + q1 * z + q2 * z ^ 2| ≤ z ^ 4 * (|q0| + |q1| + |q2|) :=
      mul_le_mul_of_nonneg_left hq_bd (by positivity)
    dsimp only [C]; linarith
  have hind : ∀ (d : ℕ) (hd : d ≤ n),
      ∃ (r3 C : ℝ), 0 ≤ C ∧
        ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 →
          |rhoXXX n (n - d) z - (1 + (2 * (harmonic n - harmonic (n - d))) * z +
            ((2 * (harmonic n - harmonic (n - d))) ^ 2 / 2) * z ^ 2 + (r3 / 6) * z ^ 3)| ≤ C * z ^ 4 := by
    intro d
    induction d with
    | zero => intro _; refine ⟨0, 0, le_rfl, ?_⟩; intro z _ _; simp [rhoXXX]
    | succ d ih =>
      intro hd
      rcases ih (by omega) with ⟨b3, Cb, hCb, hg⟩
      let r : ℕ := n - d
      have hr1 : 1 ≤ r := by omega
      have hrr : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
      have hr_ne : (r : ℝ) ≠ 0 := by linarith
      have hf : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 →
          |((r : ℝ) + z) / ((r : ℝ) - z) - (1 + (2 / (r : ℝ)) * z +
            ((2 / (r : ℝ)) ^ 2 / 2) * z ^ 2 + ((12 / (r : ℝ) ^ 3) / 6) * z ^ 3)| ≤ (4 / (r : ℝ) ^ 3) * z ^ 4 := by
        intro z hz0 hz1
        have hrz : (1 / 2 : ℝ) ≤ (r : ℝ) - z := by linarith
        have hrz_ne : (r : ℝ) - z ≠ 0 := by linarith
        have hid : ((r : ℝ) + z) / ((r : ℝ) - z) - (1 + (2 / (r : ℝ)) * z +
            ((2 / (r : ℝ)) ^ 2 / 2) * z ^ 2 + ((12 / (r : ℝ) ^ 3) / 6) * z ^ 3) =
            2 * z ^ 4 / ((r : ℝ) ^ 3 * ((r : ℝ) - z)) := by
          field_simp [hr_ne, hrz_ne]; ring
        rw [hid, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        have hmul : (4 / (r : ℝ) ^ 3) * z ^ 4 * ((r : ℝ) ^ 3 * ((r : ℝ) - z)) =
            4 * ((r : ℝ) - z) * z ^ 4 := by field_simp [hr_ne]
        rw [hmul]
        nlinarith [pow_nonneg hz0 4]
      rcases hprod_step (2 / (r : ℝ)) (12 / (r : ℝ) ^ 3)
          (2 * (harmonic n - harmonic r)) b3 (4 / (r : ℝ) ^ 3) Cb (by positivity) hCb
          (fun z => ((r : ℝ) + z) / ((r : ℝ) - z)) (rhoXXX n r) hf hg with ⟨c3, C, hC, hfg⟩
      refine ⟨c3, C, hC, ?_⟩
      intro z hz0 hz1
      have hrho_eq : rhoXXX n (n - (d + 1)) z = (((r : ℝ) + z) / ((r : ℝ) - z)) * rhoXXX n r z := by
        unfold rhoXXX
        have hIco : Finset.Ico (n - (d + 1) + 1) (n + 1) = insert r (Finset.Ico (r + 1) (n + 1)) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert, r]; omega
        rw [hIco, Finset.prod_insert]
        simp only [Finset.mem_Ico]; omega
      have hharm : 2 / (r : ℝ) + 2 * (harmonic n - harmonic r) =
          2 * (harmonic n - harmonic (n - (d + 1))) := by
        have hstep : harmonic r = harmonic (n - (d + 1)) + 1 / (r : ℝ) := by
          have hr_eq : r = (n - (d + 1)) + 1 := by omega
          conv_lhs => rw [hr_eq]
          unfold harmonic
          rw [Finset.sum_range_succ]
          congr 1; congr 1; exact_mod_cast hr_eq.symm
        rw [hstep]; ring
      rw [hrho_eq, ← hharm]
      exact hfg z hz0 hz1
  have hsub : n - (n - j) = j := by omega
  simpa only [hsub] using hind (n - j) (Nat.sub_le n j)

/-- Pure associative-`ℝ`-algebraic single-variable `s³` expansion of the braided YBE at `(s, 2s, s)`:
for `P_X(u) = 1 + u • X + (u²/2) • X² + (u³/6) • rX`, we have
`P_A(s) P_B(2s) P_A(s) - P_B(s) P_A(2s) P_B(s) = (2 s³) • ybeS2ZCoeff A B rA rB + s⁴ • Q(s)`. -/
lemma ybe_s3_expansion {R : Type*} [Ring R] [Algebra ℝ R] (A B rA rB : R) :
    ∃ Q : ℕ → R,
      ∀ s : ℝ,
        let pA (u : ℝ) : R := 1 + u • A + (u ^ 2 / 2) • (A * A) + (u ^ 3 / 6) • rA
        let pB (u : ℝ) : R := 1 + u • B + (u ^ 2 / 2) • (B * B) + (u ^ 3 / 6) • rB
        pA s * pB (2 * s) * pA s - pB s * pA (2 * s) * pB s =
          (2 * s ^ 3) • ybeS2ZCoeff A B rA rB +
          (s ^ 4) • (∑ m ∈ Finset.range 6, (s ^ m) • Q m) := by
  let cA : ℕ → R
    | 0 => 1
    | 1 => A
    | 2 => (1 / 2 : ℝ) • (A * A)
    | 3 => (1 / 6 : ℝ) • rA
    | _ => 0
  let cB : ℕ → R
    | 0 => 1
    | 1 => B
    | 2 => (1 / 2 : ℝ) • (B * B)
    | 3 => (1 / 6 : ℝ) • rB
    | _ => 0
  let T (i j k : ℕ) : R :=
    ((2 : ℝ) ^ j) • (cA i * cB j * cA k - cB i * cA j * cB k)
  let S (m : ℕ) : R :=
    ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, ∑ k ∈ Finset.range 4,
      if i + j + k = m then T i j k else 0
  have hS0 : S 0 = 0 := by simp [S, T, cA, cB, Finset.sum_range_succ]
  have hS1 : S 1 = 0 := by
    simp only [S, T, cA, cB, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num; module
  have hS2 : S 2 = 0 := by
    simp only [S, T, cA, cB, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub, smul_add, smul_smul,
      one_mul, mul_one]
    norm_num; module
  have hS3 : S 3 = (2 : ℝ) • ybeS2ZCoeff A B rA rB := by
    simp only [S, T, cA, cB, ybeS2ZCoeff, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub, smul_add, smul_smul,
      one_mul, mul_one, sq, pow_succ, pow_zero, mul_assoc]
    norm_num; module
  refine ⟨fun m => S (m + 4), ?_⟩
  intro s
  dsimp only
  have hpA : 1 + s • A + (s ^ 2 / 2) • (A * A) + (s ^ 3 / 6) • rA =
      ∑ i ∈ Finset.range 4, (s ^ i) • cA i := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cA, pow_zero, one_smul,
      pow_one, smul_smul]; congr 1 <;> (congr 1; ring)
  have hpB : 1 + s • B + (s ^ 2 / 2) • (B * B) + (s ^ 3 / 6) • rB =
      ∑ i ∈ Finset.range 4, (s ^ i) • cB i := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cB, pow_zero, one_smul,
      pow_one, smul_smul]; congr 1 <;> (congr 1; ring)
  have hpA2 : 1 + (2 * s) • A + ((2 * s) ^ 2 / 2) • (A * A) + ((2 * s) ^ 3 / 6) • rA =
      ∑ j ∈ Finset.range 4, (s ^ j) • (((2 : ℝ) ^ j) • cA j) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cA, pow_zero, one_smul,
      pow_one, smul_smul]
    have h1 : 2 * s = s * 2 := by ring
    have h2 : (2 * s) ^ 2 / 2 = s ^ 2 * 2 ^ 2 * (1 / 2) := by ring
    have h3 : (2 * s) ^ 3 / 6 = s ^ 3 * 2 ^ 3 * (1 / 6) := by ring
    rw [h3, h2, h1, one_mul, one_smul]
  have hpB2 : 1 + (2 * s) • B + ((2 * s) ^ 2 / 2) • (B * B) + ((2 * s) ^ 3 / 6) • rB =
      ∑ j ∈ Finset.range 4, (s ^ j) • (((2 : ℝ) ^ j) • cB j) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cB, pow_zero, one_smul,
      pow_one, smul_smul]
    have h1 : 2 * s = s * 2 := by ring
    have h2 : (2 * s) ^ 2 / 2 = s ^ 2 * 2 ^ 2 * (1 / 2) := by ring
    have h3 : (2 * s) ^ 3 / 6 = s ^ 3 * 2 ^ 3 * (1 / 6) := by ring
    rw [h3, h2, h1, one_mul, one_smul]
  rw [hpA, hpB, hpA2, hpB2]
  have hexp :
      (∑ i ∈ Finset.range 4, (s ^ i) • cA i) * (∑ j ∈ Finset.range 4, (s ^ j) • (((2 : ℝ) ^ j) • cB j)) *
        (∑ k ∈ Finset.range 4, (s ^ k) • cA k) -
      (∑ i ∈ Finset.range 4, (s ^ i) • cB i) * (∑ j ∈ Finset.range 4, (s ^ j) • (((2 : ℝ) ^ j) • cA j)) *
        (∑ k ∈ Finset.range 4, (s ^ k) • cB k) =
      ∑ m ∈ Finset.range 10, (s ^ m) • S m := by
    have hmul3 : ∀ (f g h : ℕ → R),
        (∑ i ∈ Finset.range 4, f i) * (∑ j ∈ Finset.range 4, g j) * (∑ k ∈ Finset.range 4, h k) =
        ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, ∑ k ∈ Finset.range 4, f i * g j * h k := by
      intro f g h
      have h12 : (∑ i ∈ Finset.range 4, f i) * (∑ j ∈ Finset.range 4, g j) =
          ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4, f i * g j := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      rw [h12, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
    rw [hmul3, hmul3, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    simp only [S, Finset.smul_sum]
    symm
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i hi
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j hj
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k hk
    have hlt : i + j + k < 10 := by simp only [Finset.mem_range] at hi hj hk; omega
    rw [Finset.sum_eq_single (i + j + k)]
    · simp only [↓reduceIte, T, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub, smul_smul]
      have hpow : s ^ (i + j + k) * 2 ^ j = s ^ k * (s ^ j * 2 ^ j * s ^ i) := by rw [pow_add, pow_add]; ring
      rw [← hpow]
    · intro m _ hm; simp [Ne.symm hm]
    · intro h0; exact absurd (Finset.mem_range.mpr hlt) h0
  rw [hexp]
  have hsplit10 : (∑ m ∈ Finset.range 10, (s ^ m) • S m) =
      ((s ^ 0) • S 0 + (s ^ 1) • S 1 + (s ^ 2) • S 2 + (s ^ 3) • S 3) +
      ∑ m ∈ Finset.range 6, (s ^ (m + 4)) • S (m + 4) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; abel
  rw [hsplit10, hS0, hS1, hS2, hS3]
  simp only [smul_zero, add_zero, zero_add, smul_smul, Finset.smul_sum]
  congr 1
  · rw [mul_comm]
  · apply Finset.sum_congr rfl; intro m _; rw [pow_add, mul_comm (s ^ m)]

set_option maxHeartbeats 800000 in
/-- **Unconditional Physical Sufficiency of Family III (Rational XXX / Takhtajan–Babujian)**:
For ALL `n ≥ 1`, the physical spin-`S` rational XXX Hamiltonian `∑ j, familyIII n j • pairProj n j`
satisfies the full physical Reshetikhin condition `PhysicalRC n` on `V_S^{\otimes 3}`! -/
theorem physicalRC_familyIII (n : ℕ) (hn : 1 ≤ n) :
    PhysicalRC n (∑ j : Fin (n + 1), (familyIII n j : ℂ) • pairProj n j) := by
  have hchoice : ∀ j : Fin (n + 1), ∃ r3 C : ℝ, 0 ≤ C ∧
      ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 →
        |rhoXXX n j.val z - (1 + (2 * (harmonic n - harmonic j.val)) * z +
          ((2 * (harmonic n - harmonic j.val)) ^ 2 / 2) * z ^ 2 + (r3 / 6) * z ^ 3)| ≤ C * z ^ 4 :=
    fun j => rhoXXX_taylor3 n j.val (Nat.lt_succ_iff.mp j.isLt)
  choose r3f Cf hCf hbd using hchoice
  let h1 : Matrix (Site2 n) (Site2 n) ℂ :=
    ∑ j : Fin (n + 1), ((2 * (harmonic n - harmonic j.val) : ℝ) : ℂ) • pairProj n j
  let r3op : Matrix (Site2 n) (Site2 n) ℂ :=
    ∑ j : Fin (n + 1), ((r3f j : ℝ) : ℂ) • pairProj n j
  have hh1_sq : h1 * h1 =
      ∑ j : Fin (n + 1), (((2 * (harmonic n - harmonic j.val)) ^ 2 : ℝ) : ℂ) • pairProj n j := by
    dsimp only [h1]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pairProj_sq]; push_cast; rw [sq]
    · intro k _ hk; rw [Matrix.smul_mul, Matrix.mul_smul, pairProj_orth n (Ne.symm hk), smul_zero, smul_zero]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  let A : Matrix (Site3 n) (Site3 n) ℂ := embed12 n h1
  let B : Matrix (Site3 n) (Site3 n) ℂ := embed23 n h1
  let rA : Matrix (Site3 n) (Site3 n) ℂ := embed12 n r3op
  let rB : Matrix (Site3 n) (Site3 n) ℂ := embed23 n r3op
  let poly2 (z : ℝ) : Matrix (Site2 n) (Site2 n) ℂ :=
    1 + z • h1 + (z ^ 2 / 2) • (h1 * h1) + (z ^ 3 / 6) • r3op
  let poly3 (X rX : Matrix (Site3 n) (Site3 n) ℂ) (z : ℝ) : Matrix (Site3 n) (Site3 n) ℂ :=
    1 + z • X + (z ^ 2 / 2) • (X * X) + (z ^ 3 / 6) • rX
  have hreal_smul : ∀ (c : ℝ) (M : Matrix (Site2 n) (Site2 n) ℂ), c • M = (c : ℂ) • M := by
    intro c M; ext p q; simp [Complex.real_smul]
  let M2 : ℝ := ∑ j : Fin (n + 1), Cf j * ∑ p : Site2 n, ∑ q : Site2 n, ‖pairProj n j p q‖
  have hM2_nonneg : 0 ≤ M2 := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hCf j) (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => norm_nonneg _)
  have hRxxx_err : ∀ (z : ℝ), 0 ≤ z → z ≤ 1 / 2 → ∀ p q : Site2 n,
      ‖(R_xxx n z - poly2 z) p q‖ ≤ M2 * z ^ 4 := by
    intro z hz0 hz1 p q
    have hdiff : R_xxx n z - poly2 z =
        ∑ j : Fin (n + 1),
          ((rhoXXX n j.val z - (1 + (2 * (harmonic n - harmonic j.val)) * z +
            ((2 * (harmonic n - harmonic j.val)) ^ 2 / 2) * z ^ 2 + (r3f j / 6) * z ^ 3) : ℝ) : ℂ) •
          pairProj n j := by
      dsimp only [R_xxx, poly2]
      rw [hreal_smul z, hreal_smul (z ^ 2 / 2), hreal_smul (z ^ 3 / 6), ← pairProj_sum n, hh1_sq]
      simp only [h1, r3op, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [smul_smul, smul_smul, smul_smul]
      nth_rw 2 [← one_smul ℂ (pairProj n j)]
      rw [← add_smul, ← add_smul, ← add_smul, ← sub_smul]
      congr 1; push_cast; ring
    rw [hdiff, Matrix.sum_apply]
    calc ‖∑ j : Fin (n + 1), (((rhoXXX n j.val z - _) : ℝ) : ℂ) * pairProj n j p q‖
        ≤ ∑ j : Fin (n + 1), ‖(((rhoXXX n j.val z - _) : ℝ) : ℂ) * pairProj n j p q‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin (n + 1), (Cf j * z ^ 4) * (∑ p' : Site2 n, ∑ q' : Site2 n, ‖pairProj n j p' q'‖) := by
          apply Finset.sum_le_sum; intro j _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 : ‖pairProj n j p q‖ ≤ ∑ p' : Site2 n, ∑ q' : Site2 n, ‖pairProj n j p' q'‖ := by
            have hp : ‖pairProj n j p q‖ ≤ ∑ q' : Site2 n, ‖pairProj n j p q'‖ :=
              Finset.single_le_sum (fun q' _ => norm_nonneg _) (Finset.mem_univ q)
            have hp2 : (∑ q' : Site2 n, ‖pairProj n j p q'‖) ≤
                ∑ p' : Site2 n, ∑ q' : Site2 n, ‖pairProj n j p' q'‖ :=
              Finset.single_le_sum (fun p' _ => Finset.sum_nonneg fun q' _ => norm_nonneg _) (Finset.mem_univ p)
            linarith
          exact mul_le_mul (hbd j z hz0 hz1) h1 (norm_nonneg _) (mul_nonneg (hCf j) (by positivity))
      _ = M2 * z ^ 4 := by
          dsimp only [M2]; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
  have hem12_poly : ∀ z : ℝ, embed12 n (poly2 z) = poly3 A rA z := by
    intro z
    have h12_1 : embed12 n 1 = 1 := by
      ext p q; simp only [embed12, one_apply, Matrix.of_apply]
      by_cases h : p = q
      · subst h; simp
      · rw [if_neg h]; by_cases h2 : p.2.2 = q.2.2
        · rw [if_pos h2, if_neg]; intro h12; exact h (Prod.ext (Prod.mk.inj h12).1 (Prod.ext (Prod.mk.inj h12).2 h2))
        · rw [if_neg h2]
    have h12_add : ∀ X Y, embed12 n (X + Y) = embed12 n X + embed12 n Y := by
      intro X Y; ext p q; simp [embed12]; split_ifs <;> simp
    have h12_rsmul : ∀ (c : ℝ) X, embed12 n (c • X) = c • embed12 n X := by
      intro c X; ext p q; simp [embed12, Complex.real_smul]
    dsimp only [poly2, poly3, A, rA]
    rw [h12_add, h12_add, h12_add, h12_1, h12_rsmul, h12_rsmul, h12_rsmul, embed12_mul]
  have hem23_poly : ∀ z : ℝ, embed23 n (poly2 z) = poly3 B rB z := by
    intro z
    have h23_1 : embed23 n 1 = 1 := by
      ext p q; simp only [embed23, one_apply, Matrix.of_apply]
      by_cases h : p = q
      · subst h; simp
      · rw [if_neg h]; by_cases h1 : p.1 = q.1
        · rw [if_pos h1, if_neg]; intro h23; exact h (Prod.ext h1 (Prod.ext (Prod.mk.inj h23).1 (Prod.mk.inj h23).2))
        · rw [if_neg h1]
    have h23_add : ∀ X Y, embed23 n (X + Y) = embed23 n X + embed23 n Y := by
      intro X Y; ext p q; simp [embed23]; split_ifs <;> simp
    have h23_rsmul : ∀ (c : ℝ) X, embed23 n (c • X) = c • embed23 n X := by
      intro c X; ext p q; simp [embed23, Complex.real_smul]
    dsimp only [poly2, poly3, B, rB]
    rw [h23_add, h23_add, h23_add, h23_1, h23_rsmul, h23_rsmul, h23_rsmul, embed23_mul]
  rcases ybe_s3_expansion A B rA rB with ⟨Qm, hD_eq⟩
  let Q (s : ℝ) : Matrix (Site3 n) (Site3 n) ℂ := ∑ m ∈ Finset.range 6, (s ^ m) • Qm m
  let KQ : ℝ := ∑ m ∈ Finset.range 6, ∑ p : Site3 n, ∑ q : Site3 n, ‖Qm m p q‖
  have hKQ : 0 ≤ KQ := Finset.sum_nonneg fun m _ =>
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => norm_nonneg _
  have hQbd : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 4 → ∀ p q, ‖Q s p q‖ ≤ KQ := by
    intro s hs0 hs1 p q
    dsimp only [Q]; rw [Matrix.sum_apply]
    calc ‖∑ m ∈ Finset.range 6, ((s ^ m) • Qm m) p q‖
        ≤ ∑ m ∈ Finset.range 6, ‖((s ^ m) • Qm m) p q‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range 6, ∑ p' : Site3 n, ∑ q' : Site3 n, ‖Qm m p' q'‖ := by
          apply Finset.sum_le_sum; intro m _
          simp only [Matrix.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs0 m)]
          have hs_le1 : s ^ m ≤ 1 := pow_le_one₀ hs0 (by linarith)
          have hle : ‖Qm m p q‖ ≤ ∑ p' : Site3 n, ∑ q' : Site3 n, ‖Qm m p' q'‖ := by
            have h1 : ‖Qm m p q‖ ≤ ∑ q' : Site3 n, ‖Qm m p q'‖ :=
              Finset.single_le_sum (fun q' _ => norm_nonneg _) (Finset.mem_univ q)
            have h2 : (∑ q' : Site3 n, ‖Qm m p q'‖) ≤
                ∑ p' : Site3 n, ∑ q' : Site3 n, ‖Qm m p' q'‖ :=
              Finset.single_le_sum (fun p' _ => Finset.sum_nonneg fun q' _ => norm_nonneg _) (Finset.mem_univ p)
            linarith
          nlinarith [norm_nonneg (Qm m p q)]
  have hmat3_err : ∀ (X1 X2 X3 Y1 Y2 Y3 : Matrix (Site3 n) (Site3 n) ℂ) (B1 B2 B3 E1 E2 E3 : ℝ),
      0 ≤ B1 → 0 ≤ B2 → 0 ≤ B3 → 0 ≤ E1 → 0 ≤ E2 → 0 ≤ E3 →
      (∀ p q, ‖X1 p q‖ ≤ B1) → (∀ p q, ‖X2 p q‖ ≤ B2) → (∀ p q, ‖Y2 p q‖ ≤ B2) →
      (∀ p q, ‖Y3 p q‖ ≤ B3) →
      (∀ p q, ‖(X1 - Y1) p q‖ ≤ E1) → (∀ p q, ‖(X2 - Y2) p q‖ ≤ E2) → (∀ p q, ‖(X3 - Y3) p q‖ ≤ E3) →
      ∀ p q, ‖(X1 * X2 * X3 - Y1 * Y2 * Y3) p q‖ ≤
        ((Fintype.card (Site3 n) : ℝ) ^ 2) * (B1 * B2 * E3 + B1 * E2 * B3 + E1 * B2 * B3) := by
    intro X1 X2 X3 Y1 Y2 Y3 B1 B2 B3 E1 E2 E3 hB1 hB2 hB3 hE1 hE2 hE3 hX1 hX2 hY2 hY3 hd1 hd2 hd3 p q
    have hsplit : X1 * X2 * X3 - Y1 * Y2 * Y3 =
        X1 * X2 * (X3 - Y3) + X1 * (X2 - Y2) * Y3 + (X1 - Y1) * Y2 * Y3 := by noncomm_ring
    have hprod3 : ∀ (U V W : Matrix (Site3 n) (Site3 n) ℂ) (bU bV bW : ℝ),
        0 ≤ bU → 0 ≤ bV → 0 ≤ bW →
        (∀ a b, ‖U a b‖ ≤ bU) → (∀ a b, ‖V a b‖ ≤ bV) → (∀ a b, ‖W a b‖ ≤ bW) →
        ‖(U * V * W) p q‖ ≤ ((Fintype.card (Site3 n) : ℝ) ^ 2) * (bU * bV * bW) := by
      intro U V W bU bV bW hbU hbV hbW hU hV hW
      simp only [mul_apply]
      calc ‖∑ r : Site3 n, (∑ t : Site3 n, U p t * V t r) * W r q‖
          ≤ ∑ r : Site3 n, ‖(∑ t : Site3 n, U p t * V t r) * W r q‖ := norm_sum_le _ _
        _ ≤ ∑ r : Site3 n, ((Fintype.card (Site3 n) : ℝ) * (bU * bV)) * bW := by
            apply Finset.sum_le_sum; intro r _
            rw [norm_mul]
            have hinner : ‖∑ t : Site3 n, U p t * V t r‖ ≤ (Fintype.card (Site3 n) : ℝ) * (bU * bV) := by
              calc ‖∑ t : Site3 n, U p t * V t r‖
                  ≤ ∑ t : Site3 n, ‖U p t * V t r‖ := norm_sum_le _ _
                _ ≤ ∑ _t : Site3 n, (bU * bV) := by
                    apply Finset.sum_le_sum; intro t _
                    rw [norm_mul]; exact mul_le_mul (hU p t) (hV t r) (norm_nonneg _) hbU
                _ = (Fintype.card (Site3 n) : ℝ) * (bU * bV) := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact mul_le_mul hinner (hW r q) (norm_nonneg _) (by positivity)
        _ = ((Fintype.card (Site3 n) : ℝ) ^ 2) * (bU * bV * bW) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [hsplit]
    have h1 := hprod3 X1 X2 (X3 - Y3) B1 B2 E3 hB1 hB2 hE3 hX1 hX2 hd3
    have h2 := hprod3 X1 (X2 - Y2) Y3 B1 E2 B3 hB1 hE2 hB3 hX1 hd2 hY3
    have h3 := hprod3 (X1 - Y1) Y2 Y3 E1 B2 B3 hE1 hB2 hB3 hd1 hY2 hY3
    have htri : ‖(X1 * X2 * (X3 - Y3) + X1 * (X2 - Y2) * Y3 + (X1 - Y1) * Y2 * Y3) p q‖ ≤
        ‖(X1 * X2 * (X3 - Y3)) p q‖ + ‖(X1 * (X2 - Y2) * Y3) p q‖ + ‖((X1 - Y1) * Y2 * Y3) p q‖ := by
      simp only [Matrix.add_apply]
      linarith [norm_add_le ((X1 * X2 * (X3 - Y3)) p q + (X1 * (X2 - Y2) * Y3) p q) (((X1 - Y1) * Y2 * Y3) p q),
        norm_add_le ((X1 * X2 * (X3 - Y3)) p q) ((X1 * (X2 - Y2) * Y3) p q)]
    linarith
  let B0_poly : ℝ := 1 + ∑ p : Site2 n, ∑ q : Site2 n, (‖h1 p q‖ + ‖(h1 * h1) p q‖ + ‖r3op p q‖)
  let B0 : ℝ := B0_poly + M2
  have hB0_nonneg : 0 ≤ B0 := by
    dsimp only [B0, B0_poly]
    have hsum : 0 ≤ ∑ p : Site2 n, ∑ q : Site2 n, (‖h1 p q‖ + ‖(h1 * h1) p q‖ + ‖r3op p q‖) :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => by positivity
    linarith
  have hpoly2_bd0 : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 → ∀ p q : Site2 n, ‖poly2 z p q‖ ≤ B0_poly := by
    intro z hz0 hz1 p q
    dsimp only [poly2]
    simp only [Matrix.add_apply, Matrix.smul_apply, one_apply, Complex.real_smul]
    have h1b : ‖(if p = q then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    have h2b : ‖(z : ℂ) * h1 p q‖ ≤ ‖h1 p q‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz0]; nlinarith [norm_nonneg (h1 p q)]
    have h3b : ‖((z ^ 2 / 2 : ℝ) : ℂ) * (h1 * h1) p q‖ ≤ ‖(h1 * h1) p q‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : z ^ 2 / 2 ≤ 1 := by nlinarith [sq_nonneg z]
      nlinarith [norm_nonneg ((h1 * h1) p q)]
    have h4b : ‖((z ^ 3 / 6 : ℝ) : ℂ) * r3op p q‖ ≤ ‖r3op p q‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : z ^ 3 / 6 ≤ 1 := by nlinarith [sq_nonneg z]
      nlinarith [norm_nonneg (r3op p q)]
    have hsum_le : ‖h1 p q‖ + ‖(h1 * h1) p q‖ + ‖r3op p q‖ ≤
        ∑ p' : Site2 n, ∑ q' : Site2 n, (‖h1 p' q'‖ + ‖(h1 * h1) p' q'‖ + ‖r3op p' q'‖) := by
      have ha : ‖h1 p q‖ + ‖(h1 * h1) p q‖ + ‖r3op p q‖ ≤
          ∑ q' : Site2 n, (‖h1 p q'‖ + ‖(h1 * h1) p q'‖ + ‖r3op p q'‖) :=
        Finset.single_le_sum (fun q' _ => add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) (Finset.mem_univ q)
      have hb : (∑ q' : Site2 n, (‖h1 p q'‖ + ‖(h1 * h1) p q'‖ + ‖r3op p q'‖)) ≤
          ∑ p' : Site2 n, ∑ q' : Site2 n, (‖h1 p' q'‖ + ‖(h1 * h1) p' q'‖ + ‖r3op p' q'‖) :=
        Finset.single_le_sum (fun p' _ => Finset.sum_nonneg fun q' _ => add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) (Finset.mem_univ p)
      linarith
    have htri : ‖(if p = q then (1 : ℂ) else 0) + (z : ℂ) * h1 p q + ((z ^ 2 / 2 : ℝ) : ℂ) * (h1 * h1) p q +
        ((z ^ 3 / 6 : ℝ) : ℂ) * r3op p q‖ ≤
        ‖(if p = q then (1 : ℂ) else 0)‖ + ‖(z : ℂ) * h1 p q‖ +
        ‖((z ^ 2 / 2 : ℝ) : ℂ) * (h1 * h1) p q‖ + ‖((z ^ 3 / 6 : ℝ) : ℂ) * r3op p q‖ := by
      linarith [norm_add_le ((if p = q then (1 : ℂ) else 0) + (z : ℂ) * h1 p q + ((z ^ 2 / 2 : ℝ) : ℂ) * (h1 * h1) p q) (((z ^ 3 / 6 : ℝ) : ℂ) * r3op p q),
        norm_add_le ((if p = q then (1 : ℂ) else 0) + (z : ℂ) * h1 p q) (((z ^ 2 / 2 : ℝ) : ℂ) * (h1 * h1) p q),
        norm_add_le (if p = q then (1 : ℂ) else 0) ((z : ℂ) * h1 p q)]
    dsimp only [B0_poly]; linarith
  have hpoly2_bd : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 → ∀ p q : Site2 n, ‖poly2 z p q‖ ≤ B0 := fun z hz0 hz1 p q => by
    dsimp only [B0]; linarith [hpoly2_bd0 z hz0 hz1 p q]
  have hRxxx_bd : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 → ∀ p q : Site2 n, ‖R_xxx n z p q‖ ≤ B0 := by
    intro z hz0 hz1 p q
    have h1b := hRxxx_err z hz0 hz1 p q
    have h2b := hpoly2_bd0 z hz0 hz1 p q
    have htri : ‖R_xxx n z p q‖ ≤ ‖(R_xxx n z - poly2 z) p q‖ + ‖poly2 z p q‖ := by
      simpa [sub_add_cancel] using norm_add_le ((R_xxx n z - poly2 z) p q) (poly2 z p q)
    have hz4 : z ^ 4 ≤ 1 := pow_le_one₀ hz0 (by linarith)
    dsimp only [B0]; nlinarith
  have hybe_coeff : ybeS2ZCoeff A B rA rB = 0 := by
    ext p q
    simp only [Matrix.zero_apply]
    by_contra hne
    have hpos : 0 < ‖ybeS2ZCoeff A B rA rB p q‖ := norm_pos_iff.mpr hne
    let N3 : ℝ := (Fintype.card (Site3 n) : ℝ) ^ 2
    let Ktot : ℝ := 2 * (N3 * (B0 * B0 * (M2 * 16) + B0 * (M2 * 16) * B0 + (M2 * 16) * B0 * B0)) + KQ
    let s : ℝ := min (1 / 8) (‖ybeS2ZCoeff A B rA rB p q‖ / (Ktot + 1))
    have hKtot_nonneg : 0 ≤ Ktot := by dsimp only [Ktot, N3]; positivity
    have hs0 : 0 < s := lt_min (by norm_num) (div_pos hpos (by linarith))
    have hs1 : s < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hs_le : s ≤ ‖ybeS2ZCoeff A B rA rB p q‖ / (Ktot + 1) := min_le_right _ _
    have hybe_s := R_xxx_ybe_pos n hn hs0 hs1 hs0 hs1
    have h2s_eq : s + s = 2 * s := by ring
    rw [h2s_eq] at hybe_s
    have hem12_bd : ∀ (M : Matrix (Site2 n) (Site2 n) ℂ) (b : ℝ), 0 ≤ b →
        (∀ x y, ‖M x y‖ ≤ b) → ∀ x y, ‖embed12 n M x y‖ ≤ b := by
      intro M b hb hM x y; simp only [embed12, Matrix.of_apply]; split_ifs
      · exact hM _ _
      · simpa using hb
    have hem23_bd : ∀ (M : Matrix (Site2 n) (Site2 n) ℂ) (b : ℝ), 0 ≤ b →
        (∀ x y, ‖M x y‖ ≤ b) → ∀ x y, ‖embed23 n M x y‖ ≤ b := by
      intro M b hb hM x y; simp only [embed23, Matrix.of_apply]; split_ifs
      · exact hM _ _
      · simpa using hb
    have hem12_sub : ∀ (X Y : Matrix (Site2 n) (Site2 n) ℂ), embed12 n X - embed12 n Y = embed12 n (X - Y) := by
      intro X Y; ext x y; simp [embed12]; split_ifs <;> simp
    have hem23_sub : ∀ (X Y : Matrix (Site2 n) (Site2 n) ℂ), embed23 n X - embed23 n Y = embed23 n (X - Y) := by
      intro X Y; ext x y; simp [embed23]; split_ifs <;> simp
    have hM2_16s4 : 0 ≤ M2 * 16 * s ^ 4 := mul_nonneg (mul_nonneg hM2_nonneg (by norm_num)) (pow_nonneg (le_of_lt hs0) 4)
    have hE_s : ∀ x y, ‖(R_xxx n s - poly2 s) x y‖ ≤ M2 * 16 * s ^ 4 := by
      intro x y; have h := hRxxx_err s (le_of_lt hs0) (by linarith) x y; nlinarith [pow_nonneg (le_of_lt hs0) 4]
    have hE_2s : ∀ x y, ‖(R_xxx n (2 * s) - poly2 (2 * s)) x y‖ ≤ M2 * 16 * s ^ 4 := by
      intro x y
      have h := hRxxx_err (2 * s) (by linarith) (by linarith) x y
      have hpow : (2 * s) ^ 4 = 16 * s ^ 4 := by ring
      rw [hpow] at h; linarith
    have hL_err := hmat3_err
      (embed12 n (R_xxx n s)) (embed23 n (R_xxx n (2 * s))) (embed12 n (R_xxx n s))
      (poly3 A rA s) (poly3 B rB (2 * s)) (poly3 A rA s)
      B0 B0 B0 (M2 * 16 * s ^ 4) (M2 * 16 * s ^ 4) (M2 * 16 * s ^ 4)
      hB0_nonneg hB0_nonneg hB0_nonneg hM2_16s4 hM2_16s4 hM2_16s4
      (hem12_bd _ B0 hB0_nonneg (hRxxx_bd s (le_of_lt hs0) (by linarith)))
      (hem23_bd _ B0 hB0_nonneg (hRxxx_bd (2 * s) (by linarith) (by linarith)))
      (by rw [← hem23_poly]; exact hem23_bd _ B0 hB0_nonneg (hpoly2_bd (2 * s) (by linarith) (by linarith)))
      (by rw [← hem12_poly]; exact hem12_bd _ B0 hB0_nonneg (hpoly2_bd s (le_of_lt hs0) (by linarith)))
      (by rw [← hem12_poly, hem12_sub]; exact hem12_bd _ _ hM2_16s4 hE_s)
      (by rw [← hem23_poly, hem23_sub]; exact hem23_bd _ _ hM2_16s4 hE_2s)
      (by rw [← hem12_poly, hem12_sub]; exact hem12_bd _ _ hM2_16s4 hE_s) p q
    have hR_err := hmat3_err
      (embed23 n (R_xxx n s)) (embed12 n (R_xxx n (2 * s))) (embed23 n (R_xxx n s))
      (poly3 B rB s) (poly3 A rA (2 * s)) (poly3 B rB s)
      B0 B0 B0 (M2 * 16 * s ^ 4) (M2 * 16 * s ^ 4) (M2 * 16 * s ^ 4)
      hB0_nonneg hB0_nonneg hB0_nonneg hM2_16s4 hM2_16s4 hM2_16s4
      (hem23_bd _ B0 hB0_nonneg (hRxxx_bd s (le_of_lt hs0) (by linarith)))
      (hem12_bd _ B0 hB0_nonneg (hRxxx_bd (2 * s) (by linarith) (by linarith)))
      (by rw [← hem12_poly]; exact hem12_bd _ B0 hB0_nonneg (hpoly2_bd (2 * s) (by linarith) (by linarith)))
      (by rw [← hem23_poly]; exact hem23_bd _ B0 hB0_nonneg (hpoly2_bd s (le_of_lt hs0) (by linarith)))
      (by rw [← hem23_poly, hem23_sub]; exact hem23_bd _ _ hM2_16s4 hE_s)
      (by rw [← hem12_poly, hem12_sub]; exact hem12_bd _ _ hM2_16s4 hE_2s)
      (by rw [← hem23_poly, hem23_sub]; exact hem23_bd _ _ hM2_16s4 hE_s) p q
    have hD_zero :
        (2 * s ^ 3) • ybeS2ZCoeff A B rA rB =
        (embed23 n (R_xxx n s) * embed12 n (R_xxx n (2 * s)) * embed23 n (R_xxx n s) -
          poly3 B rB s * poly3 A rA (2 * s) * poly3 B rB s) -
        (embed12 n (R_xxx n s) * embed23 n (R_xxx n (2 * s)) * embed12 n (R_xxx n s) -
          poly3 A rA s * poly3 B rB (2 * s) * poly3 A rA s) -
        (s ^ 4) • Q s := by
      have h1 : poly3 A rA s * poly3 B rB (2 * s) * poly3 A rA s -
          poly3 B rB s * poly3 A rA (2 * s) * poly3 B rB s =
          (2 * s ^ 3) • ybeS2ZCoeff A B rA rB + (s ^ 4) • Q s := hD_eq s
      rw [← hybe_s]
      have h2 : (embed12 n (R_xxx n s) * embed23 n (R_xxx n (2 * s)) * embed12 n (R_xxx n s) -
            poly3 B rB s * poly3 A rA (2 * s) * poly3 B rB s) -
          (embed12 n (R_xxx n s) * embed23 n (R_xxx n (2 * s)) * embed12 n (R_xxx n s) -
            poly3 A rA s * poly3 B rB (2 * s) * poly3 A rA s) =
          poly3 A rA s * poly3 B rB (2 * s) * poly3 A rA s -
            poly3 B rB s * poly3 A rA (2 * s) * poly3 B rB s := by abel
      rw [h2, h1, add_sub_cancel_right]
    have hnorm_eq := congrArg (fun M : Matrix (Site3 n) (Site3 n) ℂ => ‖M p q‖) hD_zero
    simp only [Matrix.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (pow_nonneg (le_of_lt hs0) 3)] at hnorm_eq
    have htri : ‖((embed23 n (R_xxx n s) * embed12 n (R_xxx n (2 * s)) * embed23 n (R_xxx n s) -
          poly3 B rB s * poly3 A rA (2 * s) * poly3 B rB s) -
        (embed12 n (R_xxx n s) * embed23 n (R_xxx n (2 * s)) * embed12 n (R_xxx n s) -
          poly3 A rA s * poly3 B rB (2 * s) * poly3 A rA s) -
        (s ^ 4) • Q s) p q‖ ≤
        ‖(embed23 n (R_xxx n s) * embed12 n (R_xxx n (2 * s)) * embed23 n (R_xxx n s) -
          poly3 B rB s * poly3 A rA (2 * s) * poly3 B rB s) p q‖ +
        ‖(embed12 n (R_xxx n s) * embed23 n (R_xxx n (2 * s)) * embed12 n (R_xxx n s) -
          poly3 A rA s * poly3 B rB (2 * s) * poly3 A rA s) p q‖ +
        s ^ 4 * ‖Q s p q‖ := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      have hqnorm : ‖((s ^ 4 : ℝ) : ℂ) * Q s p q‖ = s ^ 4 * ‖Q s p q‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_of_lt hs0) 4)]
      have ht1 := norm_sub_le ((embed23 n (R_xxx n s) * embed12 n (R_xxx n (2 * s)) * embed23 n (R_xxx n s) -
          poly3 B rB s * poly3 A rA (2 * s) * poly3 B rB s) p q -
        (embed12 n (R_xxx n s) * embed23 n (R_xxx n (2 * s)) * embed12 n (R_xxx n s) -
          poly3 A rA s * poly3 B rB (2 * s) * poly3 A rA s) p q) (((s ^ 4 : ℝ) : ℂ) * Q s p q)
      have ht2 := norm_sub_le ((embed23 n (R_xxx n s) * embed12 n (R_xxx n (2 * s)) * embed23 n (R_xxx n s) -
          poly3 B rB s * poly3 A rA (2 * s) * poly3 B rB s) p q)
        ((embed12 n (R_xxx n s) * embed23 n (R_xxx n (2 * s)) * embed12 n (R_xxx n s) -
          poly3 A rA s * poly3 B rB (2 * s) * poly3 A rA s) p q)
      simp only [Matrix.sub_apply] at ht1 ht2
      linarith
    have hQ_le : s ^ 4 * ‖Q s p q‖ ≤ KQ * s ^ 4 := by
      have := hQbd s (le_of_lt hs0) (le_of_lt hs1) p q
      nlinarith [pow_nonneg (le_of_lt hs0) 4]
    have hbound : 2 * s ^ 3 * ‖ybeS2ZCoeff A B rA rB p q‖ ≤ Ktot * s ^ 4 := by
      rw [hnorm_eq]; dsimp only [Ktot, N3]
      nlinarith [hL_err, hR_err, htri, hQ_le]
    have hs3_pos : 0 < s ^ 3 := pow_pos hs0 3
    have hcancel : 2 * ‖ybeS2ZCoeff A B rA rB p q‖ ≤ Ktot * s := by
      have : s ^ 3 * (2 * ‖ybeS2ZCoeff A B rA rB p q‖) ≤ s ^ 3 * (Ktot * s) := by linarith
      exact le_of_mul_le_mul_left this hs3_pos
    have hks : Ktot * s ≤ Ktot * (‖ybeS2ZCoeff A B rA rB p q‖ / (Ktot + 1)) :=
      mul_le_mul_of_nonneg_left hs_le hKtot_nonneg
    have hlt : Ktot * (‖ybeS2ZCoeff A B rA rB p q‖ / (Ktot + 1)) < ‖ybeS2ZCoeff A B rA rB p q‖ := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  have hrc_h1 : PhysicalRC n h1 := by
    refine ⟨h1 ^ 3 - r3op, ?_⟩
    have h := ybe_s2z_implies_rc A B rA rB hybe_coeff
    have hem12_cube : A ^ 3 = embed12 n (h1 ^ 3) := by
      dsimp only [A]; simp only [pow_succ, pow_zero, Matrix.one_mul, embed12_mul]
    have hem23_cube : B ^ 3 = embed23 n (h1 ^ 3) := by
      dsimp only [B]; simp only [pow_succ, pow_zero, Matrix.one_mul, embed23_mul]
    have hem12_sub : ∀ X Y, embed12 n (X - Y) = embed12 n X - embed12 n Y := by
      intro X Y; ext x y; simp [embed12]; split_ifs <;> simp
    have hem23_sub : ∀ X Y, embed23 n (X - Y) = embed23 n X - embed23 n Y := by
      intro X Y; ext x y; simp [embed23]; split_ifs <;> simp
    rw [hem23_sub, hem12_sub, ← hem23_cube, ← hem12_cube]
    exact h
  have haff : (∑ j : Fin (n + 1), (familyIII n j : ℂ) • pairProj n j) =
      (-1 / 2 : ℂ) • h1 + ((harmonic n : ℝ) : ℂ) • 1 := by
    dsimp only [h1]
    rw [← pairProj_sum n, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [smul_smul, ← add_smul]
    congr 1; simp only [familyIII]; push_cast; ring
  rw [haff]
  exact hrc_h1.affine (-1 / 2 : ℂ) ((harmonic n : ℝ) : ℂ)

end AllSpin
