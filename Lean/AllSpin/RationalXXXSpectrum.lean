import AllSpin.RationalXXXFusion
import AllSpin.Sufficiency

/-!
# AllSpin.RationalXXXSpectrum

Completes the Kulish–Reshetikhin–Sklyanin (KRS) Spin-`S` Rational XXX derivation:
1. `R_list1_on_sym`: exact closed-form action of `R_list1 M As b u` on symmetric vectors.
2. `symIsoAux1_conj_sum_swap` & `R_list1_lax_conj`: exact identification of `R_list1` on
   `Sym^n(ℂ²) ⊗ ℂ²` with the spin-`S` Lax operator `L(u) = (u + n/2) I + G`.
3. `R_braid_L_intertwine`: from `R_list2_list1_ybe`, deduces the exact intertwining relation
   `R_braid n w * L₁(w + v) * L₂(v) = L₁(v) * L₂(w + v) * R_braid n w`.
4. `R_braid_su2_invariant`: immediate consequence `IsSU2Invariant2 n (R_braid n w)`.
5. `R_braid_eigenvalue_ratio`: exact KRS recursion `(j + w) λ_{j-1}(w) = (j - w) λ_j(w)`.
6. `R_braid_eq_sum_pairProj`: `R_braid n w = c_n(w) • ∑ j, rhoXXX n j w • pairProj n j`.
7. `physicalRC_familyIII`: unconditional `PhysicalRC n (familyIII_op n)` for ALL `n ≥ 1`
   on full `V_S^{\otimes 3}`, closing `E01-XXX` and Family III sufficiency.
-/

noncomputable section

open Matrix BigOperators Finset

namespace AllSpin

/-! ## 1. Exact Closed Form of `R_list1` on Symmetric Vectors -/

/-- For any nodup nonempty list `As` with `b ∉ As`, on any symmetric vector `ψ` (`IsSymOn M As ψ`),
`R_list1 M As b u *ᵥ ψ = (∏ r ∈ range (As.length - 1), (u + r + 1)) • (u • ψ + ∑ a ∈ As, P_{a,b} *ᵥ ψ)`. -/
theorem R_list1_on_sym {M : ℕ} (As : List (Fin M)) (b : Fin M)
    (hnd : As.Nodup) (hb : b ∉ As) (hne : As ≠ []) (u : ℂ)
    (ψ : Qubits M → ℂ) (hψ : IsSymOn M As ψ) :
    R_list1 M As b u *ᵥ ψ =
      (∏ r ∈ Finset.range (As.length - 1), (u + ((r + 1 : ℕ) : ℂ))) •
        (u • ψ + (As.map (fun a => swapPair M a b *ᵥ ψ)).sum) := by
  induction As generalizing u with
  | nil => exact absurd rfl hne
  | cons a As ih =>
    cases As with
    | nil =>
      simp only [R_list1, Matrix.mul_one, List.length_singleton, Nat.sub_self, Finset.range_zero,
        Finset.prod_empty, one_smul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, Rpair, add_mulVec, smul_mulVec, one_mulVec]
    | cons a' As' =>
      have hnd' : (a' :: As').Nodup := (List.nodup_cons.mp hnd).2
      have ha_notin : a ∉ (a' :: As') := (List.nodup_cons.mp hnd).1
      have hb' : b ∉ (a' :: As') := fun h => hb (List.mem_cons_of_mem a h)
      have hψ' : IsSymOn M (a' :: As') ψ := fun x hx y hy =>
        hψ x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
      have hih := ih hnd' hb' (List.cons_ne_nil a' As') (u + 1) hψ'
      rw [R_list1, ← mulVec_mulVec, hih, mulVec_smul]
      have hRpair_sum :
          Rpair M a b u *ᵥ ((u + 1) • ψ + ((a' :: As').map (fun x => swapPair M x b *ᵥ ψ)).sum) =
          (u + 1) • (u • ψ + ((a :: a' :: As').map (fun x => swapPair M x b *ᵥ ψ)).sum) := by
        have hstep : ∀ (L : List (Fin M)), (∀ x ∈ L, x ∈ (a' :: As')) →
            swapPair M a b *ᵥ (L.map (fun x => swapPair M x b *ᵥ ψ)).sum =
            (L.map (fun x => swapPair M x b *ᵥ ψ)).sum := by
          intro L hL
          induction L with
          | nil => simp
          | cons x L ihL =>
            have hx : x ∈ (a' :: As') := hL x List.mem_cons_self
            have hL' : ∀ y ∈ L, y ∈ (a' :: As') := fun y hy => hL y (List.mem_cons_of_mem x hy)
            have hax : a ≠ x := fun h => ha_notin (h ▸ hx)
            have hab : a ≠ b := fun h => hb (h ▸ List.mem_cons_self)
            have hxb : x ≠ b := fun h => hb' (h ▸ hx)
            simp only [List.map_cons, List.sum_cons, mulVec_add, ihL hL', mulVec_mulVec]
            have hbraid : swapPair M a b * swapPair M x b = swapPair M x b * swapPair M a x := by
              ext p q
              simp only [mul_apply, swapPair, Matrix.of_apply]
              rw [Finset.sum_eq_single (swapBits a b p)]
              · rw [Finset.sum_eq_single (swapBits x b p)]
                · simp only [↓reduceIte, one_mul, mul_one]
                  have hbits : swapBits x b (swapBits a b p) = swapBits a x (swapBits x b p) := by
                    funext i; simp only [swapBits]
                    by_cases h1 : i = a <;> by_cases h2 : i = b <;> by_cases h3 : i = x <;>
                      simp_all [hax, hab, hxb, hax.symm, hab.symm, hxb.symm]
                  rw [hbits]
                · intro z _ hz; simp [hz]
                · intro h0; exact absurd (Finset.mem_univ _) h0
              · intro z _ hz; simp [hz]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            rw [hbraid, ← mulVec_mulVec, hψ a List.mem_cons_self x (List.mem_cons_of_mem a hx)]
        have hsum_eq := hstep (a' :: As') (fun _ hx => hx)
        rw [Rpair, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul, hsum_eq]
        ext z; simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hRpair_sum, smul_smul]
      congr 1
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one]
      congr 1
      apply Finset.prod_congr rfl; intro r _; ring

/-! ## 2. Spin-`S` Lax Matrix `laxMat` and Exact Identification with `R_list1` -/

/-- The `2 × 2` spin-`S` Lax operator `laxMat n u` on `Fin 2 × Fin (n + 1)` (auxiliary qubit
index first, physical spin-`S` index second):
`laxMat n u = [[(u + n/2) I + Sz, Sm], [Sp, (u + n/2) I - Sz]]`. -/
def laxMat (n : ℕ) (u : ℂ) : Matrix (Fin 2 × Fin (n + 1)) (Fin 2 × Fin (n + 1)) ℂ :=
  Matrix.of fun p q =>
    match p.1.val, q.1.val with
    | 0, 0 => if p.2 = q.2 then u + ((n - p.2.val : ℕ) : ℂ) else 0
    | 0, 1 => SmMat n p.2 q.2
    | 1, 0 => SpMat n p.2 q.2
    | _, _ => if p.2 = q.2 then u + (p.2.val : ℂ) else 0

/-- Split `Qubits (n + 1)` into `(x_n : Fin 2, x_{<n} : Qubits n)` where qubit `n` is the auxiliary. -/
def splitAux1 (n : ℕ) (x : Qubits (n + 1)) : Fin 2 × Qubits n :=
  (x ⟨n, Nat.lt_succ_self n⟩, fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

def equivAux1 (n : ℕ) : Qubits (n + 1) ≃ Fin 2 × Qubits n where
  toFun := splitAux1 n
  invFun p i := if h : i.val < n then p.2 ⟨i.val, h⟩ else p.1
  left_inv x := by
    funext i; by_cases h : i.val < n
    · simp [splitAux1, h]
    · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
      subst hi; simp [splitAux1]
  right_inv p := by
    rcases p with ⟨b, x⟩
    apply Prod.ext
    · simp [splitAux1]
    · funext i; simp [splitAux1, i.isLt]

/-- Isometry `symIsoAux1 n : Fin 2 × V_S ↪ (ℂ²)^{\otimes (n + 1)}`. -/
def symIsoAux1 (n : ℕ) : Matrix (Qubits (n + 1)) (Fin 2 × Fin (n + 1)) ℂ :=
  Matrix.of fun x p => if (splitAux1 n x).1 = p.1 then symIso n (splitAux1 n x).2 p.2 else 0

lemma symIsoAux1_orth (n : ℕ) : (symIsoAux1 n)ᴴ * symIsoAux1 n = 1 := by
  ext p q
  simp only [mul_apply, conjTranspose_apply, symIsoAux1, Matrix.of_apply, one_apply]
  rw [← (equivAux1 n).symm.sum_comp]
  have heq : ∀ z : Fin 2 × Qubits n, splitAux1 n ((equivAux1 n).symm z) = z :=
    fun z => (equivAux1 n).apply_symm_apply z
  simp_rw [heq, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · by_cases h1 : p.1 = q.1
    · simp only [h1, ↓reduceIte]
      have h2 := congrFun (congrFun (symIso_orth n) p.2) q.2
      simp only [mul_apply, conjTranspose_apply, one_apply] at h2
      rw [h2]
      by_cases h2' : p.2 = q.2
      · rw [if_pos h2', if_pos (Prod.ext h1 h2')]
      · rw [if_neg h2', if_neg (fun h => h2' (congrArg Prod.snd h))]
    · simp only [h1, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      rw [if_neg (fun h => h1 (congrArg Prod.fst h))]
  · intro b _ hb; simp [hb]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- Flipping bit `a` of `x : Qubits n` from `1` to `0` decreases `popcount` by `1`. -/
lemma popcount_update_zero {n : ℕ} (x : Qubits n) (a : Fin n) (hxa : x a = 1) :
    popcount (Function.update x a 0) + 1 = popcount x := by
  unfold popcount
  have hsub : (Finset.univ.filter fun i : Fin n => Function.update x a 0 i = 1) =
      (Finset.univ.filter fun i : Fin n => x i = 1).erase a := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hia : i = a
    · subst hia; simp
    · simp [hia, Function.update_of_ne hia]
  rw [hsub]
  have ha_mem : a ∈ Finset.univ.filter (fun i : Fin n => x i = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩
  exact Finset.card_erase_add_one ha_mem

/-- Flipping bit `a` of `x : Qubits n` from `0` to `1` increases `popcount` by `1`. -/
lemma popcount_update_one {n : ℕ} (x : Qubits n) (a : Fin n) (hxa : x a = 0) :
    popcount (Function.update x a 1) = popcount x + 1 := by
  unfold popcount
  have hsub : (Finset.univ.filter fun i : Fin n => Function.update x a 1 i = 1) =
      insert a (Finset.univ.filter fun i : Fin n => x i = 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hia : i = a
    · subst hia; simp
    · simp [hia, Function.update_of_ne hia]
  rw [hsub, Finset.card_insert_of_notMem]
  simp [hxa]

/-- Key entrywise identity: on `Fin 2 × V_S`, the operator `u I + ∑_{a < n} P_{a, n}`
conjugates via `symIsoAux1 n` to `laxMat n u`! -/
theorem symIsoAux1_conj_sum_swap (n : ℕ) (u : ℂ) :
    (symIsoAux1 n)ᴴ *
      (u • (1 : Matrix (Qubits (n + 1)) (Qubits (n + 1)) ℂ) +
        ∑ a : Fin n, swapPair (n + 1) ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨n, Nat.lt_succ_self n⟩) *
      symIsoAux1 n = laxMat n u := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, symIsoAux1_orth]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_apply,
    conjTranspose_apply, symIsoAux1, Matrix.of_apply, Matrix.sum_apply]
  -- Simplify the double sum over x, y and a : Fin n!
  have hswap_sum :
      (∑ y : Qubits (n + 1),
        (∑ x : Qubits (n + 1),
          star (if (splitAux1 n x).1 = p.1 then symIso n (splitAux1 n x).2 p.2 else 0) *
          ∑ a : Fin n, swapPair (n + 1) ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨n, Nat.lt_succ_self n⟩ x y) *
        (if (splitAux1 n y).1 = q.1 then symIso n (splitAux1 n y).2 q.2 else 0)) =
      ∑ x : Qubits n, ∑ a : Fin n,
        star (symIso n x p.2) *
        (if x a = q.1 then symIso n (Function.update x a p.1) q.2 else 0) := by
    have hstep1 :
        (∑ y : Qubits (n + 1),
          (∑ x : Qubits (n + 1),
            star (if (splitAux1 n x).1 = p.1 then symIso n (splitAux1 n x).2 p.2 else 0) *
            ∑ a : Fin n, swapPair (n + 1) ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨n, Nat.lt_succ_self n⟩ x y) *
          (if (splitAux1 n y).1 = q.1 then symIso n (splitAux1 n y).2 q.2 else 0)) =
        ∑ x : Qubits (n + 1), ∑ a : Fin n,
          star (if (splitAux1 n x).1 = p.1 then symIso n (splitAux1 n x).2 p.2 else 0) *
          (if (splitAux1 n (swapBits ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨n, Nat.lt_succ_self n⟩ x)).1 = q.1
            then symIso n (splitAux1 n (swapBits ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨n, Nat.lt_succ_self n⟩ x)).2 q.2
            else 0) := by
      have hexp : ∀ y : Qubits (n + 1),
          (∑ x : Qubits (n + 1),
            star (if (splitAux1 n x).1 = p.1 then symIso n (splitAux1 n x).2 p.2 else 0) *
            ∑ a : Fin n, swapPair (n + 1) ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨n, Nat.lt_succ_self n⟩ x y) *
          (if (splitAux1 n y).1 = q.1 then symIso n (splitAux1 n y).2 q.2 else 0) =
          ∑ x : Qubits (n + 1), ∑ a : Fin n,
            star (if (splitAux1 n x).1 = p.1 then symIso n (splitAux1 n x).2 p.2 else 0) *
            swapPair (n + 1) ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨n, Nat.lt_succ_self n⟩ x y *
            (if (splitAux1 n y).1 = q.1 then symIso n (splitAux1 n y).2 q.2 else 0) := by
        intro y
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_eq_single (swapBits ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨n, Nat.lt_succ_self n⟩ x)]
      · simp [swapPair]
      · intro y _ hy; simp [swapPair, hy]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hstep1, ← (equivAux1 n).symm.sum_comp]
    have heq : ∀ z : Fin 2 × Qubits n, splitAux1 n ((equivAux1 n).symm z) = z :=
      fun z => (equivAux1 n).apply_symm_apply z
    simp_rw [heq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p.1]
    · apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro a _
      simp only [↓reduceIte]
      have hsw1 : (splitAux1 n (swapBits ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨n, Nat.lt_succ_self n⟩
          ((equivAux1 n).symm (p.1, x)))).1 = x a := by
        simp only [splitAux1, swapBits, equivAux1, Equiv.coe_fn_symm_mk]
        have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg hne]; simp [a.isLt]
      have hsw2 : (splitAux1 n (swapBits ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨n, Nat.lt_succ_self n⟩
          ((equivAux1 n).symm (p.1, x)))).2 = Function.update x a p.1 := by
        funext i
        simp only [splitAux1, swapBits, equivAux1, Equiv.coe_fn_symm_mk]
        by_cases hia : i = a
        · subst hia
          rw [if_pos rfl, dif_neg (Nat.lt_irrefl n), Function.update_self]
        · have hne1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ :=
            fun h => hia (Fin.ext (by simpa using congrArg Fin.val h))
          have hne2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp at this; omega
          rw [if_neg hne1, if_neg hne2, dif_pos i.isLt, Function.update_of_ne hia]
      rw [hsw1, hsw2]
    · intro b _ hb; simp [hb]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hswap_sum]
  -- Now split into the 4 cases for (p.1, q.1) ∈ Fin 2 × Fin 2!
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  have hpos_p : 0 < (Nat.choose n p2.val : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp p2.isLt))
  have hpos_q : 0 < (Nat.choose n q2.val : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp q2.isLt))
  fin_cases p1 <;> fin_cases q1
  · -- Case (0, 0): diagonal u + (n - p2)
    simp only [Fin.zero_eta, Fin.isValue, Fin.val_zero, laxMat, Matrix.of_apply, Prod.mk.injEq,
      true_and]
    have hsum00 :
        (∑ x : Qubits n, ∑ a : Fin n,
          star (symIso n x p2) * (if x a = 0 then symIso n (Function.update x a 0) q2 else 0)) =
        if p2 = q2 then ((n - p2.val : ℕ) : ℂ) else 0 := by
      have hupd : ∀ (x : Qubits n) (a : Fin n), x a = 0 → Function.update x a 0 = x := by
        intro x a hxa; funext i; by_cases h : i = a
        · subst h; simp [hxa]
        · exact Function.update_of_ne h _ _
      have hinner : ∀ x : Qubits n,
          (∑ a : Fin n, star (symIso n x p2) * (if x a = 0 then symIso n (Function.update x a 0) q2 else 0)) =
          ((n - popcount x : ℕ) : ℂ) * (star (symIso n x p2) * symIso n x q2) := by
        intro x
        have hcnt : (Finset.univ.filter fun a : Fin n => x a = 0).card = n - popcount x := by
          unfold popcount
          have hdisj : (Finset.univ.filter fun a : Fin n => x a = 0).card +
              (Finset.univ.filter fun a : Fin n => x a = 1).card = n := by
            rw [← Finset.card_union_of_disjoint]
            · have hun : (Finset.univ.filter fun a : Fin n => x a = 0) ∪
                  (Finset.univ.filter fun a : Fin n => x a = 1) = Finset.univ := by
                ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                generalize hv : x a = v; fin_cases v <;> simp
              rw [hun, Finset.card_univ, Fintype.card_fin]
            · rw [Finset.disjoint_filter]; intro a _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
          omega
        calc (∑ a : Fin n, star (symIso n x p2) * (if x a = 0 then symIso n (Function.update x a 0) q2 else 0))
            = ∑ a ∈ Finset.univ.filter (fun a : Fin n => x a = 0),
                star (symIso n x p2) * symIso n x q2 := by
              rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro a _
              by_cases hxa : x a = 0
              · rw [if_pos hxa, if_pos hxa, hupd x a hxa]
              · simp [hxa]
          _ = ((n - popcount x : ℕ) : ℂ) * (star (symIso n x p2) * symIso n x q2) := by
              rw [Finset.sum_const, hcnt, nsmul_eq_mul]
      simp_rw [hinner]
      have hfactor :
          (∑ x : Qubits n, ((n - popcount x : ℕ) : ℂ) * (star (symIso n x p2) * symIso n x q2)) =
          ((n - p2.val : ℕ) : ℂ) * ∑ x : Qubits n, star (symIso n x p2) * symIso n x q2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
        by_cases hx : popcount x = p2.val
        · rw [hx]
        · simp [symIso, hx]
      rw [hfactor]
      have horth := congrFun (congrFun (symIso_orth n) p2) q2
      simp only [mul_apply, conjTranspose_apply, one_apply] at horth
      rw [horth]
      by_cases h : p2 = q2 <;> simp [h]
    rw [hsum00]; by_cases h : p2 = q2 <;> simp [h]
  · -- Case (0, 1): SmMat n p2 q2
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one, laxMat,
      Matrix.of_apply, Prod.mk.injEq, zero_ne_one, false_and, ↓reduceIte, mul_zero, zero_add]
    have hinner : ∀ x : Qubits n,
        (∑ a : Fin n, star (symIso n x p2) * (if x a = 1 then symIso n (Function.update x a 0) q2 else 0)) =
        if popcount x = p2.val ∧ p2.val = q2.val + 1 then
          ((p2.val : ℕ) : ℂ) *
            ((1 / Real.sqrt (Nat.choose n p2.val : ℝ) : ℝ) : ℂ) *
            ((1 / Real.sqrt (Nat.choose n q2.val : ℝ) : ℝ) : ℂ)
        else 0 := by
      intro x
      by_cases hpx : popcount x = p2.val
      · by_cases hpq : p2.val = q2.val + 1
        · rw [if_pos ⟨hpx, hpq⟩]
          calc (∑ a : Fin n, star (symIso n x p2) * (if x a = 1 then symIso n (Function.update x a 0) q2 else 0))
              = ∑ a ∈ Finset.univ.filter (fun a : Fin n => x a = 1),
                  ((1 / Real.sqrt (Nat.choose n p2.val : ℝ) : ℝ) : ℂ) *
                  ((1 / Real.sqrt (Nat.choose n q2.val : ℝ) : ℝ) : ℂ) := by
                rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro a _
                by_cases hxa : x a = 1
                · have hpop' : popcount (Function.update x a 0) = q2.val := by
                    have := popcount_update_zero x a hxa; omega
                  simp [hxa, symIso, hpx, hpop']
                · simp [hxa]
            _ = _ := by
                rw [Finset.sum_const, nsmul_eq_mul]
                change ((popcount x : ℕ) : ℂ) * _ = _
                rw [hpx]; ring
        · rw [if_neg (fun h => hpq h.2)]
          apply Finset.sum_eq_zero; intro a _
          by_cases hxa : x a = 1
          · have hpop' : popcount (Function.update x a 0) ≠ q2.val := by
              have := popcount_update_zero x a hxa; omega
            simp [hxa, symIso, hpop']
          · simp [hxa]
      · rw [if_neg (fun h => hpx h.1)]
        apply Finset.sum_eq_zero; intro a _
        simp [symIso, hpx]
    simp_rw [hinner]
    by_cases hpq : p2.val = q2.val + 1
    · have hsm : SmMat n p2 q2 = ((Real.sqrt (((q2.val : ℝ) + 1) * ((n : ℝ) - (q2.val : ℝ))) : ℝ) : ℂ) := by
        simp [SmMat, SpMat, hpq.symm]
      rw [hsm]
      have hfilt : (∑ x : Qubits n,
          if popcount x = p2.val ∧ p2.val = q2.val + 1 then
            ((p2.val : ℕ) : ℂ) *
              ((1 / Real.sqrt (Nat.choose n p2.val : ℝ) : ℝ) : ℂ) *
              ((1 / Real.sqrt (Nat.choose n q2.val : ℝ) : ℝ) : ℂ)
          else 0) =
          ((Nat.choose n p2.val : ℝ) : ℂ) *
            (((p2.val : ℕ) : ℂ) *
              ((1 / Real.sqrt (Nat.choose n p2.val : ℝ) : ℝ) : ℂ) *
              ((1 / Real.sqrt (Nat.choose n q2.val : ℝ) : ℝ) : ℂ)) := by
        rw [← Finset.sum_filter]
        have hfeq : (Finset.univ.filter fun x : Qubits n => popcount x = p2.val ∧ p2.val = q2.val + 1) =
            Finset.univ.filter (fun x : Qubits n => popcount x = p2.val) := by
          ext x; simp [hpq]
        rw [hfeq, Finset.sum_const, card_popcount_eq, nsmul_eq_mul]; push_cast; rfl
      rw [hfilt]
      -- Real identity: C(n, p2) * p2 / (sqrt(C(n, p2)) * sqrt(C(n, q2))) = sqrt((q2+1)*(n-q2))!
      have hchoose_id : (Nat.choose n p2.val : ℝ) * (p2.val : ℝ) =
          (Nat.choose n q2.val : ℝ) * ((n : ℝ) - (q2.val : ℝ)) := by
        have hnat : Nat.choose n (q2.val + 1) * (q2.val + 1) = Nat.choose n q2.val * (n - q2.val) := by
          have := Nat.choose_succ_right_eq n q2.val; omega
        rw [hpq]
        have hle : q2.val ≤ n := by omega
        have hcast := congrArg (Nat.cast (R := ℝ)) hnat
        push_cast [Nat.cast_sub hle] at hcast
        simpa [hpq] using hcast
      have hreal : (Nat.choose n p2.val : ℝ) *
          ((p2.val : ℝ) * (1 / Real.sqrt (Nat.choose n p2.val : ℝ)) *
            (1 / Real.sqrt (Nat.choose n q2.val : ℝ))) =
          Real.sqrt (((q2.val : ℝ) + 1) * ((n : ℝ) - (q2.val : ℝ))) := by
        have hsp : 0 < Real.sqrt (Nat.choose n p2.val : ℝ) := Real.sqrt_pos.mpr hpos_p
        have hsq : 0 < Real.sqrt (Nat.choose n q2.val : ℝ) := Real.sqrt_pos.mpr hpos_q
        have hnonneg : 0 ≤ (Nat.choose n p2.val : ℝ) *
            ((p2.val : ℝ) * (1 / Real.sqrt (Nat.choose n p2.val : ℝ)) *
              (1 / Real.sqrt (Nat.choose n q2.val : ℝ))) := by positivity
        have hsq_eq : ((Nat.choose n p2.val : ℝ) *
            ((p2.val : ℝ) * (1 / Real.sqrt (Nat.choose n p2.val : ℝ)) *
              (1 / Real.sqrt (Nat.choose n q2.val : ℝ)))) ^ 2 =
            ((q2.val : ℝ) + 1) * ((n : ℝ) - (q2.val : ℝ)) := by
          rw [mul_pow, mul_pow, mul_pow, one_div, one_div, inv_pow, inv_pow, Real.sq_sqrt (le_of_lt hpos_p), Real.sq_sqrt (le_of_lt hpos_q)]
          field_simp [ne_of_gt hpos_p, ne_of_gt hpos_q]
          have hp2r : (p2.val : ℝ) = (q2.val : ℝ) + 1 := by exact_mod_cast hpq
          calc (Nat.choose n p2.val : ℝ) * (p2.val : ℝ) ^ 2
              = ((Nat.choose n p2.val : ℝ) * (p2.val : ℝ)) * (p2.val : ℝ) := by ring
            _ = ((Nat.choose n q2.val : ℝ) * ((n : ℝ) - (q2.val : ℝ))) * ((q2.val : ℝ) + 1) := by rw [hchoose_id, hp2r]
            _ = _ := by ring
        rw [← Real.sqrt_sq hnonneg, hsq_eq]
      rw [← hreal]; simp only [one_div, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    · simp [SmMat, SpMat, hpq, Ne.symm hpq]
  · -- Case (1, 0): SpMat n p2 q2
    simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Fin.val_one, Fin.val_zero, laxMat,
      Matrix.of_apply, Prod.mk.injEq, one_ne_zero, false_and, ↓reduceIte, mul_zero, zero_add]
    have hinner : ∀ x : Qubits n,
        (∑ a : Fin n, star (symIso n x p2) * (if x a = 0 then symIso n (Function.update x a 1) q2 else 0)) =
        if popcount x = p2.val ∧ q2.val = p2.val + 1 then
          ((n - p2.val : ℕ) : ℂ) *
            ((1 / Real.sqrt (Nat.choose n p2.val : ℝ) : ℝ) : ℂ) *
            ((1 / Real.sqrt (Nat.choose n q2.val : ℝ) : ℝ) : ℂ)
        else 0 := by
      intro x
      by_cases hpx : popcount x = p2.val
      · by_cases hpq : q2.val = p2.val + 1
        · rw [if_pos ⟨hpx, hpq⟩]
          have hcnt : (Finset.univ.filter fun a : Fin n => x a = 0).card = n - p2.val := by
            have hdisj : (Finset.univ.filter fun a : Fin n => x a = 0).card +
                (Finset.univ.filter fun a : Fin n => x a = 1).card = n := by
              rw [← Finset.card_union_of_disjoint]
              · have hun : (Finset.univ.filter fun a : Fin n => x a = 0) ∪
                    (Finset.univ.filter fun a : Fin n => x a = 1) = Finset.univ := by
                  ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                  generalize hv : x a = v; fin_cases v <;> simp
                rw [hun, Finset.card_univ, Fintype.card_fin]
              · rw [Finset.disjoint_filter]; intro a _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
            change (Finset.univ.filter fun a : Fin n => x a = 0).card + popcount x = n at hdisj
            omega
          calc (∑ a : Fin n, star (symIso n x p2) * (if x a = 0 then symIso n (Function.update x a 1) q2 else 0))
              = ∑ a ∈ Finset.univ.filter (fun a : Fin n => x a = 0),
                  ((1 / Real.sqrt (Nat.choose n p2.val : ℝ) : ℝ) : ℂ) *
                  ((1 / Real.sqrt (Nat.choose n q2.val : ℝ) : ℝ) : ℂ) := by
                rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro a _
                by_cases hxa : x a = 0
                · have hpop' : popcount (Function.update x a 1) = q2.val := by
                    have := popcount_update_one x a hxa; omega
                  simp [hxa, symIso, hpx, hpop']
                · simp [hxa]
            _ = _ := by rw [Finset.sum_const, hcnt, nsmul_eq_mul]; ring
        · rw [if_neg (fun h => hpq h.2)]
          apply Finset.sum_eq_zero; intro a _
          by_cases hxa : x a = 0
          · have hpop' : popcount (Function.update x a 1) ≠ q2.val := by
              have := popcount_update_one x a hxa; omega
            simp [hxa, symIso, hpop']
          · simp [hxa]
      · rw [if_neg (fun h => hpx h.1)]
        apply Finset.sum_eq_zero; intro a _
        simp [symIso, hpx]
    simp_rw [hinner]
    by_cases hpq : q2.val = p2.val + 1
    · have hsp_eq : SpMat n p2 q2 = ((Real.sqrt (((p2.val : ℝ) + 1) * ((n : ℝ) - (p2.val : ℝ))) : ℝ) : ℂ) := by
        simp [SpMat, hpq.symm]
      rw [hsp_eq]
      have hfilt : (∑ x : Qubits n,
          if popcount x = p2.val ∧ q2.val = p2.val + 1 then
            ((n - p2.val : ℕ) : ℂ) *
              ((1 / Real.sqrt (Nat.choose n p2.val : ℝ) : ℝ) : ℂ) *
              ((1 / Real.sqrt (Nat.choose n q2.val : ℝ) : ℝ) : ℂ)
          else 0) =
          ((Nat.choose n p2.val : ℝ) : ℂ) *
            (((n - p2.val : ℕ) : ℂ) *
              ((1 / Real.sqrt (Nat.choose n p2.val : ℝ) : ℝ) : ℂ) *
              ((1 / Real.sqrt (Nat.choose n q2.val : ℝ) : ℝ) : ℂ)) := by
        rw [← Finset.sum_filter]
        have hfeq : (Finset.univ.filter fun x : Qubits n => popcount x = p2.val ∧ q2.val = p2.val + 1) =
            Finset.univ.filter (fun x : Qubits n => popcount x = p2.val) := by
          ext x; simp [hpq]
        rw [hfeq, Finset.sum_const, card_popcount_eq, nsmul_eq_mul]; push_cast; rfl
      rw [hfilt]
      have hle : p2.val ≤ n := by omega
      have hchoose_id : (Nat.choose n p2.val : ℝ) * ((n : ℝ) - (p2.val : ℝ)) =
          (Nat.choose n q2.val : ℝ) * ((p2.val : ℝ) + 1) := by
        have hnat : Nat.choose n (p2.val + 1) * (p2.val + 1) = Nat.choose n p2.val * (n - p2.val) := by
          have := Nat.choose_succ_right_eq n p2.val; omega
        rw [hpq]
        have hcast := congrArg (Nat.cast (R := ℝ)) hnat.symm
        push_cast [Nat.cast_sub hle] at hcast
        simpa [hpq] using hcast
      have hreal : (Nat.choose n p2.val : ℝ) *
          (((n - p2.val : ℕ) : ℝ) * (1 / Real.sqrt (Nat.choose n p2.val : ℝ)) *
            (1 / Real.sqrt (Nat.choose n q2.val : ℝ))) =
          Real.sqrt (((p2.val : ℝ) + 1) * ((n : ℝ) - (p2.val : ℝ))) := by
        have hsp : 0 < Real.sqrt (Nat.choose n p2.val : ℝ) := Real.sqrt_pos.mpr hpos_p
        have hsq : 0 < Real.sqrt (Nat.choose n q2.val : ℝ) := Real.sqrt_pos.mpr hpos_q
        have hnonneg : 0 ≤ (Nat.choose n p2.val : ℝ) *
            (((n - p2.val : ℕ) : ℝ) * (1 / Real.sqrt (Nat.choose n p2.val : ℝ)) *
              (1 / Real.sqrt (Nat.choose n q2.val : ℝ))) := by positivity
        have hsq_eq : ((Nat.choose n p2.val : ℝ) *
            (((n - p2.val : ℕ) : ℝ) * (1 / Real.sqrt (Nat.choose n p2.val : ℝ)) *
              (1 / Real.sqrt (Nat.choose n q2.val : ℝ)))) ^ 2 =
            ((p2.val : ℝ) + 1) * ((n : ℝ) - (p2.val : ℝ)) := by
          rw [Nat.cast_sub hle, mul_pow, mul_pow, mul_pow, one_div, one_div, inv_pow, inv_pow, Real.sq_sqrt (le_of_lt hpos_p), Real.sq_sqrt (le_of_lt hpos_q)]
          field_simp [ne_of_gt hpos_p, ne_of_gt hpos_q]
          nlinarith [hchoose_id]
        rw [← Real.sqrt_sq hnonneg, hsq_eq]
      rw [← hreal]; simp only [one_div, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    · simp [SpMat, hpq, Ne.symm hpq]
  · -- Case (1, 1): diagonal u + p2
    simp only [Fin.mk_one, Fin.isValue, Fin.val_one, laxMat, Matrix.of_apply, Prod.mk.injEq,
      true_and]
    have hsum11 :
        (∑ x : Qubits n, ∑ a : Fin n,
          star (symIso n x p2) * (if x a = 1 then symIso n (Function.update x a 1) q2 else 0)) =
        if p2 = q2 then (p2.val : ℂ) else 0 := by
      have hupd : ∀ (x : Qubits n) (a : Fin n), x a = 1 → Function.update x a 1 = x := by
        intro x a hxa; funext i; by_cases h : i = a
        · subst h; simp [hxa]
        · exact Function.update_of_ne h _ _
      have hinner : ∀ x : Qubits n,
          (∑ a : Fin n, star (symIso n x p2) * (if x a = 1 then symIso n (Function.update x a 1) q2 else 0)) =
          ((popcount x : ℕ) : ℂ) * (star (symIso n x p2) * symIso n x q2) := by
        intro x
        calc (∑ a : Fin n, star (symIso n x p2) * (if x a = 1 then symIso n (Function.update x a 1) q2 else 0))
            = ∑ a ∈ Finset.univ.filter (fun a : Fin n => x a = 1),
                star (symIso n x p2) * symIso n x q2 := by
              rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro a _
              by_cases hxa : x a = 1
              · rw [if_pos hxa, if_pos hxa, hupd x a hxa]
              · simp [hxa]
          _ = ((popcount x : ℕ) : ℂ) * (star (symIso n x p2) * symIso n x q2) := by
              rw [Finset.sum_const, nsmul_eq_mul]; rfl
      simp_rw [hinner]
      have hfactor :
          (∑ x : Qubits n, ((popcount x : ℕ) : ℂ) * (star (symIso n x p2) * symIso n x q2)) =
          (p2.val : ℂ) * ∑ x : Qubits n, star (symIso n x p2) * symIso n x q2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
        by_cases hx : popcount x = p2.val
        · rw [hx]
        · simp [symIso, hx]
      rw [hfactor]
      have horth := congrFun (congrFun (symIso_orth n) p2) q2
      simp only [mul_apply, conjTranspose_apply, one_apply] at horth
      rw [horth]
      by_cases h : p2 = q2 <;> simp [h]
    rw [hsum11]; by_cases h : p2 = q2 <;> simp [h]


/-! ## 3. Exact Intertwining `R_braid · L₁(w+v) · L₂(v) = L₁(v) · L₂(w+v) · R_braid` & `SU(2)` Invariance -/

/-- Auxiliary-first Lax embedding `lax1 n u` acting on `(Fin 2, site 1)` of `Fin 2 × Site2 n`. -/
def lax1 (n : ℕ) (u : ℂ) : Matrix (Fin 2 × Site2 n) (Fin 2 × Site2 n) ℂ :=
  Matrix.of fun p q => if p.2.2 = q.2.2 then laxMat n u (p.1, p.2.1) (q.1, q.2.1) else 0

/-- Auxiliary-first Lax embedding `lax2 n u` acting on `(Fin 2, site 2)` of `Fin 2 × Site2 n`. -/
def lax2 (n : ℕ) (u : ℂ) : Matrix (Fin 2 × Site2 n) (Fin 2 × Site2 n) ℂ :=
  Matrix.of fun p q => if p.2.1 = q.2.1 then laxMat n u (p.1, p.2.2) (q.1, q.2.2) else 0

/-- Lift a `Site2 n` operator `M` to `Fin 2 × Site2 n` acting trivially on the auxiliary qubit. -/
def liftAux2 (n : ℕ) (M : Matrix (Site2 n) (Site2 n) ℂ) :
    Matrix (Fin 2 × Site2 n) (Fin 2 × Site2 n) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then M p.2 q.2 else 0

lemma liftAux2_mul (n : ℕ) (A B : Matrix (Site2 n) (Site2 n) ℂ) :
    liftAux2 n (A * B) = liftAux2 n A * liftAux2 n B := by
  ext p q
  simp only [liftAux2, mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h1 : p.1 = q.1
  · rw [if_pos h1]
    symm
    rw [Finset.sum_eq_single p.1]
    · apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      simp [h1]
    · intro b _ hb
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro y _
      simp [Ne.symm hb]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · rw [if_neg h1]
    symm
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro x _
    apply Finset.sum_eq_zero; intro y _
    by_cases hpb : p.1 = b
    · have hbq : b ≠ q.1 := fun h => h1 (hpb.trans h)
      simp [hbq]
    · simp [hpb]

/-- Conjugating `lax1` by `liftAux2 n (swapOp n)` yields `lax2`! -/
lemma swap_conj_lax1 (n : ℕ) (u : ℂ) :
    liftAux2 n (swapOp n) * lax1 n u * liftAux2 n (swapOp n) = lax2 n u := by
  ext p q
  simp only [mul_apply, liftAux2, lax1, lax2, swapOp, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single q.1]
  · rw [Finset.sum_eq_single q.2.2]
    · rw [Finset.sum_eq_single q.2.1]
      · simp only [↓reduceIte, and_self, mul_one]
        rw [Finset.sum_eq_single p.1]
        · rw [Finset.sum_eq_single p.2.2]
          · rw [Finset.sum_eq_single p.2.1]
            · simp only [↓reduceIte, and_self, one_mul]
            · intro b _ hb; simp [Ne.symm hb]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro a _ ha
            apply Finset.sum_eq_zero; intro b _; simp [Ne.symm ha]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro c _ hc
          apply Finset.sum_eq_zero; intro a _
          apply Finset.sum_eq_zero; intro b _; simp [Ne.symm hc]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro b _ hb; simp [hb]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro a _ ha
      apply Finset.sum_eq_zero; intro b _; simp [ha]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · intro c _ hc
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _; simp [hc]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- Conjugating `lax2` by `liftAux2 n (swapOp n)` yields `lax1`! -/
lemma swap_conj_lax2 (n : ℕ) (u : ℂ) :
    liftAux2 n (swapOp n) * lax2 n u * liftAux2 n (swapOp n) = lax1 n u := by
  have hsw2 : liftAux2 n (swapOp n) * liftAux2 n (swapOp n) = liftAux2 n 1 := by
    rw [← liftAux2_mul, swapOp_sq]
  calc liftAux2 n (swapOp n) * lax2 n u * liftAux2 n (swapOp n)
      = (liftAux2 n (swapOp n) * liftAux2 n (swapOp n)) * lax1 n u *
        (liftAux2 n (swapOp n) * liftAux2 n (swapOp n)) := by
          rw [← swap_conj_lax1 n u]; simp only [Matrix.mul_assoc]
    _ = liftAux2 n 1 * lax1 n u * liftAux2 n 1 := by rw [hsw2]
    _ = lax1 n u := by
          have h1 : liftAux2 n (1 : Matrix (Site2 n) (Site2 n) ℂ) = 1 := by
            ext p q; simp only [liftAux2, one_apply, Matrix.of_apply]
            by_cases h : p = q
            · subst h; simp
            · rw [if_neg h]
              by_cases h1 : p.1 = q.1
              · rw [if_pos h1, if_neg (fun h2 => h (Prod.ext h1 h2))]
              · rw [if_neg h1]
          rw [h1, Matrix.one_mul, Matrix.mul_one]

/-- Split `Qubits (2 * n + 1)` into `(x_{2n} : Fin 2, (x_{0..n-1}, x_{n..2n-1}))`. -/
def splitAux2 (n : ℕ) (x : Qubits (2 * n + 1)) : Fin 2 × Qubits n × Qubits n :=
  (x ⟨2 * n, by omega⟩,
   (fun i => x ⟨i.val, by omega⟩, fun i => x ⟨n + i.val, by omega⟩))

def equivAux2 (n : ℕ) : Qubits (2 * n + 1) ≃ Fin 2 × Qubits n × Qubits n where
  toFun := splitAux2 n
  invFun p i :=
    if h1 : i.val < n then p.2.1 ⟨i.val, h1⟩
    else if h2 : i.val < 2 * n then p.2.2 ⟨i.val - n, by omega⟩
    else p.1
  left_inv x := by
    funext i
    by_cases h1 : i.val < n
    · simp [splitAux2, h1]
    · by_cases h2 : i.val < 2 * n
      · simp only [splitAux2, h1, h2, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
      · have hi : i = ⟨2 * n, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
        rw [hi]; simp [splitAux2]
  right_inv p := by
    rcases p with ⟨b, x1, x2⟩
    apply Prod.ext
    · simp only [splitAux2]; rw [dif_neg (by omega), dif_neg (by omega)]
    · apply Prod.ext
      · funext i; simp [splitAux2, i.isLt]
      · funext i; simp only [splitAux2]
        rw [dif_neg (by omega), dif_pos (by omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)

/-- Isometry `symIsoAux2 n : Fin 2 × V_S ⊗ V_S ↪ (ℂ²)^{\otimes (2n + 1)}`. -/
def symIsoAux2 (n : ℕ) : Matrix (Qubits (2 * n + 1)) (Fin 2 × Site2 n) ℂ :=
  Matrix.of fun x p =>
    if (splitAux2 n x).1 = p.1 then
      symIso n (splitAux2 n x).2.1 p.2.1 * symIso n (splitAux2 n x).2.2 p.2.2
    else 0

lemma symIsoAux2_proj_fixes (n : ℕ) (ψ : Qubits (2 * n + 1) → ℂ)
    (hA : IsSymOn (2 * n + 1) (blockList (2 * n + 1) 0 n (by omega)) ψ)
    (hB : IsSymOn (2 * n + 1) (blockList (2 * n + 1) n n (by omega)) ψ) :
    (symIsoAux2 n * (symIsoAux2 n)ᴴ) *ᵥ ψ = ψ := by
  have hblkA : ∀ (b : Fin 2) (y2 : Qubits n),
      IsSymOn n (List.finRange n) (fun y1 => ψ ((equivAux2 n).symm (b, y1, y2))) := by
    intro b y2 a _ a' _
    ext y1
    let a3 : Fin (2 * n + 1) := ⟨a.val, by omega⟩
    let a3' : Fin (2 * n + 1) := ⟨a'.val, by omega⟩
    have hmemA : a3 ∈ blockList (2 * n + 1) 0 n (by omega) :=
      (mem_blockList_iff _ a3).mpr ⟨by dsimp [a3]; omega, by dsimp [a3]; omega⟩
    have hmemA' : a3' ∈ blockList (2 * n + 1) 0 n (by omega) :=
      (mem_blockList_iff _ a3').mpr ⟨by dsimp [a3']; omega, by dsimp [a3']; omega⟩
    have h := congrFun (hA a3 hmemA a3' hmemA') ((equivAux2 n).symm (b, y1, y2))
    have hmul : (swapPair (2 * n + 1) a3 a3' *ᵥ ψ) ((equivAux2 n).symm (b, y1, y2)) =
        ψ (swapBits a3 a3' ((equivAux2 n).symm (b, y1, y2))) := by
      simp only [mulVec, dotProduct, swapPair, Matrix.of_apply]
      rw [Finset.sum_eq_single (swapBits a3 a3' ((equivAux2 n).symm (b, y1, y2)))]
      · simp
      · intro z _ hz; simp [hz]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hmul1 : (swapPair n a a' *ᵥ fun y1 => ψ ((equivAux2 n).symm (b, y1, y2))) y1 =
        ψ ((equivAux2 n).symm (b, swapBits a a' y1, y2)) := by
      simp only [mulVec, dotProduct, swapPair, Matrix.of_apply]
      rw [Finset.sum_eq_single (swapBits a a' y1)]
      · simp
      · intro z _ hz; simp [hz]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hsw : swapBits a3 a3' ((equivAux2 n).symm (b, y1, y2)) =
        (equivAux2 n).symm (b, swapBits a a' y1, y2) := by
      funext i
      simp only [swapBits, equivAux2, Equiv.coe_fn_symm_mk]
      by_cases h1 : i.val < n
      · simp only [h1, ↓reduceDIte]
        by_cases ha : i = a3
        · have ha' : (⟨i.val, h1⟩ : Fin n) = a := Fin.ext (by simpa [a3] using congrArg Fin.val ha)
          rw [if_pos ha, if_pos ha', dif_pos (by dsimp [a3']; omega)]
        · have ha' : (⟨i.val, h1⟩ : Fin n) ≠ a := fun heq => ha (Fin.ext (by simpa [a3] using congrArg Fin.val heq))
          rw [if_neg ha, if_neg ha']
          by_cases hb : i = a3'
          · have hb' : (⟨i.val, h1⟩ : Fin n) = a' := Fin.ext (by simpa [a3'] using congrArg Fin.val hb)
            rw [if_pos hb, if_pos hb', dif_pos (by dsimp [a3]; omega)]
          · have hb' : (⟨i.val, h1⟩ : Fin n) ≠ a' := fun heq => hb (Fin.ext (by simpa [a3'] using congrArg Fin.val heq))
            simp [hb, hb', h1]
      · have hna : i ≠ a3 := fun heq => h1 (by have := congrArg Fin.val heq; dsimp [a3] at this; omega)
        have hnb : i ≠ a3' := fun heq => h1 (by have := congrArg Fin.val heq; dsimp [a3'] at this; omega)
        simp [hna, hnb, h1]
    rw [hmul, hsw] at h
    rw [hmul1, h]
  have hblkB : ∀ (b : Fin 2) (y1 : Qubits n),
      IsSymOn n (List.finRange n) (fun y2 => ψ ((equivAux2 n).symm (b, y1, y2))) := by
    intro b y1 a _ a' _
    ext y2
    let a3 : Fin (2 * n + 1) := ⟨n + a.val, by omega⟩
    let a3' : Fin (2 * n + 1) := ⟨n + a'.val, by omega⟩
    have hmemB : a3 ∈ blockList (2 * n + 1) n n (by omega) :=
      (mem_blockList_iff _ a3).mpr ⟨by dsimp [a3]; omega, by dsimp [a3]; omega⟩
    have hmemB' : a3' ∈ blockList (2 * n + 1) n n (by omega) :=
      (mem_blockList_iff _ a3').mpr ⟨by dsimp [a3']; omega, by dsimp [a3']; omega⟩
    have h := congrFun (hB a3 hmemB a3' hmemB') ((equivAux2 n).symm (b, y1, y2))
    have hmul : (swapPair (2 * n + 1) a3 a3' *ᵥ ψ) ((equivAux2 n).symm (b, y1, y2)) =
        ψ (swapBits a3 a3' ((equivAux2 n).symm (b, y1, y2))) := by
      simp only [mulVec, dotProduct, swapPair, Matrix.of_apply]
      rw [Finset.sum_eq_single (swapBits a3 a3' ((equivAux2 n).symm (b, y1, y2)))]
      · simp
      · intro z _ hz; simp [hz]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hmul1 : (swapPair n a a' *ᵥ fun y2 => ψ ((equivAux2 n).symm (b, y1, y2))) y2 =
        ψ ((equivAux2 n).symm (b, y1, swapBits a a' y2)) := by
      simp only [mulVec, dotProduct, swapPair, Matrix.of_apply]
      rw [Finset.sum_eq_single (swapBits a a' y2)]
      · simp
      · intro z _ hz; simp [hz]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hsw : swapBits a3 a3' ((equivAux2 n).symm (b, y1, y2)) =
        (equivAux2 n).symm (b, y1, swapBits a a' y2) := by
      funext i
      simp only [swapBits, equivAux2, Equiv.coe_fn_symm_mk]
      by_cases h1 : i.val < n
      · have hna : i ≠ a3 := fun heq => by have := congrArg Fin.val heq; dsimp [a3] at this; omega
        have hnb : i ≠ a3' := fun heq => by have := congrArg Fin.val heq; dsimp [a3'] at this; omega
        simp [hna, hnb, h1]
      · by_cases h2 : i.val < 2 * n
        · simp only [h1, h2, ↓reduceDIte]
          by_cases ha : i = a3
          · have ha' : (⟨i.val - n, by omega⟩ : Fin n) = a :=
              Fin.ext (by have := congrArg Fin.val ha; dsimp [a3] at this; dsimp; omega)
            rw [if_pos ha, if_pos ha', dif_neg (by dsimp [a3']; omega), dif_pos (by dsimp [a3']; omega)]
            congr 1; exact Fin.ext (by simp [a3'])
          · have ha' : (⟨i.val - n, by omega⟩ : Fin n) ≠ a :=
              fun heq => ha (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; dsimp [a3]; omega))
            by_cases hb : i = a3'
            · have hb' : (⟨i.val - n, by omega⟩ : Fin n) = a' :=
                Fin.ext (by have := congrArg Fin.val hb; dsimp [a3'] at this; dsimp; omega)
              rw [if_neg ha, if_neg ha', if_pos hb, if_pos hb', dif_neg (by dsimp [a3]; omega), dif_pos (by dsimp [a3]; omega)]
              congr 1; exact Fin.ext (by simp [a3])
            · have hb' : (⟨i.val - n, by omega⟩ : Fin n) ≠ a' :=
                fun heq => hb (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; dsimp [a3']; omega))
              simp [ha, ha', hb, hb', h1, h2]
        · have hna : i ≠ a3 := fun heq => by have := congrArg Fin.val heq; dsimp [a3] at this; omega
          have hnb : i ≠ a3' := fun heq => by have := congrArg Fin.val heq; dsimp [a3'] at this; omega
          simp [hna, hnb, h1, h2]
    rw [hmul, hsw] at h
    rw [hmul1, h]
  ext x
  set P1 := symIso n * (symIso n)ᴴ
  have hP1 : ∀ (φ : Qubits n → ℂ), IsSymOn n (List.finRange n) φ → ∀ z, (P1 *ᵥ φ) z = φ z :=
    fun φ hφ z => congrFun (symIso_proj_fixes_sym n φ hφ) z
  have hP2 : ∀ (x y : Qubits (2 * n + 1)),
      (symIsoAux2 n * (symIsoAux2 n)ᴴ) x y =
      if (splitAux2 n x).1 = (splitAux2 n y).1 then
        P1 (splitAux2 n x).2.1 (splitAux2 n y).2.1 * P1 (splitAux2 n x).2.2 (splitAux2 n y).2.2
      else 0 := by
    intro x y
    simp only [P1, mul_apply, conjTranspose_apply, symIsoAux2, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (splitAux2 n x).1]
    · by_cases hxy : (splitAux2 n x).1 = (splitAux2 n y).1
      · simp only [hxy, ↓reduceIte]
        symm
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a1 _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a2 _
        simp only [star_mul']; ring
      · simp [hxy, Ne.symm hxy]
    · intro b _ hb
      apply Finset.sum_eq_zero; intro a1 _
      apply Finset.sum_eq_zero; intro a2 _
      simp [Ne.symm hb]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  simp only [mulVec, dotProduct]
  simp_rw [hP2]
  rw [← (equivAux2 n).symm.sum_comp]
  have heq : ∀ z : Fin 2 × Qubits n × Qubits n, splitAux2 n ((equivAux2 n).symm z) = z :=
    fun z => (equivAux2 n).apply_symm_apply z
  simp_rw [heq, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (splitAux2 n x).1]
  · simp only [↓reduceIte]
    calc (∑ y1 : Qubits n, ∑ y2 : Qubits n,
            P1 (splitAux2 n x).2.1 y1 * P1 (splitAux2 n x).2.2 y2 *
            ψ ((equivAux2 n).symm ((splitAux2 n x).1, y1, y2)))
        = ∑ y1 : Qubits n, P1 (splitAux2 n x).2.1 y1 *
            (P1 *ᵥ fun y2 => ψ ((equivAux2 n).symm ((splitAux2 n x).1, y1, y2))) (splitAux2 n x).2.2 := by
            apply Finset.sum_congr rfl; intro y1 _
            simp only [mulVec, dotProduct, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro y2 _; ring
      _ = ∑ y1 : Qubits n, P1 (splitAux2 n x).2.1 y1 *
            ψ ((equivAux2 n).symm ((splitAux2 n x).1, y1, (splitAux2 n x).2.2)) := by
            apply Finset.sum_congr rfl; intro y1 _
            rw [hP1 _ (hblkB (splitAux2 n x).1 y1)]
      _ = (P1 *ᵥ fun y1 => ψ ((equivAux2 n).symm ((splitAux2 n x).1, y1, (splitAux2 n x).2.2))) (splitAux2 n x).2.1 := by
            simp only [mulVec, dotProduct]
      _ = ψ ((equivAux2 n).symm ((splitAux2 n x).1, (splitAux2 n x).2.1, (splitAux2 n x).2.2)) := by
            rw [hP1 _ (hblkA (splitAux2 n x).1 (splitAux2 n x).2.2)]
      _ = ψ x := by
            congr 1; exact (equivAux2 n).symm_apply_apply x
  · intro b _ hb
    apply Finset.sum_eq_zero; intro y1 _
    apply Finset.sum_eq_zero; intro y2 _
    simp [Ne.symm hb]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- **KRS Intertwining Theorem**: For all `n ≥ 1` and all `w, v : ℂ`:
`liftAux2 n (R_braid n w) * lax1 n (w + v) * lax2 n v = lax1 n v * lax2 n (w + v) * liftAux2 n (R_braid n w)`. -/
theorem R_braid_L_intertwine (n : ℕ) (hn : 1 ≤ n) (w v : ℂ) :
    liftAux2 n (R_braid n w) * lax1 n (w + v) * lax2 n v =
    lax1 n v * lax2 n (w + v) * liftAux2 n (R_braid n w) := by
  -- First prove for any u, v with scalar factor c(u) * c(v) ≠ 0, then note both sides are
  -- quadratic polynomials in v (we only need large real v anyway, or prove for all v by
  -- evaluating at 3 points — wait: even better, prove the polynomial identity directly!).
  -- Actually: let's prove for ANY u, v such that ∏_{r=1}^{n-1} (u + r) ≠ 0 and ∏_{r=1}^{n-1} (v + r) ≠ 0
  -- that liftAux2 n (R_phys n (u - v)) * lax1 n u * lax2 n v = lax2 n v * lax1 n u * liftAux2 n (R_phys n (u - v))!
  let A := blockList (2 * n + 1) 0 n (by omega)
  let B := blockList (2 * n + 1) n n (by omega)
  let c : Fin (2 * n + 1) := ⟨2 * n, by omega⟩
  have hndA : A.Nodup := blockList_nodup _ _ _ _
  have hndB : B.Nodup := blockList_nodup _ _ _ _
  have hAB : ∀ a ∈ A, a ∉ B := fun a ha hb => by
    have h1 := (mem_blockList_iff _ a).mp ha
    have h2 := (mem_blockList_iff _ a).mp hb; omega
  have hcA : c ∉ A := fun hc => by have := (mem_blockList_iff _ c).mp hc; dsimp [c] at this; omega
  have hcB : c ∉ B := fun hc => by have := (mem_blockList_iff _ c).mp hc; dsimp [c] at this; omega
  have hAne : A ≠ [] := by
    intro h; have := congrArg List.length h; simp [A, blockList] at this; omega
  have hBne : B ≠ [] := by
    intro h; have := congrArg List.length h; simp [B, blockList] at this; omega
  let S := symIsoAux2 n
  let P := S * Sᴴ
  -- Every column of S is symmetric on A and B!
  have hS_sym : ∀ (q : Fin 2 × Site2 n),
      IsSymOn (2 * n + 1) A (fun x => S x q) ∧ IsSymOn (2 * n + 1) B (fun x => S x q) := by
    intro q
    have hcol : ∀ (a a' : Fin (2 * n + 1))
        (hpop : ∀ x : Qubits (2 * n + 1),
          (splitAux2 n (swapBits a a' x)).1 = (splitAux2 n x).1 ∧
          popcount (splitAux2 n (swapBits a a' x)).2.1 = popcount (splitAux2 n x).2.1 ∧
          popcount (splitAux2 n (swapBits a a' x)).2.2 = popcount (splitAux2 n x).2.2),
        swapPair (2 * n + 1) a a' *ᵥ (fun x => S x q) = fun x => S x q := by
      intro a a' hpop; ext x
      simp only [mulVec, dotProduct, swapPair, Matrix.of_apply]
      rw [Finset.sum_eq_single (swapBits a a' x)]
      · simp only [↓reduceIte, one_mul, S, symIsoAux2, symIso, Matrix.of_apply]
        have hp := hpop x; rw [hp.1, hp.2.1, hp.2.2]
      · intro z _ hz; simp [hz]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    refine ⟨?_, ?_⟩
    · intro a ha a' ha'
      have ha_lt : a.val < n := by have := ((mem_blockList_iff _ a).mp ha).2; omega
      have ha'_lt : a'.val < n := by have := ((mem_blockList_iff _ a').mp ha').2; omega
      apply hcol a a'; intro x
      have h0 : (splitAux2 n (swapBits a a' x)).1 = (splitAux2 n x).1 := by
        simp only [splitAux2, swapBits]
        have h1 : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) ≠ a' := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg h1, if_neg h2]
      have h1 : (splitAux2 n (swapBits a a' x)).2.1 = swapBits ⟨a.val, ha_lt⟩ ⟨a'.val, ha'_lt⟩ (splitAux2 n x).2.1 := by
        funext i; simp only [splitAux2, swapBits]
        by_cases hia : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) = a
        · have hia' : i = ⟨a.val, ha_lt⟩ := Fin.ext (by simpa using congrArg Fin.val hia)
          rw [if_pos hia, if_pos hia']
        · have hia' : i ≠ ⟨a.val, ha_lt⟩ := fun h => hia (Fin.ext (by simpa using congrArg Fin.val h))
          rw [if_neg hia, if_neg hia']
          by_cases hib : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) = a'
          · have hib' : i = ⟨a'.val, ha'_lt⟩ := Fin.ext (by simpa using congrArg Fin.val hib)
            rw [if_pos hib, if_pos hib']
          · have hib' : i ≠ ⟨a'.val, ha'_lt⟩ := fun h => hib (Fin.ext (by simpa using congrArg Fin.val h))
            rw [if_neg hib, if_neg hib']
      have h2 : (splitAux2 n (swapBits a a' x)).2.2 = (splitAux2 n x).2.2 := by
        funext i; simp only [splitAux2, swapBits]
        have h1 : (⟨n + i.val, by omega⟩ : Fin (2 * n + 1)) ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨n + i.val, by omega⟩ : Fin (2 * n + 1)) ≠ a' := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg h1, if_neg h2]
      rw [h0, h1, h2, popcount_swapBits]; exact ⟨rfl, rfl, rfl⟩
    · intro b hb b' hb'
      have hb_b := (mem_blockList_iff _ b).mp hb
      have hb'_b := (mem_blockList_iff _ b').mp hb'
      apply hcol b b'; intro x
      have h0 : (splitAux2 n (swapBits b b' x)).1 = (splitAux2 n x).1 := by
        simp only [splitAux2, swapBits]
        have h1 : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) ≠ b := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) ≠ b' := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg h1, if_neg h2]
      have h1 : (splitAux2 n (swapBits b b' x)).2.1 = (splitAux2 n x).2.1 := by
        funext i; simp only [splitAux2, swapBits]
        have h1 : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ≠ b := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ≠ b' := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg h1, if_neg h2]
      have h2 : (splitAux2 n (swapBits b b' x)).2.2 =
          swapBits ⟨b.val - n, by omega⟩ ⟨b'.val - n, by omega⟩ (splitAux2 n x).2.2 := by
        funext i; simp only [splitAux2, swapBits]
        by_cases hia : (⟨n + i.val, by omega⟩ : Fin (2 * n + 1)) = b
        · have hia' : i = ⟨b.val - n, by omega⟩ := Fin.ext (by have := congrArg Fin.val hia; dsimp only [Fin.val_mk] at this ⊢; omega)
          rw [if_pos hia, if_pos hia']; congr 1; exact Fin.ext (by dsimp only; omega)
        · have hia' : i ≠ ⟨b.val - n, by omega⟩ := fun h => hia (Fin.ext (by have := congrArg Fin.val h; dsimp only [Fin.val_mk] at this ⊢; omega))
          rw [if_neg hia, if_neg hia']
          by_cases hib : (⟨n + i.val, by omega⟩ : Fin (2 * n + 1)) = b'
          · have hib' : i = ⟨b'.val - n, by omega⟩ := Fin.ext (by have := congrArg Fin.val hib; dsimp only [Fin.val_mk] at this ⊢; omega)
            rw [if_pos hib, if_pos hib']; congr 1; exact Fin.ext (by dsimp only; omega)
          · have hib' : i ≠ ⟨b'.val - n, by omega⟩ := fun h => hib (Fin.ext (by have := congrArg Fin.val h; dsimp only [Fin.val_mk] at this ⊢; omega))
            rw [if_neg hib, if_neg hib']
      rw [h0, h1, h2, popcount_swapBits]; exact ⟨rfl, rfl, rfl⟩
  -- Helper: conjugation of R_list2 A B w by S is liftAux2 n (R_phys n w)!
  have hR_AB : ∀ s : ℂ, Sᴴ * R_list2 (2 * n + 1) A B s * S = liftAux2 n (R_phys n s) := by
    intro s
    -- Prove R_list2 (2*n+1) A B s acts trivially on qubit 2*n and as R_list2 (2*n) on 0..2n-1
    let lift2 : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ →
        Matrix (Qubits (2 * n + 1)) (Qubits (2 * n + 1)) ℂ :=
      fun M => Matrix.of fun x y =>
        if (splitAux2 n x).1 = (splitAux2 n y).1 then
          M ((equivQubits2 n).symm (splitAux2 n x).2) ((equivQubits2 n).symm (splitAux2 n y).2)
        else 0
    have hlift_eq : R_list2 (2 * n + 1) A B s =
        lift2 (R_list2 (2 * n) (blockList (2 * n) 0 n (by omega)) (blockList (2 * n) n n (by omega)) s) := by
      have hmul : ∀ X Y : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ, lift2 (X * Y) = lift2 X * lift2 Y := by
        intro X Y; ext x y
        simp only [lift2, mul_apply, Matrix.of_apply]
        rw [← (equivAux2 n).symm.sum_comp]
        have heq : ∀ z : Fin 2 × Qubits n × Qubits n, splitAux2 n ((equivAux2 n).symm z) = z :=
          fun z => (equivAux2 n).apply_symm_apply z
        simp_rw [heq, Fintype.sum_prod_type]
        by_cases h1 : (splitAux2 n x).1 = (splitAux2 n y).1
        · rw [if_pos h1]; symm
          rw [Finset.sum_eq_single (splitAux2 n x).1]
          · symm; rw [← (equivQubits2 n).symm.sum_comp]
            simp_rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro z1 _
            apply Finset.sum_congr rfl; intro z2 _
            simp [h1]
          · intro b _ hb
            apply Finset.sum_eq_zero; intro z1 _
            apply Finset.sum_eq_zero; intro z2 _; simp [Ne.symm hb]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · rw [if_neg h1]; symm
          apply Finset.sum_eq_zero; intro b _
          apply Finset.sum_eq_zero; intro z1 _
          apply Finset.sum_eq_zero; intro z2 _
          by_cases hxb : (splitAux2 n x).1 = b
          · have hby : b ≠ (splitAux2 n y).1 := fun h => h1 (hxb.trans h)
            simp [hby]
          · simp [hxb]
      have hone : lift2 1 = 1 := by
        ext x y; simp only [lift2, one_apply, Matrix.of_apply]
        by_cases hxy : x = y
        · subst hxy; simp
        · rw [if_neg hxy]
          by_cases h1 : (splitAux2 n x).1 = (splitAux2 n y).1
          · rw [if_pos h1, if_neg]
            intro heq
            have h2 := (equivQubits2 n).symm.injective heq
            exact hxy ((equivAux2 n).injective (show splitAux2 n x = splitAux2 n y from Prod.ext h1 h2))
          · rw [if_neg h1]
      have hpair : ∀ (a b : Fin (2 * n)) (t : ℂ),
          Rpair (2 * n + 1) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ t = lift2 (Rpair (2 * n) a b t) := by
        intro a b t; ext x y
        simp only [Rpair, lift2, Matrix.add_apply, Matrix.smul_apply, one_apply, swapPair,
          Matrix.of_apply, smul_eq_mul]
        have hsw0 : (splitAux2 n (swapBits ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ x)).1 = (splitAux2 n x).1 := by
          simp only [splitAux2, swapBits]
          have h1 : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨a.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have h2 : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨b.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          rw [if_neg h1, if_neg h2]
        have hval : ∀ (z : Qubits (2 * n + 1)) (i : Fin (2 * n)),
            (equivQubits2 n).symm (splitAux2 n z).2 i = z ⟨i.val, by omega⟩ := by
          intro z i; simp only [equivQubits2, Equiv.coe_fn_symm_mk, splitAux2]
          by_cases hi : i.val < n
          · simp [hi]
          · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
        have hsw12 : (equivQubits2 n).symm (splitAux2 n (swapBits ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ x)).2 =
            swapBits a b ((equivQubits2 n).symm (splitAux2 n x).2) := by
          funext i; rw [hval]; simp only [swapBits]
          by_cases ha : i = a
          · subst ha; simp only [↓reduceIte]; rw [hval]
          · have ha' : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨a.val, by omega⟩ :=
              fun h => ha (Fin.ext (by simpa using congrArg Fin.val h))
            rw [if_neg ha, if_neg ha']
            by_cases hb : i = b
            · subst hb; simp only [↓reduceIte]; rw [hval]
            · have hb' : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨b.val, by omega⟩ :=
                fun h => hb (Fin.ext (by simpa using congrArg Fin.val h))
              rw [if_neg hb, if_neg hb', hval]
        by_cases h1 : (splitAux2 n x).1 = (splitAux2 n y).1
        · rw [if_pos h1]
          have hiff1 : x = y ↔ (equivQubits2 n).symm (splitAux2 n x).2 = (equivQubits2 n).symm (splitAux2 n y).2 := by
            constructor
            · intro h; subst h; rfl
            · intro h; exact (equivAux2 n).injective (show splitAux2 n x = splitAux2 n y from Prod.ext h1 ((equivQubits2 n).symm.injective h))
          have hiff2 : y = swapBits ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ x ↔
              (equivQubits2 n).symm (splitAux2 n y).2 = swapBits a b ((equivQubits2 n).symm (splitAux2 n x).2) := by
            rw [← hsw12]; constructor
            · intro h; rw [h]
            · intro h; exact (equivAux2 n).injective
                (show splitAux2 n y = splitAux2 n (swapBits ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ x) from
                  Prod.ext (h1.symm.trans hsw0.symm) ((equivQubits2 n).symm.injective h))
          simp only [hiff1, hiff2]
        · rw [if_neg h1]
          have hne1 : x ≠ y := fun h => h1 (by subst h; rfl)
          have hne2 : y ≠ swapBits ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ x := fun h => h1 (by rw [h, hsw0])
          simp [hne1, hne2]
      have hL1 : ∀ (As : List (Fin (2 * n))) (b : Fin (2 * n)) (t : ℂ),
          R_list1 (2 * n + 1) (As.map fun i => ⟨i.val, by omega⟩) ⟨b.val, by omega⟩ t =
          lift2 (R_list1 (2 * n) As b t) := by
        intro As; induction As with
        | nil => intro b t; simp [R_list1, hone]
        | cons a As ih => intro b t; simp only [List.map_cons, R_list1, hpair, ih, ← hmul]
      have hL2 : ∀ (As Bs : List (Fin (2 * n))) (t : ℂ),
          R_list2 (2 * n + 1) (As.map fun i => ⟨i.val, by omega⟩) (Bs.map fun i => ⟨i.val, by omega⟩) t =
          lift2 (R_list2 (2 * n) As Bs t) := by
        intro As Bs; induction Bs with
        | nil => intro t; simp [R_list2, hone]
        | cons b Bs ih => intro t; simp only [List.map_cons, R_list2, hL1, ih, ← hmul]
      have hm1 : (blockList (2 * n) 0 n (by omega)).map (fun i => (⟨i.val, by omega⟩ : Fin (2 * n + 1))) = A := by
        simp [A, blockList, List.map_map]
      have hm2 : (blockList (2 * n) n n (by omega)).map (fun i => (⟨i.val, by omega⟩ : Fin (2 * n + 1))) = B := by
        simp [B, blockList, List.map_map]
      rw [← hm1, ← hm2]; exact hL2 _ _ s
    rw [hlift_eq]
    -- Now Sᴴ * lift2 M * S = liftAux2 n ((symIso2 n)ᴴ * M * symIso2 n)!
    let M := R_list2 (2 * n) (blockList (2 * n) 0 n (by omega)) (blockList (2 * n) n n (by omega)) s
    change Sᴴ * lift2 M * S = liftAux2 n ((symIso2 n)ᴴ * M * symIso2 n)
    ext p q
    simp only [mul_apply, conjTranspose_apply, S, symIsoAux2, lift2, liftAux2, symIso2, Matrix.of_apply]
    rw [← (equivAux2 n).symm.sum_comp]
    have heq : ∀ z : Fin 2 × Qubits n × Qubits n, splitAux2 n ((equivAux2 n).symm z) = z :=
      fun z => (equivAux2 n).apply_symm_apply z
    simp_rw [heq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q.1]
    · by_cases hpq1 : p.1 = q.1
      · rw [if_pos hpq1]
        symm
        rw [← (equivQubits2 n).symm.sum_comp]
        have heq2 : ∀ z : Qubits n × Qubits n, split2 ((equivQubits2 n).symm z) = z :=
          fun z => (equivQubits2 n).apply_symm_apply z
        simp_rw [heq2, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro y1 _
        apply Finset.sum_congr rfl; intro y2 _
        simp only [↓reduceIte]
        congr 1
        symm
        rw [← (equivAux2 n).symm.sum_comp]
        simp_rw [heq, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single p.1]
        · symm; rw [← (equivQubits2 n).symm.sum_comp]
          simp_rw [heq2, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro x1 _
          apply Finset.sum_congr rfl; intro x2 _
          simp [hpq1]
        · intro b _ hb
          apply Finset.sum_eq_zero; intro x1 _
          apply Finset.sum_eq_zero; intro x2 _; simp [hb]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · rw [if_neg hpq1]
        apply Finset.sum_eq_zero; intro y1 _
        apply Finset.sum_eq_zero; intro y2 _
        rw [mul_eq_zero]; left
        rw [← (equivAux2 n).symm.sum_comp]
        simp_rw [heq, Fintype.sum_prod_type]
        apply Finset.sum_eq_zero; intro b _
        apply Finset.sum_eq_zero; intro x1 _
        apply Finset.sum_eq_zero; intro x2 _
        by_cases hbp : b = p.1
        · have hbq : b ≠ q.1 := fun h => hpq1 (hbp.symm.trans h)
          simp [hbq]
        · simp [hbp]
    · intro b _ hb
      apply Finset.sum_eq_zero; intro y1 _
      apply Finset.sum_eq_zero; intro y2 _; simp [hb]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  -- Next: conjugation of R_list1 A c u by S is (∏ r ∈ range (n-1), (u + r + 1)) • lax1 n u!
  let cfac : ℂ → ℂ := fun t => ∏ r ∈ Finset.range (n - 1), (t + ((r + 1 : ℕ) : ℂ))
  have hR_Ac : ∀ t : ℂ, Sᴴ * R_list1 (2 * n + 1) A c t * S = cfac t • lax1 n t := by
    intro t
    have hmul_col : ∀ q : Fin 2 × Site2 n,
        R_list1 (2 * n + 1) A c t *ᵥ (fun x => S x q) =
        cfac t • ((t • (1 : Matrix (Qubits (2 * n + 1)) (Qubits (2 * n + 1)) ℂ) +
          ∑ a : Fin n, swapPair (2 * n + 1) ⟨a.val, by omega⟩ c) *ᵥ (fun x => S x q)) := by
      intro q
      have hsym := (hS_sym q).1
      have hon := R_list1_on_sym A c hndA hcA hAne t (fun x => S x q) hsym
      have hlen : A.length = n := by simp [A, blockList]
      rw [hlen] at hon
      rw [hon]; congr 1
      simp only [add_mulVec, smul_mulVec, one_mulVec, sum_mulVec]
      congr 1
      -- (A.map f).sum = ∑ a : Fin n, f ⟨a.val, ...⟩
      dsimp only [A, blockList]
      rw [List.map_map, List.map_reverse, List.sum_reverse]
      have hcongr : (List.finRange n).map ((fun a => swapPair (2 * n + 1) a c *ᵥ fun x => S x q) ∘
          fun i : Fin n => (⟨0 + i.val, by omega⟩ : Fin (2 * n + 1))) =
          (List.finRange n).map (fun a : Fin n => swapPair (2 * n + 1) ⟨a.val, by omega⟩ c *ᵥ fun x => S x q) := by
        apply List.map_congr_left; intro a _; simp
      rw [hcongr]
      exact (Fin.sum_univ_def _).symm
    have hmat : Sᴴ * (R_list1 (2 * n + 1) A c t * S) =
        cfac t • (Sᴴ * ((t • (1 : Matrix (Qubits (2 * n + 1)) (Qubits (2 * n + 1)) ℂ) + ∑ a : Fin n, swapPair (2 * n + 1) ⟨a.val, by omega⟩ c) * S)) := by
      ext p q
      have h1 : (Sᴴ * (R_list1 (2 * n + 1) A c t * S)) p q =
          (fun x => star (S x p)) ⬝ᵥ (R_list1 (2 * n + 1) A c t *ᵥ fun x => S x q) := by
        simp only [mul_apply, conjTranspose_apply, mulVec, dotProduct]
      have h2 : (Sᴴ * ((t • (1 : Matrix (Qubits (2 * n + 1)) (Qubits (2 * n + 1)) ℂ) + ∑ a : Fin n, swapPair (2 * n + 1) ⟨a.val, by omega⟩ c) * S)) p q =
          (fun x => star (S x p)) ⬝ᵥ ((t • (1 : Matrix (Qubits (2 * n + 1)) (Qubits (2 * n + 1)) ℂ) + ∑ a : Fin n, swapPair (2 * n + 1) ⟨a.val, by omega⟩ c) *ᵥ fun x => S x q) := by
        simp only [mul_apply, conjTranspose_apply, mulVec, dotProduct]
      rw [Matrix.smul_apply, smul_eq_mul, h1, h2, hmul_col q, dotProduct_smul, smul_eq_mul]
    rw [Matrix.mul_assoc, hmat]; congr 1
    -- Now Sᴴ * ((t • 1 + ∑ a, P_{a, c}) * S) = lax1 n t!
    -- Compare directly with symIsoAux1_conj_sum_swap n t by factoring out the untouched block B!
    rw [← Matrix.mul_assoc]
    ext p q
    have haux := congrFun (congrFun (symIsoAux1_conj_sum_swap n t) (p.1, p.2.1)) (q.1, q.2.1)
    simp only [lax1, Matrix.of_apply]
    -- Show LHS equals (if p.2.2 = q.2.2 then ((symIsoAux1 n)ᴴ * ... * symIsoAux1 n) (p.1, p.2.1) (q.1, q.2.1) else 0)
    -- by factoring the sum over y2 : Qubits n and using symIso_orth n!
    let M1 : Matrix (Qubits (n + 1)) (Qubits (n + 1)) ℂ :=
      t • 1 + ∑ a : Fin n, swapPair (n + 1) ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨n, Nat.lt_succ_self n⟩
    let M2 : Matrix (Qubits (2 * n + 1)) (Qubits (2 * n + 1)) ℂ :=
      t • 1 + ∑ a : Fin n, swapPair (2 * n + 1) ⟨a.val, by omega⟩ c
    have hM2_eq : ∀ (x y : Qubits (2 * n + 1)),
        M2 x y = if (splitAux2 n x).2.2 = (splitAux2 n y).2.2 then
          M1 ((equivAux1 n).symm ((splitAux2 n x).1, (splitAux2 n x).2.1))
             ((equivAux1 n).symm ((splitAux2 n y).1, (splitAux2 n y).2.1)) else 0 := by
      intro x y
      simp only [M1, M2, Matrix.add_apply, Matrix.smul_apply, one_apply, Matrix.sum_apply,
        swapPair, Matrix.of_apply, smul_eq_mul]
      have hsw2 : ∀ a : Fin n, (splitAux2 n (swapBits ⟨a.val, by omega⟩ c x)).2.2 = (splitAux2 n x).2.2 := by
        intro a; funext i; simp only [splitAux2, swapBits, c]
        have h1 : (⟨n + i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨a.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨n + i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨2 * n, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg h1, if_neg h2]
      have hsw1 : ∀ a : Fin n,
          (equivAux1 n).symm ((splitAux2 n (swapBits ⟨a.val, by omega⟩ c x)).1,
            (splitAux2 n (swapBits ⟨a.val, by omega⟩ c x)).2.1) =
          swapBits ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨n, Nat.lt_succ_self n⟩
            ((equivAux1 n).symm ((splitAux2 n x).1, (splitAux2 n x).2.1)) := by
        intro a; funext i
        simp only [equivAux1, Equiv.coe_fn_symm_mk, splitAux2, swapBits, c]
        by_cases hi : i.val < n
        · simp only [hi, ↓reduceDIte]
          by_cases hia : i = ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
          · have hia' : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) = ⟨a.val, by omega⟩ := Fin.ext (by simpa using congrArg Fin.val hia)
            simp [hia, hia']
          · have hia' : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨a.val, by omega⟩ := fun h => hia (Fin.ext (by simpa using congrArg Fin.val h))
            have hin : i ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hin' : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨2 * n, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [hia, hia', hin, hin', hi]
        · have hi_eq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
          subst hi_eq
          have hna : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hna' : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨a.val, by omega⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [hna, hna', a.isLt]
      by_cases h2 : (splitAux2 n x).2.2 = (splitAux2 n y).2.2
      · rw [if_pos h2]
        have hiff1 : x = y ↔ (equivAux1 n).symm ((splitAux2 n x).1, (splitAux2 n x).2.1) =
            (equivAux1 n).symm ((splitAux2 n y).1, (splitAux2 n y).2.1) := by
          constructor
          · intro h; subst h; rfl
          · intro h
            have he := (equivAux1 n).symm.injective h
            exact (equivAux2 n).injective (show splitAux2 n x = splitAux2 n y from
              Prod.ext (Prod.mk.inj he).1 (Prod.ext (Prod.mk.inj he).2 h2))
        have hiff2 : ∀ a : Fin n, y = swapBits ⟨a.val, by omega⟩ c x ↔
            (equivAux1 n).symm ((splitAux2 n y).1, (splitAux2 n y).2.1) =
            swapBits ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨n, Nat.lt_succ_self n⟩
              ((equivAux1 n).symm ((splitAux2 n x).1, (splitAux2 n x).2.1)) := by
          intro a; rw [← hsw1 a]; constructor
          · intro h; subst h; rfl
          · intro h
            have he := (equivAux1 n).symm.injective h
            exact (equivAux2 n).injective (show splitAux2 n y = splitAux2 n (swapBits ⟨a.val, by omega⟩ c x) from
              Prod.ext (Prod.mk.inj he).1 (Prod.ext (Prod.mk.inj he).2 (h2.symm.trans (hsw2 a).symm)))
        simp only [hiff1, hiff2]
      · rw [if_neg h2]
        have hne1 : x ≠ y := fun h => h2 (by subst h; rfl)
        have hne2 : ∀ a : Fin n, y ≠ swapBits ⟨a.val, by omega⟩ c x := fun a h => h2 (by rw [h, hsw2 a])
        simp [hne1, hne2]
    change (Sᴴ * M2 * S) p q = _
    simp only [mul_apply, conjTranspose_apply, S, symIsoAux2, Matrix.of_apply]
    simp_rw [hM2_eq]
    rw [← (equivAux2 n).symm.sum_comp]
    have heq : ∀ z : Fin 2 × Qubits n × Qubits n, splitAux2 n ((equivAux2 n).symm z) = z :=
      fun z => (equivAux2 n).apply_symm_apply z
    simp_rw [heq, Fintype.sum_prod_type]
    have hinner : ∀ (b : Fin 2) (y1 y2 : Qubits n),
        (∑ x : Qubits (2 * n + 1),
          star (if (splitAux2 n x).1 = p.1 then symIso n (splitAux2 n x).2.1 p.2.1 * symIso n (splitAux2 n x).2.2 p.2.2 else 0) *
          (if (splitAux2 n x).2.2 = y2 then M1 ((equivAux1 n).symm ((splitAux2 n x).1, (splitAux2 n x).2.1)) ((equivAux1 n).symm (b, y1)) else 0)) =
        star (symIso n y2 p.2.2) *
        (∑ x1 : Qubits n,
          star (symIso n x1 p.2.1) *
          M1 ((equivAux1 n).symm (p.1, x1)) ((equivAux1 n).symm (b, y1))) := by
      intro b y1 y2
      rw [← (equivAux2 n).symm.sum_comp]
      simp_rw [heq, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p.1]
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x1 _
        rw [Finset.sum_eq_single y2]
        · simp only [↓reduceIte, star_mul']; ring
        · intro x2 _ hx2; simp [hx2]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro b' _ hb'
        apply Finset.sum_eq_zero; intro x1 _
        apply Finset.sum_eq_zero; intro x2 _; simp [hb']
      · intro h0; exact absurd (Finset.mem_univ _) h0
    simp_rw [hinner]
    rw [Finset.sum_eq_single q.1]
    · have hfact :
          (∑ y1 : Qubits n, ∑ y2 : Qubits n,
            star (symIso n y2 p.2.2) *
            (∑ x1 : Qubits n, star (symIso n x1 p.2.1) *
              M1 ((equivAux1 n).symm (p.1, x1)) ((equivAux1 n).symm (q.1, y1))) *
            (if q.1 = q.1 then symIso n y1 q.2.1 * symIso n y2 q.2.2 else 0)) =
          (∑ y2 : Qubits n, star (symIso n y2 p.2.2) * symIso n y2 q.2.2) *
          (∑ y1 : Qubits n,
            (∑ x1 : Qubits n, star (symIso n x1 p.2.1) *
              M1 ((equivAux1 n).symm (p.1, x1)) ((equivAux1 n).symm (q.1, y1))) *
            symIso n y1 q.2.1) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y1 _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro y2 _
        simp only [↓reduceIte]; ring
      rw [hfact]
      have horth := congrFun (congrFun (symIso_orth n) p.2.2) q.2.2
      simp only [mul_apply, conjTranspose_apply, one_apply] at horth
      rw [horth]
      by_cases h2 : p.2.2 = q.2.2
      · rw [if_pos h2, if_pos h2, one_mul, ← haux]
        simp only [M1, mul_apply, conjTranspose_apply, symIsoAux1, Matrix.of_apply]
        rw [← (equivAux1 n).symm.sum_comp]
        have heq1 : ∀ z : Fin 2 × Qubits n, splitAux1 n ((equivAux1 n).symm z) = z :=
          fun z => (equivAux1 n).apply_symm_apply z
        simp_rw [heq1, Fintype.sum_prod_type]
        symm; rw [Finset.sum_eq_single q.1]
        · apply Finset.sum_congr rfl; intro y1 _
          simp only [↓reduceIte]; congr 1
          rw [← (equivAux1 n).symm.sum_comp]
          simp_rw [heq1, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single p.1]
          · apply Finset.sum_congr rfl; intro x1 _; simp
          · intro b' _ hb'; apply Finset.sum_eq_zero; intro x1 _; simp [hb']
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro b' _ hb'; apply Finset.sum_eq_zero; intro y1 _; simp [hb']
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · rw [if_neg h2, if_neg h2, zero_mul]
    · intro b _ hb
      apply Finset.sum_eq_zero; intro y1 _
      apply Finset.sum_eq_zero; intro y2 _; simp [hb]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  -- Next: conjugation of R_list1 B c t by S is cfac t • lax2 n t (by symmetry of blocks A and B)!
  have hR_Bc : ∀ t : ℂ, Sᴴ * R_list1 (2 * n + 1) B c t * S = cfac t • lax2 n t := by
    intro t
    -- Swap blocks A and B on Qubits (2*n+1): define swAB swapping bit i with bit n+i for i < n!
    let swAB : Qubits (2 * n + 1) ≃ Qubits (2 * n + 1) :=
      (equivAux2 n).trans ((Equiv.refl (Fin 2)).prodCongr (Equiv.prodComm (Qubits n) (Qubits n))) |>.trans (equivAux2 n).symm
    let U : Matrix (Qubits (2 * n + 1)) (Qubits (2 * n + 1)) ℂ :=
      Matrix.of fun x y => if y = swAB x then 1 else 0
    have hswAB_invol : ∀ x, swAB (swAB x) = x := by
      intro x
      dsimp only [swAB, Equiv.trans_apply]
      rw [(equivAux2 n).apply_symm_apply]
      simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.prodComm_apply, Prod.map_apply,
        Prod.swap_prod_mk]
      exact (equivAux2 n).symm_apply_apply x
    have hU_sq : U * U = 1 := by
      ext x y; simp only [U, mul_apply, Matrix.of_apply, one_apply]
      rw [Finset.sum_eq_single (swAB x)]
      · simp only [↓reduceIte, one_mul, hswAB_invol]
        by_cases h : x = y
        · subst h; simp
        · simp [h, Ne.symm h]
      · intro z _ hz; simp [hz]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hU_herm : Uᴴ = U := by
      ext x y; simp only [U, conjTranspose_apply, Matrix.of_apply]
      have hiff : x = swAB y ↔ y = swAB x := by
        constructor <;> (intro h; rw [h, hswAB_invol])
      by_cases h : x = swAB y
      · rw [if_pos h, if_pos (hiff.mp h)]; simp
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]; simp
    have hUS : U * S = S * liftAux2 n (swapOp n) := by
      ext x q
      simp only [U, S, symIsoAux2, liftAux2, swapOp, mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (swAB x)]
      · simp only [↓reduceIte, one_mul]
        have hsp : splitAux2 n (swAB x) = ((splitAux2 n x).1, (splitAux2 n x).2.2, (splitAux2 n x).2.1) := by
          change (equivAux2 n) (swAB x) = _; dsimp only [swAB, Equiv.trans_apply]; rw [(equivAux2 n).apply_symm_apply]; rfl
        rw [hsp]
        symm
        rw [Finset.sum_eq_single q.1]
        · rw [Finset.sum_eq_single q.2.2]
          · rw [Finset.sum_eq_single q.2.1]
            · simp only [↓reduceIte, and_self, mul_one]
              by_cases h1 : (splitAux2 n x).1 = q.1
              · simp [h1]; ring
              · simp [h1]
            · intro b _ hb; simp [hb]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [ha]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro b _ hb; apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro c' _; simp [hb]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro z _ hz; simp [hz]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hU_R : U * R_list1 (2 * n + 1) A c t * U = R_list1 (2 * n + 1) B c t := by
      have hpair : ∀ (a : Fin n) (s : ℂ),
          U * Rpair (2 * n + 1) ⟨a.val, by omega⟩ c s * U = Rpair (2 * n + 1) ⟨n + a.val, by omega⟩ c s := by
        intro a s
        simp only [Rpair, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hU_sq]
        congr 1
        ext x y
        simp only [U, swapPair, mul_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single (swAB y)]
        · simp only [hswAB_invol, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single (swAB x)]
          · simp only [↓reduceIte, one_mul]
            have hbit : swAB (swapBits ⟨a.val, by omega⟩ c (swAB x)) = swapBits ⟨n + a.val, by omega⟩ c x := by
              apply (equivAux2 n).injective
              have hsp_sw : ∀ z, splitAux2 n (swAB z) = ((splitAux2 n z).1, (splitAux2 n z).2.2, (splitAux2 n z).2.1) := by
                intro z; change (equivAux2 n) (swAB z) = _; dsimp only [swAB, Equiv.trans_apply]; rw [(equivAux2 n).apply_symm_apply]; rfl
              change splitAux2 n _ = splitAux2 n _
              rw [hsp_sw]
              apply Prod.ext
              · simp only [splitAux2, swapBits, c]
                have h1 : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨a.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                have h2 : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨n + a.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                simp only [h1, h2, ↓reduceIte]
                have h := congrFun (Prod.mk.inj (Prod.mk.inj (hsp_sw x)).2).1 a
                simpa [splitAux2] using h
              · apply Prod.ext
                · funext i; simp only [splitAux2, swapBits, c]
                  have h1 : (⟨n + i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨a.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                  have h2 : (⟨n + i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨2 * n, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                  have h3 : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨n + a.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                  have h4 : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨2 * n, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
                  have h := congrFun (Prod.mk.inj (Prod.mk.inj (hsp_sw x)).2).2 i
                  simpa [splitAux2] using h
                · funext i; simp only [splitAux2, swapBits, c]
                  by_cases hia : i = a
                  · subst hia
                    rw [if_pos rfl, if_pos rfl]
                    have h := (Prod.mk.inj (hsp_sw x)).1
                    simpa [splitAux2] using h
                  · have h1 : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨a.val, by omega⟩ := fun h => hia (Fin.ext (by simpa using congrArg Fin.val h))
                    have h2 : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨2 * n, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                    have h3 : (⟨n + i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨n + a.val, by omega⟩ := fun h => hia (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                    have h4 : (⟨n + i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨2 * n, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
                    have h := congrFun (Prod.mk.inj (Prod.mk.inj (hsp_sw x)).2).1 i
                    simpa [splitAux2] using h
            have hiff : swAB y = swapBits ⟨a.val, by omega⟩ c (swAB x) ↔ y = swapBits ⟨n + a.val, by omega⟩ c x := by
              rw [← hbit]; constructor
              · intro h; have := congrArg swAB h; rwa [hswAB_invol] at this
              · intro h; rw [h, hswAB_invol]
            simp only [hiff]
          · intro z _ hz; simp [hz]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro z _ hz
          have hz' : y ≠ swAB z := fun h => hz (by rw [h, hswAB_invol])
          simp [hz']
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hL1 : ∀ (L : List (Fin n)) (s : ℂ),
          U * R_list1 (2 * n + 1) (L.map fun i => ⟨i.val, by omega⟩) c s * U =
          R_list1 (2 * n + 1) (L.map fun i => ⟨n + i.val, by omega⟩) c s := by
        intro L; induction L with
        | nil => intro s; simp [R_list1, hU_sq]
        | cons a L ih =>
          intro s; simp only [List.map_cons, R_list1]
          calc U * (Rpair (2 * n + 1) ⟨a.val, by omega⟩ c s * R_list1 (2 * n + 1) (L.map fun i => ⟨i.val, by omega⟩) c (s + 1)) * U
              = (U * Rpair (2 * n + 1) ⟨a.val, by omega⟩ c s * U) *
                (U * R_list1 (2 * n + 1) (L.map fun i => ⟨i.val, by omega⟩) c (s + 1) * U) := by
                  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U U, hU_sq, Matrix.one_mul]
            _ = _ := by rw [hpair, ih]
      have hmA : ((List.finRange n).reverse).map (fun i : Fin n => (⟨i.val, by omega⟩ : Fin (2 * n + 1))) = A := by simp [A, blockList]
      have hmB : ((List.finRange n).reverse).map (fun i : Fin n => (⟨n + i.val, by omega⟩ : Fin (2 * n + 1))) = B := by simp [B, blockList]
      rw [← hmA, ← hmB]; exact hL1 (List.finRange n).reverse t
    calc Sᴴ * R_list1 (2 * n + 1) B c t * S
        = Sᴴ * (U * R_list1 (2 * n + 1) A c t * U) * S := by rw [hU_R]
      _ = (U * S)ᴴ * R_list1 (2 * n + 1) A c t * (U * S) := by
            simp only [conjTranspose_mul, hU_herm, Matrix.mul_assoc]
      _ = (S * liftAux2 n (swapOp n))ᴴ * R_list1 (2 * n + 1) A c t * (S * liftAux2 n (swapOp n)) := by rw [hUS]
      _ = liftAux2 n (swapOp n) * (Sᴴ * R_list1 (2 * n + 1) A c t * S) * liftAux2 n (swapOp n) := by
            have hsw_herm : (liftAux2 n (swapOp n))ᴴ = liftAux2 n (swapOp n) := by
              ext p q; simp only [liftAux2, swapOp, conjTranspose_apply, Matrix.of_apply]
              by_cases h1 : p.1 = q.1
              · rw [if_pos h1, if_pos h1.symm]
                by_cases h2 : p.2.1 = q.2.2 ∧ p.2.2 = q.2.1
                · simp [h2.1, h2.2]
                · rw [if_neg h2, if_neg (fun h => h2 ⟨h.2.symm, h.1.symm⟩)]; simp
              · rw [if_neg h1, if_neg (Ne.symm h1)]; simp
            simp only [conjTranspose_mul, hsw_herm, Matrix.mul_assoc]
      _ = liftAux2 n (swapOp n) * (cfac t • lax1 n t) * liftAux2 n (swapOp n) := by rw [hR_Ac]
      _ = cfac t • (liftAux2 n (swapOp n) * lax1 n t * liftAux2 n (swapOp n)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = cfac t • lax2 n t := by rw [swap_conj_lax1]
  -- Now prove the unbraided Lax intertwining for any (u, v') with cfac u ≠ 0 and cfac v' ≠ 0!
  have hinter_ne : ∀ (u v' : ℂ), cfac u ≠ 0 → cfac v' ≠ 0 →
      liftAux2 n (R_phys n (u - v')) * lax1 n u * lax2 n v' =
      lax2 n v' * lax1 n u * liftAux2 n (R_phys n (u - v')) := by
    intro u v' hu hv'
    have hybe := R_list2_list1_ybe A B c hndA hndB hAB hcA hcB (u - v') u
    have huv : u - (u - v') = v' := by ring
    rw [huv] at hybe
    -- Each of R_list2 A B (u-v'), R_list1 A c u, R_list1 B c v' preserves IsSymOn A and IsSymOn B!
    have hP_pres : ∀ (M : Matrix (Qubits (2 * n + 1)) (Qubits (2 * n + 1)) ℂ),
        (∀ ψ, IsSymOn (2 * n + 1) A ψ → IsSymOn (2 * n + 1) B ψ →
          IsSymOn (2 * n + 1) A (M *ᵥ ψ) ∧ IsSymOn (2 * n + 1) B (M *ᵥ ψ)) →
        P * (M * S) = M * S := by
      intro M hM; ext x q
      have hcol : (P * (M * S)) *ᵥ Pi.single q 1 = (M * S) *ᵥ Pi.single q 1 := by
        rw [← mulVec_mulVec (Pi.single q 1) P (M * S), ← mulVec_mulVec (Pi.single q 1) M S]
        have hSq : S *ᵥ Pi.single q (1 : ℂ) = fun x => S x q := by ext z; simp [mulVec_single]
        rw [hSq]
        have hsym := hS_sym q
        have hMsym := hM (fun x => S x q) hsym.1 hsym.2
        exact symIsoAux2_proj_fixes n (M *ᵥ fun x => S x q) hMsym.1 hMsym.2
      simpa [mulVec_single] using congrFun hcol x
    have hdisj1 : ∀ (X D : List (Fin (2 * n + 1))) (t : ℂ) (ψ : Qubits (2 * n + 1) → ℂ),
        (∀ d ∈ D, d ∉ X) → c ∉ D → IsSymOn (2 * n + 1) D ψ →
        IsSymOn (2 * n + 1) D (R_list1 (2 * n + 1) X c t *ᵥ ψ) := by
      intro X D t ψ hDX hcD hψ d hd d' hd'
      have hcomm : swapPair (2 * n + 1) d d' * R_list1 (2 * n + 1) X c t =
          R_list1 (2 * n + 1) X c t * swapPair (2 * n + 1) d d' := by
        have hcd : c ≠ d := fun h => hcD (h ▸ hd)
        have hcd' : c ≠ d' := fun h => hcD (h ▸ hd')
        have hX : ∀ x ∈ X, x ≠ d ∧ x ≠ d' := fun x hx =>
          ⟨fun h => hDX d hd (h ▸ hx), fun h => hDX d' hd' (h ▸ hx)⟩
        clear hDX
        induction X generalizing t with
        | nil => simp [R_list1]
        | cons a X ih =>
          have ha := hX a List.mem_cons_self
          have hX' : ∀ x ∈ X, x ≠ d ∧ x ≠ d' := fun x hx => hX x (List.mem_cons_of_mem a hx)
          simp only [R_list1, ← Matrix.mul_assoc]
          have hp : swapPair (2 * n + 1) d d' * Rpair (2 * n + 1) a c t =
              Rpair (2 * n + 1) a c t * swapPair (2 * n + 1) d d' := by
            simp only [Rpair, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
            rw [swapPair_comm_disjoint ha.1.symm hcd.symm ha.2.symm hcd'.symm]
          rw [hp, Matrix.mul_assoc, ih (t + 1) hX', ← Matrix.mul_assoc]
      rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, hψ d hd d' hd']
    have hP_AB : P * (R_list2 (2 * n + 1) A B (u - v') * S) = R_list2 (2 * n + 1) A B (u - v') * S :=
      hP_pres _ fun ψ hA hB =>
        ⟨R_list2_preserves_sym_A A B hndA hAB _ ψ hA, R_list2_preserves_sym_B A B hndA hndB hAB _ ψ hB⟩
    have hP_Ac : P * (R_list1 (2 * n + 1) A c u * S) = R_list1 (2 * n + 1) A c u * S :=
      hP_pres _ fun ψ hA hB =>
        ⟨R_list1_preserves_sym A c hndA hcA u ψ hA,
         hdisj1 A B u ψ (fun b hb ha => hAB b ha hb) hcB hB⟩
    have hP_Bc : P * (R_list1 (2 * n + 1) B c v' * S) = R_list1 (2 * n + 1) B c v' * S :=
      hP_pres _ fun ψ hA hB =>
        ⟨hdisj1 B A v' ψ (fun a ha hb => hAB a ha hb) hcA hA,
         R_list1_preserves_sym B c hndB hcB v' ψ hB⟩
    have hprod : ∀ (X Y Z : Matrix (Qubits (2 * n + 1)) (Qubits (2 * n + 1)) ℂ),
        P * (Y * S) = Y * S → P * (Z * S) = Z * S →
        (Sᴴ * X * S) * (Sᴴ * Y * S) * (Sᴴ * Z * S) = Sᴴ * (X * Y * Z) * S := by
      intro X Y Z hY hZ
      calc (Sᴴ * X * S) * (Sᴴ * Y * S) * (Sᴴ * Z * S)
          = Sᴴ * X * (P * (Y * S)) * (Sᴴ * Z * S) := by simp only [P, Matrix.mul_assoc]
        _ = Sᴴ * X * (Y * S) * (Sᴴ * Z * S) := by rw [hY]
        _ = Sᴴ * X * Y * (P * (Z * S)) := by simp only [P, Matrix.mul_assoc]
        _ = Sᴴ * X * Y * (Z * S) := by rw [hZ]
        _ = Sᴴ * (X * Y * Z) * S := by simp only [Matrix.mul_assoc]
    have hconj :
        (Sᴴ * R_list2 (2 * n + 1) A B (u - v') * S) *
        (Sᴴ * R_list1 (2 * n + 1) A c u * S) *
        (Sᴴ * R_list1 (2 * n + 1) B c v' * S) =
        (Sᴴ * R_list1 (2 * n + 1) B c v' * S) *
        (Sᴴ * R_list1 (2 * n + 1) A c u * S) *
        (Sᴴ * R_list2 (2 * n + 1) A B (u - v') * S) := by
      rw [hprod _ _ _ hP_Ac hP_Bc, hprod _ _ _ hP_Ac hP_AB, hybe]
    rw [hR_AB, hR_Ac, hR_Bc] at hconj
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at hconj
    have hne : cfac v' * cfac u ≠ 0 := mul_ne_zero hv' hu
    have hconj' : (cfac v' * cfac u) • (liftAux2 n (R_phys n (u - v')) * lax1 n u * lax2 n v') =
        (cfac v' * cfac u) • (lax2 n v' * lax1 n u * liftAux2 n (R_phys n (u - v'))) := by
      simpa only [mul_comm (cfac u) (cfac v')] using hconj
    exact smul_right_injective _ hne hconj'
  -- Multiply by liftAux2 n (swapOp n) on the left to get braided intertwining for large real v'!
  have hbraid_ne : ∀ (v' : ℂ), cfac (w + v') ≠ 0 → cfac v' ≠ 0 →
      liftAux2 n (R_braid n w) * lax1 n (w + v') * lax2 n v' =
      lax1 n v' * lax2 n (w + v') * liftAux2 n (R_braid n w) := by
    intro v' hu hv'
    have h := hinter_ne (w + v') v' hu hv'
    have hsub : (w + v') - v' = w := by ring
    rw [hsub] at h
    have hL := congrArg (liftAux2 n (swapOp n) * ·) h
    have hsw2 : liftAux2 n (swapOp n) * liftAux2 n (swapOp n) = 1 := by
      rw [← liftAux2_mul, swapOp_sq]
      ext p q; simp only [liftAux2, one_apply, Matrix.of_apply]
      by_cases h : p = q
      · subst h; simp
      · rw [if_neg h]; by_cases h1 : p.1 = q.1
        · rw [if_pos h1, if_neg (fun h2 => h (Prod.ext h1 h2))]
        · rw [if_neg h1]
    calc liftAux2 n (R_braid n w) * lax1 n (w + v') * lax2 n v'
        = liftAux2 n (swapOp n) * (liftAux2 n (R_phys n w) * lax1 n (w + v') * lax2 n v') := by
            simp only [R_braid, liftAux2_mul, Matrix.mul_assoc]
      _ = liftAux2 n (swapOp n) * (lax2 n v' * lax1 n (w + v') * liftAux2 n (R_phys n w)) := hL
      _ = (liftAux2 n (swapOp n) * lax2 n v' * liftAux2 n (swapOp n)) *
          (liftAux2 n (swapOp n) * lax1 n (w + v') * liftAux2 n (swapOp n)) *
          (liftAux2 n (swapOp n) * liftAux2 n (R_phys n w)) := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (liftAux2 n (swapOp n)) (liftAux2 n (swapOp n)),
              hsw2, Matrix.one_mul]
      _ = lax1 n v' * lax2 n (w + v') * liftAux2 n (R_braid n w) := by
            rw [swap_conj_lax2, swap_conj_lax1, ← liftAux2_mul]; rfl
  -- Now note lax1 n t = t • 1 + lax1 n 0 and lax2 n t = t • 1 + lax2 n 0!
  have hlax1_lin : ∀ t : ℂ, lax1 n t = t • 1 + lax1 n 0 := by
    intro t; ext p q
    simp only [lax1, laxMat, Matrix.add_apply, Matrix.smul_apply, one_apply, Matrix.of_apply,
      smul_eq_mul]
    rcases p with ⟨p1, p21, p22⟩; rcases q with ⟨q1, q21, q22⟩
    fin_cases p1 <;> fin_cases q1 <;> by_cases h2 : p22 = q22 <;> by_cases h1 : p21 = q21 <;>
      simp [h1, h2]
  have hlax2_lin : ∀ t : ℂ, lax2 n t = t • 1 + lax2 n 0 := by
    intro t; ext p q
    simp only [lax2, laxMat, Matrix.add_apply, Matrix.smul_apply, one_apply, Matrix.of_apply,
      smul_eq_mul]
    rcases p with ⟨p1, p21, p22⟩; rcases q with ⟨q1, q21, q22⟩
    fin_cases p1 <;> fin_cases q1 <;> by_cases h1 : p21 = q21 <;> by_cases h2 : p22 = q22 <;>
      simp [h1, h2]
  -- Pick v0 = ‖w‖ + n + 1 and v1 = v0 + 1; for both, Re(v') > 0 and Re(w + v') > 0 so cfac ≠ 0!
  let v0 : ℂ := ((‖w‖ + (n : ℝ) + 1 : ℝ) : ℂ)
  let v1 : ℂ := v0 + 1
  have hcfac_pos : ∀ z : ℂ, 0 < z.re → cfac z ≠ 0 := by
    intro z hz
    dsimp only [cfac]
    rw [Finset.prod_ne_zero_iff]
    intro r _ h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    have hr : (0 : ℝ) ≤ (r + 1 : ℕ) := Nat.cast_nonneg _
    linarith
  have hv0_re : 0 < v0.re := by
    simp only [v0, Complex.ofReal_re]
    have h1 : 0 ≤ ‖w‖ := norm_nonneg w
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hwv0_re : 0 < (w + v0).re := by
    simp only [Complex.add_re, v0, Complex.ofReal_re]
    have h1 : -‖w‖ ≤ w.re := by linarith [Complex.abs_re_le_norm w, neg_abs_le w.re]
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hv1_re : 0 < v1.re := by simp [v1]; linarith
  have hwv1_re : 0 < (w + v1).re := by
    have : (w + v1).re = (w + v0).re + 1 := by simp [v1]; ring
    linarith
  have h0 := hbraid_ne v0 (hcfac_pos _ hwv0_re) (hcfac_pos _ hv0_re)
  have h1 := hbraid_ne v1 (hcfac_pos _ hwv1_re) (hcfac_pos _ hv1_re)
  -- Expand both h0 and h1 linearly in v'!
  set R := liftAux2 n (R_braid n w)
  set L1 := lax1 n 0
  set L2 := lax2 n 0
  have hexp : ∀ t : ℂ,
      R * lax1 n (w + t) * lax2 n t - lax1 n t * lax2 n (w + t) * R =
      t • (R * (L1 + L2) - (L1 + L2) * R) +
        (R * (w • L2 + L1 * L2) - (w • L1 + L1 * L2) * R) := by
    intro t
    rw [hlax1_lin (w + t), hlax2_lin t, hlax1_lin t, hlax2_lin (w + t)]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, smul_add, smul_sub, smul_smul, Matrix.mul_assoc]
    ext p q
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have heq0 : v0 • (R * (L1 + L2) - (L1 + L2) * R) +
      (R * (w • L2 + L1 * L2) - (w • L1 + L1 * L2) * R) = 0 := by
    rw [← hexp v0, h0, sub_self]
  have heq1 : v1 • (R * (L1 + L2) - (L1 + L2) * R) +
      (R * (w • L2 + L1 * L2) - (w • L1 + L1 * L2) * R) = 0 := by
    rw [← hexp v1, h1, sub_self]
  have hlin : R * (L1 + L2) - (L1 + L2) * R = 0 := by
    have hd : (v1 • (R * (L1 + L2) - (L1 + L2) * R) +
        (R * (w • L2 + L1 * L2) - (w • L1 + L1 * L2) * R)) -
      (v0 • (R * (L1 + L2) - (L1 + L2) * R) +
        (R * (w • L2 + L1 * L2) - (w • L1 + L1 * L2) * R)) = 0 := by rw [heq1, heq0, sub_self]
    have hv10 : v1 - v0 = 1 := by dsimp [v1]; ring
    have hsimp : (v1 • (R * (L1 + L2) - (L1 + L2) * R) +
        (R * (w • L2 + L1 * L2) - (w • L1 + L1 * L2) * R)) -
      (v0 • (R * (L1 + L2) - (L1 + L2) * R) +
        (R * (w • L2 + L1 * L2) - (w • L1 + L1 * L2) * R)) =
      R * (L1 + L2) - (L1 + L2) * R := by
      rw [add_sub_add_right_eq_sub, ← sub_smul, hv10, one_smul]
    rwa [hsimp] at hd
  have hconst : R * (w • L2 + L1 * L2) - (w • L1 + L1 * L2) * R = 0 := by
    rw [hlin, smul_zero, zero_add] at heq0; exact heq0
  -- Now conclude for ANY v : ℂ!
  apply sub_eq_zero.mp
  rw [hexp v, hlin, hconst, smul_zero, add_zero]

/-- **Corollary 1: `R_braid n w` is `SU(2)`-invariant** for ALL `n ≥ 1` and ALL `w : ℂ`! -/
theorem R_braid_su2_invariant (n : ℕ) (hn : 1 ≤ n) (w : ℂ) :
    IsSU2Invariant2 n (R_braid n w) := by
  -- Subtract v = 0 from v = 1 in R_braid_L_intertwine!
  have h0 := R_braid_L_intertwine n hn w 0
  have h1 := R_braid_L_intertwine n hn w 1
  have hlax1_lin : ∀ t : ℂ, lax1 n t = t • 1 + lax1 n 0 := by
    intro t; ext p q
    simp only [lax1, laxMat, Matrix.add_apply, Matrix.smul_apply, one_apply, Matrix.of_apply,
      smul_eq_mul]
    rcases p with ⟨p1, p21, p22⟩; rcases q with ⟨q1, q21, q22⟩
    fin_cases p1 <;> fin_cases q1 <;> by_cases h2 : p22 = q22 <;> by_cases h1 : p21 = q21 <;>
      simp [h1, h2]
  have hlax2_lin : ∀ t : ℂ, lax2 n t = t • 1 + lax2 n 0 := by
    intro t; ext p q
    simp only [lax2, laxMat, Matrix.add_apply, Matrix.smul_apply, one_apply, Matrix.of_apply,
      smul_eq_mul]
    rcases p with ⟨p1, p21, p22⟩; rcases q with ⟨q1, q21, q22⟩
    fin_cases p1 <;> fin_cases q1 <;> by_cases h1 : p21 = q21 <;> by_cases h2 : p22 = q22 <;>
      simp [h1, h2]
  set R := liftAux2 n (R_braid n w)
  set L1 := lax1 n 0
  set L2 := lax2 n 0
  have hcomm_L : R * (L1 + L2) = (L1 + L2) * R := by
    have hexp : ∀ t : ℂ,
        R * lax1 n (w + t) * lax2 n t - lax1 n t * lax2 n (w + t) * R =
        t • (R * (L1 + L2) - (L1 + L2) * R) +
          (R * (w • L2 + L1 * L2) - (w • L1 + L1 * L2) * R) := by
      intro t
      rw [hlax1_lin (w + t), hlax2_lin t, hlax1_lin t, hlax2_lin (w + t)]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, smul_add, smul_sub, smul_smul, Matrix.mul_assoc]
      ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have heq0 := hexp 0; rw [h0, sub_self, zero_smul, zero_add] at heq0
    have heq1 := hexp 1; rw [h1, sub_self, one_smul, ← heq0, add_zero] at heq1
    exact sub_eq_zero.mp heq1.symm
  -- Read off the (1,0), (0,1), and (0,0) blocks of R * (L1 + L2) = (L1 + L2) * R!
  rw [IsSU2Invariant2_iff_pmz]
  refine ⟨?_, ?_, ?_⟩
  · -- comm (R_braid n w) (S2p n) = 0 from the (1, 0) block!
    apply sub_eq_zero.mpr
    ext p q
    have h := congrFun (congrFun hcomm_L (1, p)) (0, q)
    simp only [R, L1, L2, mul_apply, Matrix.add_apply, liftAux2, lax1, lax2, laxMat,
      Matrix.of_apply, Fintype.sum_prod_type] at h
    -- Simplify both sides of h
    have hL : (∑ x : Fin 2, ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        (if (1 : Fin 2) = x then R_braid n w p (a, b) else 0) *
        ((if b = q.2 then match x.val, (0 : Fin 2).val with
            | 0, 0 => if a = q.1 then 0 + ((n - a.val : ℕ) : ℂ) else 0
            | 0, 1 => SmMat n a q.1
            | 1, 0 => SpMat n a q.1
            | _, _ => if a = q.1 then 0 + (a.val : ℂ) else 0 else 0) +
         (if a = q.1 then match x.val, (0 : Fin 2).val with
            | 0, 0 => if b = q.2 then 0 + ((n - b.val : ℕ) : ℂ) else 0
            | 0, 1 => SmMat n b q.2
            | 1, 0 => SpMat n b q.2
            | _, _ => if b = q.2 then 0 + (b.val : ℂ) else 0 else 0))) =
        (R_braid n w * S2p n) p q := by
      rw [Finset.sum_eq_single (1 : Fin 2)]
      · simp only [↓reduceIte, Fin.val_one, Fin.val_zero, mul_apply, S2p, kron,
          Matrix.add_apply, Matrix.of_apply, one_apply, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        congr 1; by_cases h1 : a = q.1 <;> by_cases h2 : b = q.2 <;> simp [h1, h2]
      · intro x _ hx; simp [Ne.symm hx]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hR : (∑ x : Fin 2, ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        ((if p.2 = b then match (1 : Fin 2).val, x.val with
            | 0, 0 => if p.1 = a then 0 + ((n - p.1.val : ℕ) : ℂ) else 0
            | 0, 1 => SmMat n p.1 a
            | 1, 0 => SpMat n p.1 a
            | _, _ => if p.1 = a then 0 + (p.1.val : ℂ) else 0 else 0) +
         (if p.1 = a then match (1 : Fin 2).val, x.val with
            | 0, 0 => if p.2 = b then 0 + ((n - p.2.val : ℕ) : ℂ) else 0
            | 0, 1 => SmMat n p.2 b
            | 1, 0 => SpMat n p.2 b
            | _, _ => if p.2 = b then 0 + (p.2.val : ℂ) else 0 else 0)) *
        (if x = (0 : Fin 2) then R_braid n w (a, b) q else 0)) =
        (S2p n * R_braid n w) p q := by
      rw [Finset.sum_eq_single (0 : Fin 2)]
      · simp only [↓reduceIte, Fin.val_one, Fin.val_zero, mul_apply, S2p, kron,
          Matrix.add_apply, Matrix.of_apply, one_apply, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        congr 1; by_cases h1 : p.1 = a <;> by_cases h2 : p.2 = b <;> simp [h1, h2]
      · intro x _ hx; simp [hx]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hL, hR] at h; exact h
  · -- comm (R_braid n w) (S2m n) = 0 from the (0, 1) block!
    apply sub_eq_zero.mpr
    ext p q
    have h := congrFun (congrFun hcomm_L (0, p)) (1, q)
    simp only [R, L1, L2, mul_apply, Matrix.add_apply, liftAux2, lax1, lax2, laxMat,
      Matrix.of_apply, Fintype.sum_prod_type] at h
    have hL : (∑ x : Fin 2, ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        (if (0 : Fin 2) = x then R_braid n w p (a, b) else 0) *
        ((if b = q.2 then match x.val, (1 : Fin 2).val with
            | 0, 0 => if a = q.1 then 0 + ((n - a.val : ℕ) : ℂ) else 0
            | 0, 1 => SmMat n a q.1
            | 1, 0 => SpMat n a q.1
            | _, _ => if a = q.1 then 0 + (a.val : ℂ) else 0 else 0) +
         (if a = q.1 then match x.val, (1 : Fin 2).val with
            | 0, 0 => if b = q.2 then 0 + ((n - b.val : ℕ) : ℂ) else 0
            | 0, 1 => SmMat n b q.2
            | 1, 0 => SpMat n b q.2
            | _, _ => if b = q.2 then 0 + (b.val : ℂ) else 0 else 0))) =
        (R_braid n w * S2m n) p q := by
      rw [Finset.sum_eq_single (0 : Fin 2)]
      · simp only [↓reduceIte, Fin.val_one, Fin.val_zero, mul_apply, S2m, kron,
          Matrix.add_apply, Matrix.of_apply, one_apply, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        congr 1; by_cases h1 : a = q.1 <;> by_cases h2 : b = q.2 <;> simp [h1, h2]
      · intro x _ hx; simp [Ne.symm hx]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hR : (∑ x : Fin 2, ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        ((if p.2 = b then match (0 : Fin 2).val, x.val with
            | 0, 0 => if p.1 = a then 0 + ((n - p.1.val : ℕ) : ℂ) else 0
            | 0, 1 => SmMat n p.1 a
            | 1, 0 => SpMat n p.1 a
            | _, _ => if p.1 = a then 0 + (p.1.val : ℂ) else 0 else 0) +
         (if p.1 = a then match (0 : Fin 2).val, x.val with
            | 0, 0 => if p.2 = b then 0 + ((n - p.2.val : ℕ) : ℂ) else 0
            | 0, 1 => SmMat n p.2 b
            | 1, 0 => SpMat n p.2 b
            | _, _ => if p.2 = b then 0 + (p.2.val : ℂ) else 0 else 0)) *
        (if x = (1 : Fin 2) then R_braid n w (a, b) q else 0)) =
        (S2m n * R_braid n w) p q := by
      rw [Finset.sum_eq_single (1 : Fin 2)]
      · simp only [↓reduceIte, Fin.val_one, Fin.val_zero, mul_apply, S2m, kron,
          Matrix.add_apply, Matrix.of_apply, one_apply, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        congr 1; by_cases h1 : p.1 = a <;> by_cases h2 : p.2 = b <;> simp [h1, h2]
      · intro x _ hx; simp [hx]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hL, hR] at h; exact h
  · -- comm (R_braid n w) (S2z n) = 0 from the (0, 0) block (which is n I + S2z n)!
    apply sub_eq_zero.mpr
    ext p q
    have h := congrFun (congrFun hcomm_L (0, p)) (0, q)
    simp only [R, L1, L2, mul_apply, Matrix.add_apply, liftAux2, lax1, lax2, laxMat,
      Matrix.of_apply, Fintype.sum_prod_type] at h
    have hL : (∑ x : Fin 2, ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        (if (0 : Fin 2) = x then R_braid n w p (a, b) else 0) *
        ((if b = q.2 then match x.val, (0 : Fin 2).val with
            | 0, 0 => if a = q.1 then 0 + ((n - a.val : ℕ) : ℂ) else 0
            | 0, 1 => SmMat n a q.1
            | 1, 0 => SpMat n a q.1
            | _, _ => if a = q.1 then 0 + (a.val : ℂ) else 0 else 0) +
         (if a = q.1 then match x.val, (0 : Fin 2).val with
            | 0, 0 => if b = q.2 then 0 + ((n - b.val : ℕ) : ℂ) else 0
            | 0, 1 => SmMat n b q.2
            | 1, 0 => SpMat n b q.2
            | _, _ => if b = q.2 then 0 + (b.val : ℂ) else 0 else 0))) =
        R_braid n w p q * (((n - q.1.val : ℕ) : ℂ) + ((n - q.2.val : ℕ) : ℂ)) := by
      rw [Finset.sum_eq_single (0 : Fin 2)]
      · rw [Finset.sum_eq_single q.1]
        · rw [Finset.sum_eq_single q.2]
          · simp
          · intro b _ hb; simp [hb]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [ha]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro x _ hx; simp [Ne.symm hx]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hR : (∑ x : Fin 2, ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        ((if p.2 = b then match (0 : Fin 2).val, x.val with
            | 0, 0 => if p.1 = a then 0 + ((n - p.1.val : ℕ) : ℂ) else 0
            | 0, 1 => SmMat n p.1 a
            | 1, 0 => SpMat n p.1 a
            | _, _ => if p.1 = a then 0 + (p.1.val : ℂ) else 0 else 0) +
         (if p.1 = a then match (0 : Fin 2).val, x.val with
            | 0, 0 => if p.2 = b then 0 + ((n - p.2.val : ℕ) : ℂ) else 0
            | 0, 1 => SmMat n p.2 b
            | 1, 0 => SpMat n p.2 b
            | _, _ => if p.2 = b then 0 + (p.2.val : ℂ) else 0 else 0)) *
        (if x = (0 : Fin 2) then R_braid n w (a, b) q else 0)) =
        (((n - p.1.val : ℕ) : ℂ) + ((n - p.2.val : ℕ) : ℂ)) * R_braid n w p q := by
      rw [Finset.sum_eq_single (0 : Fin 2)]
      · rw [Finset.sum_eq_single p.1]
        · rw [Finset.sum_eq_single p.2]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm ha]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro x _ hx; simp [hx]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hL, hR] at h
    have hSzL : (R_braid n w * S2z n) p q =
        R_braid n w p q * ((((n : ℂ) / 2 - (q.1.val : ℂ)) + ((n : ℂ) / 2 - (q.2.val : ℂ)))) := by
      simp only [mul_apply, S2z, kron, SzMat, Matrix.add_apply, Matrix.of_apply, one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single q.1]
      · rw [Finset.sum_eq_single q.2]
        · simp [spinWeight]
        · intro b _ hb; simp [hb, Ne.symm hb]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [ha]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hSzR : (S2z n * R_braid n w) p q =
        ((((n : ℂ) / 2 - (p.1.val : ℂ)) + ((n : ℂ) / 2 - (p.2.val : ℂ)))) * R_braid n w p q := by
      simp only [mul_apply, S2z, kron, SzMat, Matrix.add_apply, Matrix.of_apply, one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p.1]
      · rw [Finset.sum_eq_single p.2]
        · simp [spinWeight]
        · intro b _ hb; simp [hb, Ne.symm hb]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm ha]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hSzL, hSzR]
    have hq1 : ((n - q.1.val : ℕ) : ℂ) = (n : ℂ) - (q.1.val : ℂ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp q.1.isLt)]
    have hq2 : ((n - q.2.val : ℕ) : ℂ) = (n : ℂ) - (q.2.val : ℂ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp q.2.isLt)]
    have hp1 : ((n - p.1.val : ℕ) : ℂ) = (n : ℂ) - (p.1.val : ℂ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp p.1.isLt)]
    have hp2 : ((n - p.2.val : ℕ) : ℂ) = (n : ℂ) - (p.2.val : ℂ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp p.2.isLt)]
    rw [hq1, hq2, hp1, hp2] at h
    linear_combination h

end AllSpin
