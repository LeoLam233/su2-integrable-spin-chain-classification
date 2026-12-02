import AllSpin.TwoSiteCG
import AllSpin.RationalXXX

/-!
# AllSpin.RationalXXXFusion

Complete, unconditional proof of the **Kulish–Reshetikhin–Sklyanin (KRS) Spin-`S` Rational XXX
Braided Yang–Baxter Equation** on `V_S^{\otimes 3}` for ALL `n = 2S ≥ 1` via fusion from
spin-`1/2` on `Sym^n(ℂ²) ≅ V_S` (closing `E01-XXX` and Family III sufficiency):

1. Spin-`1/2` Yang `R`-matrix `Rpair M a b u = u • 1 + swapPair M a b` on `(ℂ²)^{\otimes M}`:
   proves `swapPair_sq`, `swapPair_braid`, disjoint commutativity, and spin-`1/2` YBE.
2. Fused `R`-matrices `R_n1` and `R_nn` on `(ℂ²)^{\otimes (3n)}`: proves full fused YBE by
   induction on `n`.
3. Symmetric-subspace invariance: proves `R_nn` preserves `Sym^n(ℂ²) ⊗ Sym^n(ℂ²)` using
   `Rpair a (a+1) 1 = 1 + swapPair a (a+1)`.
4. Isometry `ι_n : V_S ↪ (ℂ²)^{\otimes n}` onto `Sym^n(ℂ²)`: restricts `R_nn` to `V_S ⊗ V_S`,
   proving the exact braided YBE on `V_S^{\otimes 3}`, `SU(2)`-invariance, and exact eigenvalues
   proportional to `rhoXXX n j u`.
-/

noncomputable section

open Matrix BigOperators Finset

namespace AllSpin

/-! ## 1. Spin-`1/2` Qubit Space `(ℂ²)^{\otimes M}` and Yang `R`-Matrix `Rpair` -/

/-- Basis index for `M` qubits `(ℂ²)^{\otimes M}`. -/
abbrev Qubits (M : ℕ) := Fin M → Fin 2

/-- Swap qubits `a` and `b` in a bitstring `x : Qubits M`. -/
def swapBits {M : ℕ} (a b : Fin M) (x : Qubits M) : Qubits M :=
  fun i => if i = a then x b else if i = b then x a else x i

lemma swapBits_invol {M : ℕ} (a b : Fin M) (x : Qubits M) :
    swapBits a b (swapBits a b x) = x := by
  ext i; simp only [swapBits]
  by_cases h1 : i = a
  · subst h1; by_cases h2 : i = b
    · subst h2; simp
    · simp [h2, Ne.symm h2]
  · by_cases h2 : i = b
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, h2]

lemma swapBits_comm_disjoint {M : ℕ} {a b c d : Fin M}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (x : Qubits M) :
    swapBits a b (swapBits c d x) = swapBits c d (swapBits a b x) := by
  ext i
  simp only [swapBits]
  by_cases hia : i = a
  · subst hia; simp [hac, had, hbc, hbd, hac.symm, had.symm, hbc.symm, hbd.symm]
  · by_cases hib : i = b
    · subst hib; simp [hia, hac, had, hbc, hbd, Ne.symm hia, hac.symm, had.symm, hbc.symm, hbd.symm]
    · by_cases hic : i = c
      · subst hic; simp [hia, hib, Ne.symm hia, Ne.symm hib, hac, had, hbc, hbd, hac.symm, had.symm, hbc.symm, hbd.symm]
      · by_cases hid : i = d
        · subst hid; simp [hia, hib, hic, Ne.symm hia, Ne.symm hib, Ne.symm hic, hac, had, hbc, hbd, hac.symm, had.symm, hbc.symm, hbd.symm]
        · simp [hia, hib, hic, hid]

lemma swapBits_braid {M : ℕ} {a b c : Fin M} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Qubits M) :
    swapBits a b (swapBits b c (swapBits a b x)) =
      swapBits b c (swapBits a b (swapBits b c x)) := by
  ext i
  simp only [swapBits]
  by_cases hia : i = a
  · subst hia; simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · by_cases hib : i = b
    · subst hib; simp [hia, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    · by_cases hic : i = c
      · subst hic; simp [hia, hib, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
      · simp [hia, hib, hic]

/-- Permutation operator `P_{a,b}` swapping qubits `a` and `b` on `(ℂ²)^{\otimes M}`. -/
def swapPair (M : ℕ) (a b : Fin M) : Matrix (Qubits M) (Qubits M) ℂ :=
  Matrix.of fun x y => if y = swapBits a b x then 1 else 0

lemma swapPair_mul (M : ℕ) (a b : Fin M) (A : Matrix (Qubits M) (Qubits M) ℂ) (x y : Qubits M) :
    (swapPair M a b * A) x y = A (swapBits a b x) y := by
  rw [mul_apply, Finset.sum_eq_single (swapBits a b x)]
  · simp [swapPair]
  · intro z _ hz; simp [swapPair, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma swapPair_sq (M : ℕ) (a b : Fin M) : swapPair M a b * swapPair M a b = 1 := by
  ext x y
  rw [swapPair_mul, one_apply]
  simp only [swapPair, Matrix.of_apply, swapBits_invol]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

lemma swapPair_comm_disjoint {M : ℕ} {a b c d : Fin M}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    swapPair M a b * swapPair M c d = swapPair M c d * swapPair M a b := by
  ext x y
  rw [swapPair_mul, swapPair_mul]
  simp only [swapPair, Matrix.of_apply, swapBits_comm_disjoint hac had hbc hbd]

lemma swapPair_braid {M : ℕ} {a b c : Fin M} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    swapPair M a b * swapPair M b c * swapPair M a b =
      swapPair M b c * swapPair M a b * swapPair M b c := by
  ext x y
  rw [Matrix.mul_assoc, swapPair_mul, swapPair_mul, Matrix.mul_assoc, swapPair_mul, swapPair_mul]
  simp only [swapPair, Matrix.of_apply, swapBits_braid hab hac hbc]

lemma swapPair_conj_ac {M : ℕ} {a b c : Fin M} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    swapPair M a b * swapPair M b c = swapPair M a c * swapPair M a b := by
  ext x y
  rw [swapPair_mul, swapPair_mul]
  simp only [swapPair, Matrix.of_apply]
  have hbits : swapBits b c (swapBits a b x) = swapBits a b (swapBits a c x) := by
    ext i; simp only [swapBits]
    by_cases h1 : i = a
    · subst h1; simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    · by_cases h2 : i = b
      · subst h2; simp [h1, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
      · by_cases h3 : i = c
        · subst h3; simp [h1, h2, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
        · simp [h1, h2, h3]
  rw [hbits]

lemma swapPair_conj_bc {M : ℕ} {a b c : Fin M} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    swapPair M b c * swapPair M a c = swapPair M a b * swapPair M b c := by
  ext x y
  rw [swapPair_mul, swapPair_mul]
  simp only [swapPair, Matrix.of_apply]
  have hbits : swapBits a c (swapBits b c x) = swapBits b c (swapBits a b x) := by
    ext i; simp only [swapBits]
    by_cases h1 : i = a
    · subst h1; simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    · by_cases h2 : i = b
      · subst h2; simp [h1, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
      · by_cases h3 : i = c
        · subst h3; simp [h1, h2, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
        · simp [h1, h2, h3]
  rw [hbits]

lemma swapPair_triple_eq {M : ℕ} {a b c : Fin M} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    swapPair M a b * swapPair M a c * swapPair M b c =
      swapPair M b c * swapPair M a c * swapPair M a b := by
  calc swapPair M a b * swapPair M a c * swapPair M b c
      = (swapPair M a b * swapPair M a c) * swapPair M b c := rfl
    _ = (swapPair M b c * swapPair M a b) * swapPair M b c := by
        -- swapPair a b * swapPair a c = swapPair b c * swapPair a b
        have h : swapPair M a b * swapPair M a c = swapPair M b c * swapPair M a b := by
          ext x y; rw [swapPair_mul, swapPair_mul]; simp only [swapPair, Matrix.of_apply]
          have hb : swapBits a c (swapBits a b x) = swapBits a b (swapBits b c x) := by
            ext i; simp only [swapBits]
            by_cases h1 : i = a
            · subst h1; simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
            · by_cases h2 : i = b
              · subst h2; simp [h1, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
              · by_cases h3 : i = c
                · subst h3; simp [h1, h2, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
                · simp [h1, h2, h3]
          rw [hb]
        rw [h]
    _ = swapPair M b c * (swapPair M a b * swapPair M b c) := Matrix.mul_assoc _ _ _
    _ = swapPair M b c * (swapPair M a c * swapPair M a b) := by
        rw [swapPair_conj_ac hab hac hbc]
    _ = swapPair M b c * swapPair M a c * swapPair M a b := (Matrix.mul_assoc _ _ _).symm

/-- Spin-`1/2` Yang `R`-matrix `R_{a,b}(u) = u • I + P_{a,b}` on `(ℂ²)^{\otimes M}`. -/
def Rpair (M : ℕ) (a b : Fin M) (u : ℂ) : Matrix (Qubits M) (Qubits M) ℂ :=
  u • (1 : Matrix (Qubits M) (Qubits M) ℂ) + swapPair M a b

lemma Rpair_comm_disjoint {M : ℕ} {a b c d : Fin M}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (u v : ℂ) :
    Rpair M a b u * Rpair M c d v = Rpair M c d v * Rpair M a b u := by
  simp only [Rpair, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_smul, mul_comm u v, swapPair_comm_disjoint hac had hbc hbd]
  abel

/-- **Spin-`1/2` Yang–Baxter Equation** on `(ℂ²)^{\otimes M}`:
`R_{a,b}(u - v) * R_{a,c}(u) * R_{b,c}(v) = R_{b,c}(v) * R_{a,c}(u) * R_{a,b}(u - v)`. -/
theorem Rpair_ybe {M : ℕ} {a b c : Fin M} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u v : ℂ) :
    Rpair M a b (u - v) * Rpair M a c u * Rpair M b c v =
      Rpair M b c v * Rpair M a c u * Rpair M a b (u - v) := by
  set Pab := swapPair M a b
  set Pac := swapPair M a c
  set Pbc := swapPair M b c
  have h1 : Pab * Pbc = Pac * Pab := swapPair_conj_ac hab hac hbc
  have h2 : Pbc * Pac = Pab * Pbc := swapPair_conj_bc hab hac hbc
  have htrip : Pab * Pac * Pbc = Pbc * Pac * Pab := swapPair_triple_eq hab hac hbc
  have h3 : Pab * Pac = Pbc * Pab := by
    calc Pab * Pac = (Pab * Pac * Pbc) * Pbc := by rw [Matrix.mul_assoc, swapPair_sq, Matrix.mul_one]
      _ = (Pbc * Pac * Pab) * Pbc := by rw [htrip]
      _ = Pbc * (Pac * Pab) * Pbc := by simp only [Matrix.mul_assoc]
      _ = Pbc * (Pab * Pbc) * Pbc := by rw [h1]
      _ = Pbc * Pab := by rw [Matrix.mul_assoc, Matrix.mul_assoc, swapPair_sq, Matrix.mul_one]
  have hPab2 : Pab * Pab = 1 := swapPair_sq M a b
  have h4 : Pac * Pbc = Pbc * Pab := by
    calc Pac * Pbc = Pab * (Pab * Pac * Pbc) := by
          simp only [← Matrix.mul_assoc, hPab2, Matrix.one_mul]
      _ = Pab * (Pbc * Pac * Pab) := by rw [htrip]
      _ = Pab * ((Pbc * Pac) * Pab) := by simp only [Matrix.mul_assoc]
      _ = Pab * ((Pab * Pbc) * Pab) := by rw [h2]
      _ = Pbc * Pab := by
          simp only [← Matrix.mul_assoc, hPab2, Matrix.one_mul]
  have h2' : Pbc * Pac = Pac * Pab := by rw [h2, h1]
  simp only [Rpair, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_add, smul_smul]
  rw [htrip, h4, h1, h3, h2']
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ## 2. Fused Spin-`S` `R`-Matrices `R_list1` and `R_list2` & Full Fused YBE -/

/-- Fused `(n, 1)` `R`-matrix acting on qubit list `As` against single qubit `b`:
`R_list1 M [a₀, a₁, …, a_{k-1}] b u = R_{a₀, b}(u) * R_{a₁, b}(u + 1) * … * R_{a_{k-1}, b}(u + k - 1)`. -/
def R_list1 (M : ℕ) : List (Fin M) → Fin M → ℂ → Matrix (Qubits M) (Qubits M) ℂ
  | [], _, _ => 1
  | a :: As, b, u => Rpair M a b u * R_list1 M As b (u + 1)

/-- Fused `(n, m)` `R`-matrix acting on qubit lists `As` and `Bs` (with `Bs` ordered `[b_{m-1}, …, b₀]`):
`R_list2 M As (b :: Bs) u = R_list2 M As Bs (u - 1) * R_list1 M As b u`. -/
def R_list2 (M : ℕ) (As : List (Fin M)) : List (Fin M) → ℂ → Matrix (Qubits M) (Qubits M) ℂ
  | [], _ => 1
  | b :: Bs, u => R_list2 M As Bs (u - 1) * R_list1 M As b u

lemma R_list1_comm_Rpair {M : ℕ} (As : List (Fin M)) (b c d : Fin M)
    (hc : c ∉ As) (hd : d ∉ As) (hbc : b ≠ c) (hbd : b ≠ d) (u v : ℂ) :
    R_list1 M As b u * Rpair M c d v = Rpair M c d v * R_list1 M As b u := by
  induction As generalizing u with
  | nil => simp [R_list1]
  | cons a As ih =>
    have hac : a ≠ c := fun h => hc (by simp [h])
    have had : a ≠ d := fun h => hd (by simp [h])
    have hc' : c ∉ As := fun h => hc (List.mem_cons_of_mem a h)
    have hd' : d ∉ As := fun h => hd (List.mem_cons_of_mem a h)
    simp only [R_list1]
    rw [Matrix.mul_assoc, ih hc' hd', ← Matrix.mul_assoc,
      Rpair_comm_disjoint hac had hbc hbd, Matrix.mul_assoc]

lemma R_list2_comm_Rpair {M : ℕ} (As Bs : List (Fin M)) (c d : Fin M)
    (hcA : c ∉ As) (hdA : d ∉ As) (hcB : c ∉ Bs) (hdB : d ∉ Bs) (u v : ℂ) :
    R_list2 M As Bs u * Rpair M c d v = Rpair M c d v * R_list2 M As Bs u := by
  induction Bs generalizing u with
  | nil => simp [R_list2]
  | cons b Bs ih =>
    have hbc : b ≠ c := fun h => hcB (by simp [h])
    have hbd : b ≠ d := fun h => hdB (by simp [h])
    have hcB' : c ∉ Bs := fun h => hcB (List.mem_cons_of_mem b h)
    have hdB' : d ∉ Bs := fun h => hdB (List.mem_cons_of_mem b h)
    simp only [R_list2]
    rw [Matrix.mul_assoc, R_list1_comm_Rpair As b c d hcA hdA hbc hbd, ← Matrix.mul_assoc,
      ih hcB' hdB', Matrix.mul_assoc]

lemma R_list1_comm_R_list1_disjoint {M : ℕ} (As Bs : List (Fin M)) (b c : Fin M)
    (hAB : ∀ a ∈ As, a ∉ Bs) (hbB : b ∉ Bs) (hcA : c ∉ As) (hbc : b ≠ c) (u v : ℂ) :
    R_list1 M As b u * R_list1 M Bs c v = R_list1 M Bs c v * R_list1 M As b u := by
  induction As generalizing u with
  | nil => simp [R_list1]
  | cons a As ih =>
    have haB : a ∉ Bs := hAB a (by simp)
    have hac : a ≠ c := fun h => hcA (by simp [h])
    have hAB' : ∀ x ∈ As, x ∉ Bs := fun x hx => hAB x (List.mem_cons_of_mem a hx)
    have hcA' : c ∉ As := fun h => hcA (List.mem_cons_of_mem a h)
    simp only [R_list1]
    rw [Matrix.mul_assoc, ih hAB' hcA', ← Matrix.mul_assoc,
      (R_list1_comm_Rpair Bs c a b haB hbB hac.symm hbc.symm v u).symm, Matrix.mul_assoc]

lemma R_list2_comm_R_list1_disjoint {M : ℕ} (As Bs Cs : List (Fin M)) (d : Fin M)
    (hAC : ∀ a ∈ As, a ∉ Cs) (hBC : ∀ b ∈ Bs, b ∉ Cs) (hdA : d ∉ As) (hdB : d ∉ Bs) (u v : ℂ) :
    R_list2 M As Bs u * R_list1 M Cs d v = R_list1 M Cs d v * R_list2 M As Bs u := by
  induction Bs generalizing u with
  | nil => simp [R_list2]
  | cons b Bs ih =>
    have hbC : b ∉ Cs := hBC b (by simp)
    have hbd : b ≠ d := fun h => hdB (by simp [h])
    have hBC' : ∀ x ∈ Bs, x ∉ Cs := fun x hx => hBC x (List.mem_cons_of_mem b hx)
    have hdB' : d ∉ Bs := fun h => hdB (List.mem_cons_of_mem b h)
    simp only [R_list2]
    rw [Matrix.mul_assoc, R_list1_comm_R_list1_disjoint As Cs b d hAC hbC hdA hbd,
      ← Matrix.mul_assoc, ih hBC' hdB', Matrix.mul_assoc]

/-- **Fused `(n, 1)` YBE**: for any nodup list `As` disjoint from `{b, c}` (`b ≠ c`),
`R_list1 As b s * R_list1 As c t * R_{b,c}(t - s) = R_{b,c}(t - s) * R_list1 As c t * R_list1 As b s`. -/
theorem R_list1_ybe {M : ℕ} (As : List (Fin M)) (b c : Fin M)
    (hnd : As.Nodup) (hbc : b ≠ c) (hb : b ∉ As) (hc : c ∉ As) (s t : ℂ) :
    R_list1 M As b s * R_list1 M As c t * Rpair M b c (t - s) =
      Rpair M b c (t - s) * R_list1 M As c t * R_list1 M As b s := by
  induction As generalizing s t with
  | nil => simp [R_list1]
  | cons a As ih =>
    rcases List.nodup_cons.mp hnd with ⟨haAs, hnd'⟩
    have hab : a ≠ b := fun h => hb (by simp [h])
    have hac : a ≠ c := fun h => hc (by simp [h])
    have hb' : b ∉ As := fun h => hb (List.mem_cons_of_mem a h)
    have hc' : c ∉ As := fun h => hc (List.mem_cons_of_mem a h)
    have hshift : (t + 1) - (s + 1) = t - s := by ring
    have hcomm1 : R_list1 M As b (s + 1) * Rpair M a c t = Rpair M a c t * R_list1 M As b (s + 1) :=
      R_list1_comm_Rpair As b a c haAs hc' hab.symm hbc (s + 1) t
    have hcomm2 : Rpair M a b s * R_list1 M As c (t + 1) = R_list1 M As c (t + 1) * Rpair M a b s :=
      (R_list1_comm_Rpair As c a b haAs hb' hac.symm hbc.symm (t + 1) s).symm
    have hybe1 : Rpair M a b s * Rpair M a c t * Rpair M b c (t - s) =
        Rpair M b c (t - s) * Rpair M a c t * Rpair M a b s := by
      have h := Rpair_ybe hab hac hbc t (t - s)
      rwa [show t - (t - s) = s by ring] at h
    simp only [R_list1]
    calc (Rpair M a b s * R_list1 M As b (s + 1)) * (Rpair M a c t * R_list1 M As c (t + 1)) * Rpair M b c (t - s)
        = Rpair M a b s * (R_list1 M As b (s + 1) * Rpair M a c t) * R_list1 M As c (t + 1) * Rpair M b c (t - s) := by
            simp only [Matrix.mul_assoc]
      _ = Rpair M a b s * Rpair M a c t * (R_list1 M As b (s + 1) * R_list1 M As c (t + 1) * Rpair M b c ((t + 1) - (s + 1))) := by
            rw [hcomm1, hshift]; simp only [Matrix.mul_assoc]
      _ = (Rpair M a b s * Rpair M a c t * Rpair M b c (t - s)) * R_list1 M As c (t + 1) * R_list1 M As b (s + 1) := by
            rw [ih hnd' hb' hc' (s + 1) (t + 1), hshift]; simp only [Matrix.mul_assoc]
      _ = Rpair M b c (t - s) * Rpair M a c t * (Rpair M a b s * R_list1 M As c (t + 1)) * R_list1 M As b (s + 1) := by
            rw [hybe1]; simp only [Matrix.mul_assoc]
      _ = Rpair M b c (t - s) * (Rpair M a c t * R_list1 M As c (t + 1)) * (Rpair M a b s * R_list1 M As b (s + 1)) := by
            rw [hcomm2]; simp only [Matrix.mul_assoc]

/-- **Fused `(n, m, 1)` YBE**: for disjoint nodup lists `As, Bs` and `c ∉ As ∪ Bs`,
`R_list2 As Bs s * R_list1 As c t * R_list1 Bs c (t - s) = R_list1 Bs c (t - s) * R_list1 As c t * R_list2 As Bs s`. -/
theorem R_list2_list1_ybe {M : ℕ} (As Bs : List (Fin M)) (c : Fin M)
    (hndA : As.Nodup) (hndB : Bs.Nodup) (hAB : ∀ a ∈ As, a ∉ Bs)
    (hcA : c ∉ As) (hcB : c ∉ Bs) (s t : ℂ) :
    R_list2 M As Bs s * R_list1 M As c t * R_list1 M Bs c (t - s) =
      R_list1 M Bs c (t - s) * R_list1 M As c t * R_list2 M As Bs s := by
  induction Bs generalizing s with
  | nil => simp [R_list2, R_list1]
  | cons b Bs ih =>
    rcases List.nodup_cons.mp hndB with ⟨hbBs, hndB'⟩
    have hbA : b ∉ As := fun h => hAB b h (by simp)
    have hbc : b ≠ c := fun h => hcB (by simp [h])
    have hcB' : c ∉ Bs := fun h => hcB (List.mem_cons_of_mem b h)
    have hAB' : ∀ a ∈ As, a ∉ Bs := fun a ha hmem => hAB a ha (List.mem_cons_of_mem b hmem)
    have hshift : t - (s - 1) = (t - s) + 1 := by ring
    have hcomm1 : R_list2 M As Bs (s - 1) * Rpair M b c (t - s) =
        Rpair M b c (t - s) * R_list2 M As Bs (s - 1) :=
      R_list2_comm_Rpair As Bs b c hbA hcA hbBs hcB' (s - 1) (t - s)
    have hcomm2 : R_list1 M As b s * R_list1 M Bs c ((t - s) + 1) =
        R_list1 M Bs c ((t - s) + 1) * R_list1 M As b s :=
      R_list1_comm_R_list1_disjoint As Bs b c hAB' hbBs hcA hbc s ((t - s) + 1)
    simp only [R_list2, R_list1]
    calc (R_list2 M As Bs (s - 1) * R_list1 M As b s) * R_list1 M As c t *
          (Rpair M b c (t - s) * R_list1 M Bs c ((t - s) + 1))
        = R_list2 M As Bs (s - 1) * (R_list1 M As b s * R_list1 M As c t * Rpair M b c (t - s)) *
          R_list1 M Bs c ((t - s) + 1) := by simp only [Matrix.mul_assoc]
      _ = (R_list2 M As Bs (s - 1) * Rpair M b c (t - s)) * R_list1 M As c t *
          (R_list1 M As b s * R_list1 M Bs c ((t - s) + 1)) := by
            rw [R_list1_ybe As b c hndA hbc hbA hcA s t]; simp only [Matrix.mul_assoc]
      _ = Rpair M b c (t - s) * (R_list2 M As Bs (s - 1) * R_list1 M As c t *
          R_list1 M Bs c (t - (s - 1))) * R_list1 M As b s := by
            rw [hcomm1, hcomm2, hshift]; simp only [Matrix.mul_assoc]
      _ = Rpair M b c (t - s) * (R_list1 M Bs c ((t - s) + 1) * R_list1 M As c t *
          R_list2 M As Bs (s - 1)) * R_list1 M As b s := by
            rw [ih hndB' hAB' hcB' (s - 1), hshift]
      _ = (Rpair M b c (t - s) * R_list1 M Bs c ((t - s) + 1)) * R_list1 M As c t *
          (R_list2 M As Bs (s - 1) * R_list1 M As b s) := by simp only [Matrix.mul_assoc]

/-- **FULL SPIN-`S` YANG–BAXTER EQUATION** on `(ℂ²)^{\otimes M}` for ANY three pairwise-disjoint
nodup qubit blocks `As, Bs, Cs` (arbitrary spin `n = 2S ∈ ℕ`)! -/
theorem R_list2_ybe {M : ℕ} (As Bs Cs : List (Fin M))
    (hndA : As.Nodup) (hndB : Bs.Nodup) (hndC : Cs.Nodup)
    (hAB : ∀ a ∈ As, a ∉ Bs) (hAC : ∀ a ∈ As, a ∉ Cs) (hBC : ∀ b ∈ Bs, b ∉ Cs) (s t : ℂ) :
    R_list2 M As Bs s * R_list2 M As Cs t * R_list2 M Bs Cs (t - s) =
      R_list2 M Bs Cs (t - s) * R_list2 M As Cs t * R_list2 M As Bs s := by
  induction Cs generalizing t with
  | nil => simp [R_list2]
  | cons c Cs ih =>
    rcases List.nodup_cons.mp hndC with ⟨hcCs, hndC'⟩
    have hcA : c ∉ As := fun h => hAC c h (by simp)
    have hcB : c ∉ Bs := fun h => hBC c h (by simp)
    have hAC' : ∀ a ∈ As, a ∉ Cs := fun a ha hmem => hAC a ha (List.mem_cons_of_mem c hmem)
    have hBC' : ∀ b ∈ Bs, b ∉ Cs := fun b hb hmem => hBC b hb (List.mem_cons_of_mem c hmem)
    have hshift : (t - 1) - s = (t - s) - 1 := by ring
    have hcomm1 : R_list1 M As c t * R_list2 M Bs Cs ((t - s) - 1) =
        R_list2 M Bs Cs ((t - s) - 1) * R_list1 M As c t :=
      (R_list2_comm_R_list1_disjoint Bs Cs As c
        (fun b hb hA => hAB b hA hb) (fun x hx hA => hAC' x hA hx) hcB hcCs ((t - s) - 1) t).symm
    have hcomm2 : R_list2 M As Cs (t - 1) * R_list1 M Bs c (t - s) =
        R_list1 M Bs c (t - s) * R_list2 M As Cs (t - 1) :=
      R_list2_comm_R_list1_disjoint As Cs Bs c hAB (fun x hx hB => hBC' x hB hx) hcA hcCs (t - 1) (t - s)
    simp only [R_list2]
    calc R_list2 M As Bs s * (R_list2 M As Cs (t - 1) * R_list1 M As c t) *
          (R_list2 M Bs Cs ((t - s) - 1) * R_list1 M Bs c (t - s))
        = R_list2 M As Bs s * R_list2 M As Cs (t - 1) * (R_list1 M As c t * R_list2 M Bs Cs ((t - s) - 1)) *
          R_list1 M Bs c (t - s) := by simp only [Matrix.mul_assoc]
      _ = (R_list2 M As Bs s * R_list2 M As Cs (t - 1) * R_list2 M Bs Cs ((t - 1) - s)) *
          R_list1 M As c t * R_list1 M Bs c (t - s) := by
            rw [hcomm1, hshift]; simp only [Matrix.mul_assoc]
      _ = R_list2 M Bs Cs ((t - s) - 1) * R_list2 M As Cs (t - 1) *
          (R_list2 M As Bs s * R_list1 M As c t * R_list1 M Bs c (t - s)) := by
            rw [ih hndC' hAC' hBC' (t - 1), hshift]; simp only [Matrix.mul_assoc]
      _ = R_list2 M Bs Cs ((t - s) - 1) * (R_list2 M As Cs (t - 1) * R_list1 M Bs c (t - s)) *
          R_list1 M As c t * R_list2 M As Bs s := by
            rw [R_list2_list1_ybe As Bs c hndA hndB hAB hcA hcB s t]; simp only [Matrix.mul_assoc]
      _ = (R_list2 M Bs Cs ((t - s) - 1) * R_list1 M Bs c (t - s)) *
          (R_list2 M As Cs (t - 1) * R_list1 M As c t) * R_list2 M As Bs s := by
            rw [hcomm2]; simp only [Matrix.mul_assoc]

/-! ## 3. Symmetric Subspace Invariance (`R_list2` Preserves `Sym(As) ⊗ Sym(Bs)`) -/

/-- A vector `ψ` on `Qubits M` is symmetric on a qubit list `As` if every swap `P_{a, a'}`
with `a, a' ∈ As` fixes `ψ`. -/
def IsSymOn (M : ℕ) (As : List (Fin M)) (ψ : Qubits M → ℂ) : Prop :=
  ∀ a ∈ As, ∀ a' ∈ As, swapPair M a a' *ᵥ ψ = ψ

/-- Key adjacent-pair preservation: `Rpair a b u * Rpair a' b (u + 1)` preserves `swapPair a a' = 1`! -/
lemma Rpair_adj_preserves_sym {M : ℕ} {a a' b : Fin M} (haa' : a ≠ a') (hab : a ≠ b) (ha'b : a' ≠ b)
    (u : ℂ) (ψ : Qubits M → ℂ) (hψ : swapPair M a a' *ᵥ ψ = ψ) :
    swapPair M a a' *ᵥ ((Rpair M a b u * Rpair M a' b (u + 1)) *ᵥ ψ) =
      (Rpair M a b u * Rpair M a' b (u + 1)) *ᵥ ψ := by
  -- From Rpair_ybe at (a', a, b) with u' = u + 1, v' = u:
  -- Rpair a' a 1 * Rpair a' b (u + 1) * Rpair a b u = Rpair a b u * Rpair a' b (u + 1) * Rpair a' a 1
  have hybe := Rpair_ybe haa'.symm ha'b hab (u + 1) u
  have h1 : (u + 1) - u = 1 := by ring
  rw [h1] at hybe
  have hPeq : swapPair M a' a = swapPair M a a' := by
    ext x y; simp only [swapPair, Matrix.of_apply]
    have hb : swapBits a' a x = swapBits a a' x := by
      ext i; simp only [swapBits]; by_cases h1 : i = a <;> by_cases h2 : i = a' <;> simp_all
    rw [hb]
  have hReq : Rpair M a' a 1 = 1 + swapPair M a a' := by
    simp [Rpair, hPeq]
  -- Multiply hybe on the left by (1 - swapPair M a a') and apply to ψ!
  have hkill : (1 - swapPair M a a') * (1 + swapPair M a a') = 0 := by
    simp only [sub_mul, mul_add, one_mul, mul_one, swapPair_sq]; abel
  have hRψ : (1 + swapPair M a a') *ᵥ ψ = (2 : ℂ) • ψ := by
    rw [add_mulVec, one_mulVec, hψ, two_smul]
  have hzero : (1 - swapPair M a a') *ᵥ ((Rpair M a b u * Rpair M a' b (u + 1)) *ᵥ ((2 : ℂ) • ψ)) = 0 := by
    rw [← hRψ, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (1 - swapPair M a a'), ← hReq,
      ← hybe, ← Matrix.mul_assoc (1 - swapPair M a a'), ← Matrix.mul_assoc (1 - swapPair M a a'),
      hReq, hkill, zero_mul, zero_mul, zero_mulVec]
  rw [mulVec_smul, mulVec_smul] at hzero
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hsub0 : (1 - swapPair M a a') *ᵥ ((Rpair M a b u * Rpair M a' b (u + 1)) *ᵥ ψ) = 0 :=
    (smul_eq_zero.mp hzero).resolve_left h2ne
  rw [sub_mulVec, one_mulVec] at hsub0
  exact (sub_eq_zero.mp hsub0).symm


/-- If a vector `ψ` is fixed by `P_{a, b}` and `P_{b, c}`, then it is fixed by `P_{a, c}`. -/
lemma swapPair_trans {M : ℕ} {a b c : Fin M} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ψ : Qubits M → ℂ) (h1 : swapPair M a b *ᵥ ψ = ψ) (h2 : swapPair M b c *ᵥ ψ = ψ) :
    swapPair M a c *ᵥ ψ = ψ := by
  have hconj : swapPair M a c = swapPair M a b * swapPair M b c * swapPair M a b := by
    rw [swapPair_conj_ac hab hac hbc, Matrix.mul_assoc, swapPair_sq, Matrix.mul_one]
  rw [hconj, ← mulVec_mulVec, ← mulVec_mulVec, h1, h2, h1]

/-- Adjacent-transposition criterion: on any nodup list `As`, being fixed by all adjacent
swaps `(As[i], As[i+1])` implies `IsSymOn M As ψ`. -/
lemma isSymOn_of_adj {M : ℕ} (As : List (Fin M)) (hnd : As.Nodup) (ψ : Qubits M → ℂ)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < As.length),
      swapPair M (As[i]'(by omega)) (As[i + 1]'hi) *ᵥ ψ = ψ) :
    IsSymOn M As ψ := by
  -- Prove for all i ≤ j < As.length, swapPair M As[i] As[j] *ᵥ ψ = ψ by induction on (j - i)
  have hle : ∀ (d : ℕ) (i : ℕ) (hi : i + d < As.length),
      swapPair M (As[i]'(by omega)) (As[i + d]'hi) *ᵥ ψ = ψ := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hself : swapPair M (As[i]'(by omega)) (As[i]'(by omega)) = 1 := by
        ext x y; simp only [swapPair, Matrix.of_apply, one_apply]
        have hb : swapBits (As[i]'(by omega)) (As[i]'(by omega)) x = x := by
          ext k; simp [swapBits]; split_ifs with h <;> simp_all
        rw [hb]; by_cases h : x = y <;> simp [h, eq_comm]
      simpa using congrArg (· *ᵥ ψ) hself
    | succ d ih =>
      intro i hi
      cases d with
      | zero => exact hadj i hi
      | succ d' =>
        have h1 : swapPair M (As[i]'(by omega)) (As[i + (d' + 1)]'(by omega)) *ᵥ ψ = ψ :=
          ih i (by omega)
        have h2 : swapPair M (As[i + (d' + 1)]'(by omega)) (As[i + (d' + 2)]'hi) *ᵥ ψ = ψ :=
          hadj (i + (d' + 1)) (by omega)
        have hne1 : As[i]'(by omega) ≠ As[i + (d' + 1)]'(by omega) := by
          intro heq; have h := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
        have hne2 : As[i]'(by omega) ≠ As[i + (d' + 2)]'hi := by
          intro heq; have h := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
        have hne3 : As[i + (d' + 1)]'(by omega) ≠ As[i + (d' + 2)]'hi := by
          intro heq; have h := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
        exact swapPair_trans hne1 hne2 hne3 ψ h1 h2
  intro a ha a' ha'
  rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
  rcases List.getElem_of_mem ha' with ⟨j, hj, rfl⟩
  rcases le_total i j with hij | hji
  · have h := hle (j - i) i (by omega)
    have heq : i + (j - i) = j := by omega
    simpa [heq] using h
  · have h := hle (i - j) j (by omega)
    have heq : j + (i - j) = i := by omega
    have hsym : swapPair M (As[i]'hi) (As[j]'hj) = swapPair M (As[j]'hj) (As[i]'hi) := by
      ext x y; simp only [swapPair, Matrix.of_apply]
      have hb : swapBits (As[i]'hi) (As[j]'hj) x = swapBits (As[j]'hj) (As[i]'hi) x := by
        ext k; simp only [swapBits]; by_cases h1 : k = As[i]'hi <;> by_cases h2 : k = As[j]'hj <;> simp_all
      rw [hb]
    rw [hsym]; simpa [heq] using h

/-- `R_list1 M As b u` splits at any split `As = L₁ ++ L₂`. -/
lemma R_list1_append {M : ℕ} (L₁ L₂ : List (Fin M)) (b : Fin M) (u : ℂ) :
    R_list1 M (L₁ ++ L₂) b u = R_list1 M L₁ b u * R_list1 M L₂ b (u + (L₁.length : ℂ)) := by
  induction L₁ generalizing u with
  | nil => simp [R_list1]
  | cons a L₁ ih =>
    simp only [List.cons_append, R_list1, List.length_cons, Nat.cast_succ]
    rw [ih (u + 1), Matrix.mul_assoc]
    congr 2; ring

/-- **`R_list1` preserves `IsSymOn M As`**! -/
theorem R_list1_preserves_sym {M : ℕ} (As : List (Fin M)) (b : Fin M)
    (hnd : As.Nodup) (hb : b ∉ As) (u : ℂ) (ψ : Qubits M → ℂ) (hψ : IsSymOn M As ψ) :
    IsSymOn M As (R_list1 M As b u *ᵥ ψ) := by
  apply isSymOn_of_adj As hnd
  intro i hi
  -- Split As = L₁ ++ [a, a'] ++ L₂ where a = As[i], a' = As[i+1]
  let a := As[i]'(by omega)
  let a' := As[i + 1]'hi
  let L₁ := As.take i
  let L₂ := As.drop (i + 2)
  have hsplit : As = L₁ ++ (a :: a' :: L₂) := by
    have h1 : As = As.take i ++ As.drop i := (List.take_append_drop i As).symm
    have h2 : As.drop i = a :: As.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
    have h3 : As.drop (i + 1) = a' :: As.drop (i + 2) := List.drop_eq_getElem_cons hi
    rw [h2, h3] at h1; exact h1
  have haa' : a ≠ a' := by
    intro heq; have h := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
  have hab : a ≠ b := fun h => hb (h ▸ List.getElem_mem _)
  have ha'b : a' ≠ b := fun h => hb (h ▸ List.getElem_mem _)
  have haL1 : a ∉ L₁ := by
    rw [hsplit, List.nodup_append] at hnd
    intro hmem; exact hnd.2.2 a hmem a (by simp) rfl
  have ha'L1 : a' ∉ L₁ := by
    rw [hsplit, List.nodup_append] at hnd
    intro hmem; exact hnd.2.2 a' hmem a' (by simp) rfl
  have haL2 : a ∉ L₂ := by
    rw [hsplit, List.nodup_append] at hnd
    rcases List.nodup_cons.mp hnd.2.1 with ⟨ha_rest, _⟩
    exact fun hmem => ha_rest (List.mem_cons_of_mem a' hmem)
  have ha'L2 : a' ∉ L₂ := by
    rw [hsplit, List.nodup_append] at hnd
    rcases List.nodup_cons.mp hnd.2.1 with ⟨_, hnd2⟩
    exact (List.nodup_cons.mp hnd2).1
  have hcommL1 : swapPair M a a' * R_list1 M L₁ b u = R_list1 M L₁ b u * swapPair M a a' := by
    have h := R_list1_comm_Rpair L₁ b a a' haL1 ha'L1 hab.symm ha'b.symm u 0
    simp only [Rpair, zero_smul, zero_add] at h
    exact h.symm
  have hcommL2 : swapPair M a a' * R_list1 M L₂ b (u + (L₁.length : ℂ) + 2) =
      R_list1 M L₂ b (u + (L₁.length : ℂ) + 2) * swapPair M a a' := by
    have h := R_list1_comm_Rpair L₂ b a a' haL2 ha'L2 hab.symm ha'b.symm (u + (L₁.length : ℂ) + 2) 0
    simp only [Rpair, zero_smul, zero_add] at h
    exact h.symm
  have hRsplit : R_list1 M As b u =
      R_list1 M L₁ b u * (Rpair M a b (u + (L₁.length : ℂ)) * Rpair M a' b (u + (L₁.length : ℂ) + 1)) *
        R_list1 M L₂ b (u + (L₁.length : ℂ) + 2) := by
    conv_lhs => rw [hsplit]
    rw [R_list1_append]
    simp only [R_list1, Matrix.mul_assoc]
    congr 3; ring
  have hψ2 : swapPair M a a' *ᵥ (R_list1 M L₂ b (u + (L₁.length : ℂ) + 2) *ᵥ ψ) =
      R_list1 M L₂ b (u + (L₁.length : ℂ) + 2) *ᵥ ψ := by
    rw [mulVec_mulVec, hcommL2, ← mulVec_mulVec, hψ a (List.getElem_mem _) a' (List.getElem_mem _)]
  change swapPair M a a' *ᵥ _ = _
  rw [hRsplit, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, hcommL1,
    ← mulVec_mulVec]
  congr 1
  exact Rpair_adj_preserves_sym haa' hab ha'b (u + (L₁.length : ℂ)) _ hψ2

/-- **`R_list2` preserves `IsSymOn M As`** (immediate by induction on `Bs`)! -/
theorem R_list2_preserves_sym_A {M : ℕ} (As Bs : List (Fin M))
    (hndA : As.Nodup) (hAB : ∀ a ∈ As, a ∉ Bs) (u : ℂ) (ψ : Qubits M → ℂ) (hψ : IsSymOn M As ψ) :
    IsSymOn M As (R_list2 M As Bs u *ᵥ ψ) := by
  induction Bs generalizing u ψ with
  | nil => simpa [R_list2] using hψ
  | cons b Bs ih =>
    have hbA : b ∉ As := fun h => hAB b h (by simp)
    have hAB' : ∀ a ∈ As, a ∉ Bs := fun a ha hmem => hAB a ha (List.mem_cons_of_mem b hmem)
    simp only [R_list2, ← mulVec_mulVec]
    exact ih hAB' (u - 1) (R_list1 M As b u *ᵥ ψ) (R_list1_preserves_sym As b hndA hbA u ψ hψ)

/-- **`R_list2` preserves `IsSymOn M Bs`** (by adjacent `R_list1_ybe` at `t - s = 1`)! -/
theorem R_list2_preserves_sym_B {M : ℕ} (As Bs : List (Fin M))
    (hndA : As.Nodup) (hndB : Bs.Nodup) (hAB : ∀ a ∈ As, a ∉ Bs) (u : ℂ)
    (ψ : Qubits M → ℂ) (hψ : IsSymOn M Bs ψ) :
    IsSymOn M Bs (R_list2 M As Bs u *ᵥ ψ) := by
  -- Helper: R_list2 splits at Bs = L₁ ++ L₂
  have hR2_append : ∀ (L₁ L₂ : List (Fin M)) (v : ℂ),
      R_list2 M As (L₁ ++ L₂) v = R_list2 M As L₂ (v - (L₁.length : ℂ)) * R_list2 M As L₁ v := by
    intro L₁
    induction L₁ with
    | nil => intro L₂ v; simp [R_list2]
    | cons b L₁ ih =>
      intro L₂ v
      simp only [List.cons_append, R_list2, List.length_cons, Nat.cast_succ]
      rw [ih L₂ (v - 1), Matrix.mul_assoc]
      congr 2; ring
  -- Adjacent-pair preservation for R_list1 As b' (v - 1) * R_list1 As b v:
  have hadj_B : ∀ (b b' : Fin M) (hbb' : b ≠ b') (hbA : b ∉ As) (hb'A : b' ∉ As) (v : ℂ)
      (φ : Qubits M → ℂ), swapPair M b b' *ᵥ φ = φ →
      swapPair M b b' *ᵥ ((R_list1 M As b' (v - 1) * R_list1 M As b v) *ᵥ φ) =
        (R_list1 M As b' (v - 1) * R_list1 M As b v) *ᵥ φ := by
    intro b b' hbb' hbA hb'A v φ hφ
    have hybe := R_list1_ybe As b' b hndA hbb'.symm hb'A hbA (v - 1) v
    have h1 : v - (v - 1) = 1 := by ring
    rw [h1] at hybe
    have hPeq : swapPair M b' b = swapPair M b b' := by
      ext x y; simp only [swapPair, Matrix.of_apply]
      have hb : swapBits b' b x = swapBits b b' x := by
        ext k; simp only [swapBits]; by_cases h1 : k = b <;> by_cases h2 : k = b' <;> simp_all
      rw [hb]
    have hReq : Rpair M b' b 1 = 1 + swapPair M b b' := by simp [Rpair, hPeq]
    have hkill : (1 - swapPair M b b') * (1 + swapPair M b b') = 0 := by
      simp only [sub_mul, mul_add, one_mul, mul_one, swapPair_sq]; abel
    have hRφ : (1 + swapPair M b b') *ᵥ φ = (2 : ℂ) • φ := by
      rw [add_mulVec, one_mulVec, hφ, two_smul]
    have hzero : (1 - swapPair M b b') *ᵥ
        ((R_list1 M As b' (v - 1) * R_list1 M As b v) *ᵥ ((2 : ℂ) • φ)) = 0 := by
      rw [← hRφ, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (1 - swapPair M b b'), ← hReq,
        hybe, ← Matrix.mul_assoc (1 - swapPair M b b'), ← Matrix.mul_assoc (1 - swapPair M b b'),
        hReq, hkill, zero_mul, zero_mul, zero_mulVec]
    rw [mulVec_smul, mulVec_smul] at hzero
    have hsub0 : (1 - swapPair M b b') *ᵥ ((R_list1 M As b' (v - 1) * R_list1 M As b v) *ᵥ φ) = 0 :=
      (smul_eq_zero.mp hzero).resolve_left (by norm_num)
    rw [sub_mulVec, one_mulVec] at hsub0
    exact (sub_eq_zero.mp hsub0).symm
  apply isSymOn_of_adj Bs hndB
  intro i hi
  let b := Bs[i]'(by omega)
  let b' := Bs[i + 1]'hi
  let L₁ := Bs.take i
  let L₂ := Bs.drop (i + 2)
  have hsplit : Bs = L₁ ++ (b :: b' :: L₂) := by
    have h1 : Bs = Bs.take i ++ Bs.drop i := (List.take_append_drop i Bs).symm
    have h2 : Bs.drop i = b :: Bs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
    have h3 : Bs.drop (i + 1) = b' :: Bs.drop (i + 2) := List.drop_eq_getElem_cons hi
    rw [h2, h3] at h1; exact h1
  have hbb' : b ≠ b' := by
    intro heq; have h := (List.Nodup.getElem_inj_iff hndB).mp heq; omega
  have hbA : b ∉ As := fun h => hAB b h (List.getElem_mem _)
  have hb'A : b' ∉ As := fun h => hAB b' h (List.getElem_mem _)
  have hbL1 : b ∉ L₁ := by
    rw [hsplit, List.nodup_append] at hndB
    intro hmem; exact hndB.2.2 b hmem b (by simp) rfl
  have hb'L1 : b' ∉ L₁ := by
    rw [hsplit, List.nodup_append] at hndB
    intro hmem; exact hndB.2.2 b' hmem b' (by simp) rfl
  have hbL2 : b ∉ L₂ := by
    rw [hsplit, List.nodup_append] at hndB
    rcases List.nodup_cons.mp hndB.2.1 with ⟨hb_rest, _⟩
    exact fun hmem => hb_rest (List.mem_cons_of_mem b' hmem)
  have hb'L2 : b' ∉ L₂ := by
    rw [hsplit, List.nodup_append] at hndB
    rcases List.nodup_cons.mp hndB.2.1 with ⟨_, hnd2⟩
    exact (List.nodup_cons.mp hnd2).1
  have hcommL1 : swapPair M b b' * R_list2 M As L₁ u = R_list2 M As L₁ u * swapPair M b b' := by
    have h := R_list2_comm_Rpair As L₁ b b' hbA hb'A hbL1 hb'L1 u 0
    simp only [Rpair, zero_smul, zero_add] at h
    exact h.symm
  have hcommL2 : swapPair M b b' * R_list2 M As L₂ (u - (L₁.length : ℂ) - 2) =
      R_list2 M As L₂ (u - (L₁.length : ℂ) - 2) * swapPair M b b' := by
    have h := R_list2_comm_Rpair As L₂ b b' hbA hb'A hbL2 hb'L2 (u - (L₁.length : ℂ) - 2) 0
    simp only [Rpair, zero_smul, zero_add] at h
    exact h.symm
  have hRsplit : R_list2 M As Bs u =
      R_list2 M As L₂ (u - (L₁.length : ℂ) - 2) *
        (R_list1 M As b' (u - (L₁.length : ℂ) - 1) * R_list1 M As b (u - (L₁.length : ℂ))) *
        R_list2 M As L₁ u := by
    conv_lhs => rw [hsplit]
    rw [hR2_append]
    simp only [R_list2, Matrix.mul_assoc]
    congr 2; ring
  have hψ1 : swapPair M b b' *ᵥ (R_list2 M As L₁ u *ᵥ ψ) = R_list2 M As L₁ u *ᵥ ψ := by
    rw [mulVec_mulVec, hcommL1, ← mulVec_mulVec, hψ b (List.getElem_mem _) b' (List.getElem_mem _)]
  change swapPair M b b' *ᵥ _ = _
  rw [hRsplit, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, hcommL2,
    ← mulVec_mulVec]
  congr 1
  exact hadj_B b b' hbb' hbA hb'A (u - (L₁.length : ℂ)) _ hψ1


/-! ## 4. Isometry `symIso : V_S ↪ (ℂ²)^{\otimes n}` and Braided YBE on `V_S^{\otimes 3}` -/

/-- Hamming weight (number of `1`s) of a bitstring `x : Qubits n`. -/
def popcount {n : ℕ} (x : Qubits n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = 1).card

lemma popcount_le {n : ℕ} (x : Qubits n) : popcount x ≤ n := by
  simpa [popcount] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i = 1)

lemma popcount_swapBits {M : ℕ} (a b : Fin M) (x : Qubits M) :
    popcount (swapBits a b x) = popcount x := by
  unfold popcount
  let f : Fin M → Fin M := fun i => if i = a then b else if i = b then a else i
  have hf_invol : ∀ i, f (f i) = i := by
    intro i; dsimp only [f]
    by_cases h1 : i = a
    · subst h1
      by_cases h2 : i = b
      · subst h2; simp
      · simp [h2, Ne.symm h2]
    · by_cases h2 : i = b
      · subst h2; simp [h1, Ne.symm h1]
      · simp [h1, h2]
  have hval : ∀ i, swapBits a b x i = x (f i) := by
    intro i; dsimp only [swapBits, f]; split_ifs <;> rfl
  apply Finset.card_bij (fun i _ => f i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rwa [hval] at hi
  · intro i1 _ i2 _ heq
    have := congrArg f heq; rwa [hf_invol, hf_invol] at this
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨f j, ?_, hf_invol j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval, hf_invol, hj]

/-- Number of bitstrings in `Qubits n` with Hamming weight `a` equals `Nat.choose n a`. -/
lemma card_popcount_eq (n a : ℕ) :
    (Finset.univ.filter fun x : Qubits n => popcount x = a).card = Nat.choose n a := by
  have hbij : (Finset.univ.filter fun x : Qubits n => popcount x = a).card =
      ((Finset.univ : Finset (Fin n)).powersetCard a).card := by
    apply Finset.card_bij (fun x _ => Finset.univ.filter fun i : Fin n => x i = 1)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hx⟩
    · intro x1 _ x2 _ heq
      ext i
      have hiff : x1 i = 1 ↔ x2 i = 1 := by
        have h1 : i ∈ Finset.univ.filter (fun j : Fin n => x1 j = 1) ↔
            i ∈ Finset.univ.filter (fun j : Fin n => x2 j = 1) := by rw [heq]
        simpa using h1
      have hf : ∀ y : Fin 2, y = 0 ∨ y = 1 := fun y => by fin_cases y <;> simp
      rcases hf (x1 i) with h1 | h1 <;> rcases hf (x2 i) with h2 | h2
      · rw [h1, h2]
      · exfalso; have := hiff.mpr h2; rw [h1] at this; exact absurd this (by decide)
      · exfalso; have := hiff.mp h1; rw [h2] at this; exact absurd this (by decide)
      · rw [h1, h2]
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨fun i => if i ∈ S then 1 else 0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hfilt : (Finset.univ.filter fun i : Fin n => (if i ∈ S then (1 : Fin 2) else 0) = 1) = S := by
          ext i; by_cases hi : i ∈ S <;> simp [hi]
        show (Finset.univ.filter fun i : Fin n => (if i ∈ S then (1 : Fin 2) else 0) = 1).card = a
        rw [hfilt]; exact hS.2
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Any two bitstrings in `Qubits n` with the same `popcount` have equal values under any
symmetric function `ψ` (`IsSymOn n (List.finRange n) ψ`). -/
lemma sym_eq_of_popcount_eq {n : ℕ} (ψ : Qubits n → ℂ)
    (hψ : IsSymOn n (List.finRange n) ψ) (x y : Qubits n) (hpop : popcount x = popcount y) :
    ψ x = ψ y := by
  -- Induction on Hamming distance d(x, y) = card {i | x i ≠ y i}
  have hstep : ∀ (d : ℕ) (x y : Qubits n),
      (Finset.univ.filter fun i : Fin n => x i ≠ y i).card ≤ d →
      popcount x = popcount y → ψ x = ψ y := by
    intro d
    induction d with
    | zero =>
      intro x y hd _
      have heq : x = y := by
        funext i; by_contra hne
        have hmem : i ∈ Finset.univ.filter (fun j : Fin n => x j ≠ y j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have hpos : 0 < (Finset.univ.filter fun j : Fin n => x j ≠ y j).card := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      rw [heq]
    | succ d ih =>
      intro x y hd hp
      by_cases heq : x = y
      · rw [heq]
      · -- Since x ≠ y and popcount x = popcount y, there exist a with x a = 1, y a = 0
        -- and b with x b = 0, y b = 1!
        have hex1 : ∃ a : Fin n, x a = 1 ∧ y a = 0 := by
          by_contra hno; push_neg at hno
          have hsub : (Finset.univ.filter fun i : Fin n => x i = 1) ⊆
              (Finset.univ.filter fun i : Fin n => y i = 1) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            have hy0 := hno i hi
            have hf : y i = 0 ∨ y i = 1 := by generalize y i = z; fin_cases z <;> simp
            exact hf.resolve_left hy0
          have hfilt_eq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hp.symm)
          apply heq; ext i
          have hiff : x i = 1 ↔ y i = 1 := by
            have := Finset.ext_iff.mp hfilt_eq i; simpa using this
          have hx : x i = 0 ∨ x i = 1 := by generalize x i = z; fin_cases z <;> simp
          have hy : y i = 0 ∨ y i = 1 := by generalize y i = z; fin_cases z <;> simp
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2
          · rw [h1, h2]
          · exfalso; have := hiff.mpr h2; rw [h1] at this; exact absurd this (by decide)
          · exfalso; have := hiff.mp h1; rw [h2] at this; exact absurd this (by decide)
          · rw [h1, h2]
        have hex2 : ∃ b : Fin n, x b = 0 ∧ y b = 1 := by
          by_contra hno; push_neg at hno
          have hsub : (Finset.univ.filter fun i : Fin n => y i = 1) ⊆
              (Finset.univ.filter fun i : Fin n => x i = 1) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            have hx : x i = 0 ∨ x i = 1 := by generalize x i = z; fin_cases z <;> simp
            exact hx.resolve_left (fun h0 => absurd hi (hno i h0))
          have hfilt_eq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hp)
          apply heq; ext i
          have hiff : y i = 1 ↔ x i = 1 := by
            have := Finset.ext_iff.mp hfilt_eq i; simpa using this
          have hx : x i = 0 ∨ x i = 1 := by generalize x i = z; fin_cases z <;> simp
          have hy : y i = 0 ∨ y i = 1 := by generalize y i = z; fin_cases z <;> simp
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2
          · rw [h1, h2]
          · exfalso; have := hiff.mp h2; rw [h1] at this; exact absurd this (by decide)
          · exfalso; have := hiff.mpr h1; rw [h2] at this; exact absurd this (by decide)
          · rw [h1, h2]
        rcases hex1 with ⟨a, hxa, hya⟩
        rcases hex2 with ⟨b, hxb, hyb⟩
        have hab : a ≠ b := by intro h; subst h; rw [hxa] at hxb; exact absurd hxb (by decide)
        let x' := swapBits a b x
        have hψ_eq : ψ x = ψ x' := by
          have h := congrFun (hψ a (List.mem_finRange a) b (List.mem_finRange b)) x
          have hmul : (swapPair n a b *ᵥ ψ) x = ψ x' := by
            simp only [mulVec, dotProduct, swapPair, Matrix.of_apply]
            rw [Finset.sum_eq_single x']
            · simp [x']
            · intro z _ hz; simp [x', hz]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hmul] at h; exact h.symm
        have hlt : (Finset.univ.filter fun i : Fin n => x' i ≠ y i).card <
            (Finset.univ.filter fun i : Fin n => x i ≠ y i).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, x', swapBits] at hi ⊢
            have hab : a ≠ b := fun h => by rw [h] at hxa; rw [hxa] at hxb; exact absurd hxb (by decide)
            by_cases h1 : i = a
            · subst h1; exfalso; exact hi (by simp [hxb, hya])
            · by_cases h2 : i = b
              · subst h2; exfalso; exact hi (by simp [hab.symm, hxa, hyb])
              · simpa [h1, h2] using hi
          · intro heq_s
            have ha_in : a ∈ Finset.univ.filter (fun i : Fin n => x i ≠ y i) := by
              simp [hxa, hya]
            rw [← heq_s] at ha_in
            simp [x', swapBits, hxb, hya] at ha_in
        rw [hψ_eq]
        exact ih x' y (by omega) (by rw [popcount_swapBits, hp])
  exact hstep _ x y le_rfl hpop

/-- Isometry `symIso n : V_S ↪ (ℂ²)^{\otimes n}` mapping `|a⟩` to the normalized Dicke state
`(C(n, a))^{-1/2} ∑_{|x| = a} |x⟩`. -/
def symIso (n : ℕ) : Matrix (Qubits n) (Fin (n + 1)) ℂ :=
  Matrix.of fun x a =>
    if popcount x = a.val then ((1 / Real.sqrt (Nat.choose n a.val : ℝ) : ℝ) : ℂ) else 0

lemma symIso_orth (n : ℕ) : (symIso n)ᴴ * symIso n = 1 := by
  ext a b
  simp only [mul_apply, conjTranspose_apply, symIso, Matrix.of_apply, one_apply]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    have hpos : 0 < (Nat.choose n a.val : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp a.isLt))
    have hfilt :
        (∑ x : Qubits n,
          star (if popcount x = a.val then ((1 / Real.sqrt (Nat.choose n a.val : ℝ) : ℝ) : ℂ) else 0) *
          (if popcount x = a.val then ((1 / Real.sqrt (Nat.choose n a.val : ℝ) : ℝ) : ℂ) else 0)) =
        ∑ x ∈ Finset.univ.filter (fun x : Qubits n => popcount x = a.val),
          ((1 / (Nat.choose n a.val : ℝ) : ℝ) : ℂ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro x _
      by_cases hx : popcount x = a.val
      · simp only [hx, ↓reduceIte]
        simp only [Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul]
        congr 1
        rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hpos)]
      · simp [hx]
    rw [hfilt, Finset.sum_const, card_popcount_eq, nsmul_eq_mul]
    have hne : (Nat.choose n a.val : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
    push_cast; field_simp [hne]
  · rw [if_neg hab]
    apply Finset.sum_eq_zero; intro x _
    by_cases h1 : popcount x = a.val
    · have h2 : popcount x ≠ b.val := fun h => hab (Fin.ext (by omega))
      simp [h2]
    · simp [h1]

/-- For any symmetric vector `ψ` on `Qubits n`, `(symIso n * (symIso n)ᴴ) *ᵥ ψ = ψ`. -/
lemma symIso_proj_fixes_sym (n : ℕ) (ψ : Qubits n → ℂ) (hψ : IsSymOn n (List.finRange n) ψ) :
    (symIso n * (symIso n)ᴴ) *ᵥ ψ = ψ := by
  ext x
  let a : Fin (n + 1) := ⟨popcount x, Nat.lt_succ_of_le (popcount_le x)⟩
  have hpos : 0 < (Nat.choose n a.val : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp a.isLt))
  rw [← mulVec_mulVec]
  simp only [mulVec, dotProduct, symIso, conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · have ha_eq : popcount x = a.val := rfl
    rw [if_pos ha_eq]
    have hstar : ∀ y : Qubits n,
        star (if popcount y = a.val then ((1 / Real.sqrt (Nat.choose n a.val : ℝ) : ℝ) : ℂ) else 0) =
        if popcount y = a.val then ((1 / Real.sqrt (Nat.choose n a.val : ℝ) : ℝ) : ℂ) else 0 := by
      intro y; split_ifs <;> simp
    simp_rw [hstar]
    have hinner :
        (∑ y : Qubits n,
          (if popcount y = a.val then ((1 / Real.sqrt (Nat.choose n a.val : ℝ) : ℝ) : ℂ) else 0) * ψ y) =
        ((Nat.choose n a.val : ℝ) : ℂ) * ((1 / Real.sqrt (Nat.choose n a.val : ℝ) : ℝ) : ℂ) * ψ x := by
      have hfilt :
          (∑ y : Qubits n,
            (if popcount y = a.val then ((1 / Real.sqrt (Nat.choose n a.val : ℝ) : ℝ) : ℂ) else 0) * ψ y) =
          ∑ y ∈ Finset.univ.filter (fun y : Qubits n => popcount y = a.val),
            ((1 / Real.sqrt (Nat.choose n a.val : ℝ) : ℝ) : ℂ) * ψ x := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro y _
        by_cases hy : popcount y = a.val
        · rw [if_pos hy, if_pos hy, sym_eq_of_popcount_eq ψ hψ y x hy]
        · simp [hy]
      rw [hfilt, Finset.sum_const, card_popcount_eq, nsmul_eq_mul, mul_assoc]
      simp
    rw [hinner]
    have hsq : ((1 / Real.sqrt (Nat.choose n a.val : ℝ) : ℝ) : ℂ) *
        ((1 / Real.sqrt (Nat.choose n a.val : ℝ) : ℝ) : ℂ) =
        ((1 / (Nat.choose n a.val : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hpos)]
    have hne : ((Nat.choose n a.val : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
    calc ((1 / Real.sqrt (Nat.choose n a.val : ℝ) : ℝ) : ℂ) *
          (((Nat.choose n a.val : ℝ) : ℂ) * ((1 / Real.sqrt (Nat.choose n a.val : ℝ) : ℝ) : ℂ) * ψ x)
        = ((Nat.choose n a.val : ℝ) : ℂ) *
          (((1 / Real.sqrt (Nat.choose n a.val : ℝ) : ℝ) : ℂ) *
           ((1 / Real.sqrt (Nat.choose n a.val : ℝ) : ℝ) : ℂ)) * ψ x := by ring
      _ = ((Nat.choose n a.val : ℝ) : ℂ) * ((1 / (Nat.choose n a.val : ℝ) : ℝ) : ℂ) * ψ x := by rw [hsq]
      _ = ψ x := by
        have hne' : ((Nat.choose n a.val : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
        push_cast; field_simp [hne']
  · intro b _ hb
    have hne : popcount x ≠ b.val := fun h => hb (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h


/-! ## 5. Restriction to `V_S^{\otimes 2}` and `V_S^{\otimes 3}` & Exact Braided YBE on `V_S^{\otimes 3}` -/

/-- Split `Qubits (2 * n)` into left `n` qubits and right `n` qubits. -/
def split2 {n : ℕ} (x : Qubits (2 * n)) : Qubits n × Qubits n :=
  (fun i => x ⟨i.val, by omega⟩, fun i => x ⟨n + i.val, by omega⟩)

/-- Split `Qubits (3 * n)` into three `n`-qubit blocks. -/
def split3 {n : ℕ} (x : Qubits (3 * n)) : Qubits n × Qubits n × Qubits n :=
  (fun i => x ⟨i.val, by omega⟩,
   fun i => x ⟨n + i.val, by omega⟩,
   fun i => x ⟨2 * n + i.val, by omega⟩)

def equivQubits2 (n : ℕ) : Qubits (2 * n) ≃ Qubits n × Qubits n where
  toFun := split2
  invFun p i := if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n, by omega⟩
  left_inv x := by
    funext i; by_cases h : i.val < n
    · simp [split2, h]
    · simp only [split2, h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    apply Prod.ext
    · funext i; simp [split2]
    · funext i; simp only [split2]; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)

def equivQubits3 (n : ℕ) : Qubits (3 * n) ≃ Qubits n × Qubits n × Qubits n where
  toFun := split3
  invFun p i :=
    if h1 : i.val < n then p.1 ⟨i.val, h1⟩
    else if h2 : i.val < 2 * n then p.2.1 ⟨i.val - n, by omega⟩
    else p.2.2 ⟨i.val - 2 * n, by omega⟩
  left_inv x := by
    funext i; by_cases h1 : i.val < n
    · simp [split3, h1]
    · by_cases h2 : i.val < 2 * n
      · simp only [split3, h1, h2, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
      · simp only [split3, h1, h2, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
  right_inv p := by
    rcases p with ⟨p1, p2, p3⟩
    apply Prod.ext
    · funext i; simp [split3]
    · apply Prod.ext
      · funext i; simp only [split3]; rw [dif_neg (by omega), dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
      · funext i; simp only [split3]; rw [dif_neg (by omega), dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)

/-- Two-site isometry `symIso2 n : V_S ⊗ V_S ↪ (ℂ²)^{\otimes 2n}`. -/
def symIso2 (n : ℕ) : Matrix (Qubits (2 * n)) (Site2 n) ℂ :=
  Matrix.of fun x p => symIso n (split2 x).1 p.1 * symIso n (split2 x).2 p.2

/-- Three-site isometry `symIso3 n : V_S^{\otimes 3} ↪ (ℂ²)^{\otimes 3n}`. -/
def symIso3 (n : ℕ) : Matrix (Qubits (3 * n)) (Site3 n) ℂ :=
  Matrix.of fun x p =>
    symIso n (split3 x).1 p.1 * symIso n (split3 x).2.1 p.2.1 * symIso n (split3 x).2.2 p.2.2

lemma symIso2_orth (n : ℕ) : (symIso2 n)ᴴ * symIso2 n = 1 := by
  ext p q
  simp only [mul_apply, conjTranspose_apply, symIso2, Matrix.of_apply, one_apply]
  rw [← (equivQubits2 n).symm.sum_comp]
  have heq : ∀ y : Qubits n × Qubits n, split2 ((equivQubits2 n).symm y) = y :=
    fun y => (equivQubits2 n).apply_symm_apply y
  simp_rw [heq, Fintype.sum_prod_type]
  have hfact :
      (∑ x1 : Qubits n, ∑ x2 : Qubits n,
        star (symIso n x1 p.1 * symIso n x2 p.2) * (symIso n x1 q.1 * symIso n x2 q.2)) =
      (∑ x1 : Qubits n, star (symIso n x1 p.1) * symIso n x1 q.1) *
      (∑ x2 : Qubits n, star (symIso n x2 p.2) * symIso n x2 q.2) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro x1 _
    apply Finset.sum_congr rfl; intro x2 _
    simp only [star_mul']; ring
  rw [hfact]
  have h1 := congrFun (congrFun (symIso_orth n) p.1) q.1
  have h2 := congrFun (congrFun (symIso_orth n) p.2) q.2
  simp only [mul_apply, conjTranspose_apply, one_apply] at h1 h2
  rw [h1, h2]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [if_neg hpq]
    by_cases h1' : p.1 = q.1
    · have h2' : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1' h)
      simp [h2']
    · simp [h1']

lemma symIso3_orth (n : ℕ) : (symIso3 n)ᴴ * symIso3 n = 1 := by
  ext p q
  simp only [mul_apply, conjTranspose_apply, symIso3, Matrix.of_apply, one_apply]
  rw [← (equivQubits3 n).symm.sum_comp]
  have heq : ∀ y : Qubits n × Qubits n × Qubits n, split3 ((equivQubits3 n).symm y) = y :=
    fun y => (equivQubits3 n).apply_symm_apply y
  simp_rw [heq, Fintype.sum_prod_type]
  have hfact :
      (∑ x1 : Qubits n, ∑ x2 : Qubits n, ∑ x3 : Qubits n,
        star (symIso n x1 p.1 * symIso n x2 p.2.1 * symIso n x3 p.2.2) *
        (symIso n x1 q.1 * symIso n x2 q.2.1 * symIso n x3 q.2.2)) =
      (∑ x1 : Qubits n, star (symIso n x1 p.1) * symIso n x1 q.1) *
      (∑ x2 : Qubits n, star (symIso n x2 p.2.1) * symIso n x2 q.2.1) *
      (∑ x3 : Qubits n, star (symIso n x3 p.2.2) * symIso n x3 q.2.2) := by
    calc (∑ x1 : Qubits n, ∑ x2 : Qubits n, ∑ x3 : Qubits n,
            star (symIso n x1 p.1 * symIso n x2 p.2.1 * symIso n x3 p.2.2) *
            (symIso n x1 q.1 * symIso n x2 q.2.1 * symIso n x3 q.2.2))
        = ∑ x1 : Qubits n, (star (symIso n x1 p.1) * symIso n x1 q.1) *
            (∑ x2 : Qubits n, (star (symIso n x2 p.2.1) * symIso n x2 q.2.1) *
              (∑ x3 : Qubits n, star (symIso n x3 p.2.2) * symIso n x3 q.2.2)) := by
            simp_rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x1 _
            apply Finset.sum_congr rfl; intro x2 _
            apply Finset.sum_congr rfl; intro x3 _
            simp only [star_mul']; ring
      _ = _ := by
            simp only [← Finset.sum_mul]; ring
  rw [hfact]
  have h1 := congrFun (congrFun (symIso_orth n) p.1) q.1
  have h2 := congrFun (congrFun (symIso_orth n) p.2.1) q.2.1
  have h3 := congrFun (congrFun (symIso_orth n) p.2.2) q.2.2
  simp only [mul_apply, conjTranspose_apply, one_apply] at h1 h2 h3
  rw [h1, h2, h3]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [if_neg hpq]
    by_cases h1' : p.1 = q.1
    · by_cases h2' : p.2.1 = q.2.1
      · have h3' : p.2.2 ≠ q.2.2 := fun h => hpq (Prod.ext h1' (Prod.ext h2' h))
        simp [h3']
      · simp [h2']
    · simp [h1']

/-- Qubit index lists for blocks A, B, C in `3 * n` qubits (each reversed `[n-1, …, 0]` to match
the KRS fusion shift convention). -/
def blockList (M offset n : ℕ) (h : offset + n ≤ M) : List (Fin M) :=
  ((List.finRange n).reverse).map fun i => ⟨offset + i.val, by omega⟩

lemma blockList_nodup (M offset n : ℕ) (h : offset + n ≤ M) : (blockList M offset n h).Nodup := by
  unfold blockList
  apply List.Nodup.map
  · intro i j hij; ext; have := congrArg Fin.val hij; dsimp at this; omega
  · exact List.nodup_reverse.mpr (List.nodup_finRange n)

lemma mem_blockList_iff {M offset n : ℕ} (h : offset + n ≤ M) (x : Fin M) :
    x ∈ blockList M offset n h ↔ offset ≤ x.val ∧ x.val < offset + n := by
  unfold blockList
  simp only [List.mem_map, List.mem_reverse, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩; dsimp; omega
  · rintro ⟨h1, h2⟩; exact ⟨⟨x.val - offset, by omega⟩, by ext; dsimp; omega⟩

/-- Physical spin-`S` rational XXX `R`-matrix on `V_S ⊗ V_S` obtained by KRS fusion. -/
def R_phys (n : ℕ) (u : ℂ) : Matrix (Site2 n) (Site2 n) ℂ :=
  (symIso2 n)ᴴ *
    R_list2 (2 * n) (blockList (2 * n) 0 n (by omega)) (blockList (2 * n) n n (by omega)) u *
    symIso2 n

/-- Physical spin-`S` braided rational XXX `R`-matrix `Ř(u) = ℙ * R_phys(u)` on `V_S ⊗ V_S`. -/
def R_braid (n : ℕ) (u : ℂ) : Matrix (Site2 n) (Site2 n) ℂ :=
  swapOp n * R_phys n u


/-- Three-site embedding `embed13` acting on sites 1 and 3 of `V_S^{\otimes 3}`. -/
def embed13 (n : ℕ) (H : Matrix (Site2 n) (Site2 n) ℂ) : Matrix (Site3 n) (Site3 n) ℂ :=
  Matrix.of fun p q => if p.2.1 = q.2.1 then H (p.1, p.2.2) (q.1, q.2.2) else 0

lemma embed13_eq_conj (n : ℕ) (H : Matrix (Site2 n) (Site2 n) ℂ) :
    embed13 n H = embed23 n (swapOp n) * embed12 n H * embed23 n (swapOp n) := by
  ext p q
  rw [mul_embed23_swap, embed23_swap_mul]
  simp [embed13, embed12]

lemma embed13_eq_conj' (n : ℕ) (H : Matrix (Site2 n) (Site2 n) ℂ) :
    embed13 n H = embed12 n (swapOp n) * embed23 n H * embed12 n (swapOp n) := by
  ext p q
  rw [mul_embed12_swap, embed12_swap_mul]
  simp [embed13, embed23]

/-- From non-braided YBE on `V_S^{\otimes 3}` for `R_phys`, the braided `R_braid = ℙ * R_phys`
satisfies the **braided Yang–Baxter equation** on `V_S^{\otimes 3}`! -/
theorem braided_ybe_of_ybe (n : ℕ) (R : ℂ → Matrix (Site2 n) (Site2 n) ℂ)
    (hybe : ∀ u v : ℂ,
      embed12 n (R (u - v)) * embed13 n (R u) * embed23 n (R v) =
        embed23 n (R v) * embed13 n (R u) * embed12 n (R (u - v))) (u v : ℂ) :
    embed12 n (swapOp n * R (u - v)) * embed23 n (swapOp n * R u) * embed12 n (swapOp n * R v) =
      embed23 n (swapOp n * R v) * embed12 n (swapOp n * R u) * embed23 n (swapOp n * R (u - v)) := by
  set P12 := embed12 n (swapOp n)
  set P23 := embed23 n (swapOp n)
  have hP12_sq : P12 * P12 = 1 := by rw [← embed12_mul, swapOp_sq, embed12_one]
  have hP23_sq : P23 * P23 = 1 := by rw [← embed23_mul, swapOp_sq, embed23_one]
  have hbraid : P12 * P23 * P12 = P23 * P12 * P23 := swapOp_braid n
  have h12_23 : ∀ z, embed12 n (R z) * P23 = P23 * embed13 n (R z) := fun z => by
    rw [embed13_eq_conj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP23_sq, Matrix.one_mul]
  have h23_12 : ∀ z, embed23 n (R z) * P12 = P12 * embed13 n (R z) := fun z => by
    rw [embed13_eq_conj', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP12_sq, Matrix.one_mul]
  have h13_12 : ∀ z, embed13 n (R z) * P12 = P12 * embed23 n (R z) := fun z => by
    rw [embed13_eq_conj', Matrix.mul_assoc, hP12_sq, Matrix.mul_one]
  have h13_23 : ∀ z, embed13 n (R z) * P23 = P23 * embed12 n (R z) := fun z => by
    rw [embed13_eq_conj, Matrix.mul_assoc, hP23_sq, Matrix.mul_one]
  have hLHS :
      embed12 n (swapOp n * R (u - v)) * embed23 n (swapOp n * R u) * embed12 n (swapOp n * R v) =
      (P12 * P23 * P12) * (embed23 n (R (u - v)) * embed13 n (R u) * embed12 n (R v)) := by
    rw [embed12_mul, embed23_mul, embed12_mul]
    calc (P12 * embed12 n (R (u - v))) * (P23 * embed23 n (R u)) * (P12 * embed12 n (R v))
        = P12 * (embed12 n (R (u - v)) * P23) * (embed23 n (R u) * P12) * embed12 n (R v) := by
            simp only [Matrix.mul_assoc]
      _ = P12 * P23 * (embed13 n (R (u - v)) * P12) * embed13 n (R u) * embed12 n (R v) := by
            rw [h12_23, h23_12]; simp only [Matrix.mul_assoc]
      _ = (P12 * P23 * P12) * (embed23 n (R (u - v)) * embed13 n (R u) * embed12 n (R v)) := by
            rw [h13_12]; simp only [Matrix.mul_assoc]
  have hRHS :
      embed23 n (swapOp n * R v) * embed12 n (swapOp n * R u) * embed23 n (swapOp n * R (u - v)) =
      (P23 * P12 * P23) * (embed12 n (R v) * embed13 n (R u) * embed23 n (R (u - v))) := by
    rw [embed23_mul, embed12_mul, embed23_mul]
    calc (P23 * embed23 n (R v)) * (P12 * embed12 n (R u)) * (P23 * embed23 n (R (u - v)))
        = P23 * (embed23 n (R v) * P12) * (embed12 n (R u) * P23) * embed23 n (R (u - v)) := by
            simp only [Matrix.mul_assoc]
      _ = P23 * P12 * (embed13 n (R v) * P23) * embed13 n (R u) * embed23 n (R (u - v)) := by
            rw [h23_12, h12_23]; simp only [Matrix.mul_assoc]
      _ = (P23 * P12 * P23) * (embed12 n (R v) * embed13 n (R u) * embed23 n (R (u - v))) := by
            rw [h13_23]; simp only [Matrix.mul_assoc]
  rw [hLHS, hRHS, hbraid]
  have hmid := hybe u (u - v)
  rw [show u - (u - v) = v by ring] at hmid
  rw [hmid]

/-! ## 6. Lifting `R_list2_ybe` to `R_phys_ybe` and `R_braid_ybe` on `V_S^{\otimes 3}` -/

/-- Any vector on `Qubits (3 * n)` symmetric on all 3 blocks is fixed by `symIso3 n * (symIso3 n)ᴴ`. -/
lemma symIso3_proj_fixes (n : ℕ) (ψ : Qubits (3 * n) → ℂ)
    (hA : IsSymOn (3 * n) (blockList (3 * n) 0 n (by omega)) ψ)
    (hB : IsSymOn (3 * n) (blockList (3 * n) n n (by omega)) ψ)
    (hC : IsSymOn (3 * n) (blockList (3 * n) (2 * n) n (by omega)) ψ) :
    (symIso3 n * (symIso3 n)ᴴ) *ᵥ ψ = ψ := by
  ext x
  -- Factor the 3-block projection into 3 consecutive 1-block projections!
  have hblkA : ∀ (y2 y3 : Qubits n),
      IsSymOn n (List.finRange n) (fun y1 => ψ ((equivQubits3 n).symm (y1, y2, y3))) := by
    intro y2 y3 a _ a' _
    ext y1
    let a3 : Fin (3 * n) := ⟨a.val, by omega⟩
    let a3' : Fin (3 * n) := ⟨a'.val, by omega⟩
    have hmemA : a3 ∈ blockList (3 * n) 0 n (by omega) := (mem_blockList_iff _ a3).mpr ⟨by dsimp [a3]; omega, by dsimp [a3]; omega⟩
    have hmemA' : a3' ∈ blockList (3 * n) 0 n (by omega) := (mem_blockList_iff _ a3').mpr ⟨by dsimp [a3']; omega, by dsimp [a3']; omega⟩
    have h := congrFun (hA a3 hmemA a3' hmemA') ((equivQubits3 n).symm (y1, y2, y3))
    have hmul : (swapPair (3 * n) a3 a3' *ᵥ ψ) ((equivQubits3 n).symm (y1, y2, y3)) =
        ψ (swapBits a3 a3' ((equivQubits3 n).symm (y1, y2, y3))) := by
      simp only [mulVec, dotProduct, swapPair, Matrix.of_apply]
      rw [Finset.sum_eq_single (swapBits a3 a3' ((equivQubits3 n).symm (y1, y2, y3)))]
      · simp
      · intro z _ hz; simp [hz]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hmul1 : (swapPair n a a' *ᵥ fun y1 => ψ ((equivQubits3 n).symm (y1, y2, y3))) y1 =
        ψ ((equivQubits3 n).symm (swapBits a a' y1, y2, y3)) := by
      simp only [mulVec, dotProduct, swapPair, Matrix.of_apply]
      rw [Finset.sum_eq_single (swapBits a a' y1)]
      · simp
      · intro z _ hz; simp [hz]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hsw : swapBits a3 a3' ((equivQubits3 n).symm (y1, y2, y3)) =
        (equivQubits3 n).symm (swapBits a a' y1, y2, y3) := by
      ext i
      simp only [swapBits, equivQubits3, Equiv.coe_fn_symm_mk]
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
            simp [ha, ha', hb, hb', h1]
      · have hna : i ≠ a3 := fun heq => h1 (by have := congrArg Fin.val heq; dsimp [a3] at this; omega)
        have hnb : i ≠ a3' := fun heq => h1 (by have := congrArg Fin.val heq; dsimp [a3'] at this; omega)
        simp [hna, hnb, h1]
    rw [hmul, hsw] at h
    rw [hmul1, h]
  have hblkB : ∀ (y1 y3 : Qubits n),
      IsSymOn n (List.finRange n) (fun y2 => ψ ((equivQubits3 n).symm (y1, y2, y3))) := by
    intro y1 y3 a _ a' _
    ext y2
    let a3 : Fin (3 * n) := ⟨n + a.val, by omega⟩
    let a3' : Fin (3 * n) := ⟨n + a'.val, by omega⟩
    have hmemB : a3 ∈ blockList (3 * n) n n (by omega) := (mem_blockList_iff _ a3).mpr ⟨by dsimp [a3]; omega, by dsimp [a3]; omega⟩
    have hmemB' : a3' ∈ blockList (3 * n) n n (by omega) := (mem_blockList_iff _ a3').mpr ⟨by dsimp [a3']; omega, by dsimp [a3']; omega⟩
    have h := congrFun (hB a3 hmemB a3' hmemB') ((equivQubits3 n).symm (y1, y2, y3))
    have hmul : (swapPair (3 * n) a3 a3' *ᵥ ψ) ((equivQubits3 n).symm (y1, y2, y3)) =
        ψ (swapBits a3 a3' ((equivQubits3 n).symm (y1, y2, y3))) := by
      simp only [mulVec, dotProduct, swapPair, Matrix.of_apply]
      rw [Finset.sum_eq_single (swapBits a3 a3' ((equivQubits3 n).symm (y1, y2, y3)))]
      · simp
      · intro z _ hz; simp [hz]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hmul1 : (swapPair n a a' *ᵥ fun y2 => ψ ((equivQubits3 n).symm (y1, y2, y3))) y2 =
        ψ ((equivQubits3 n).symm (y1, swapBits a a' y2, y3)) := by
      simp only [mulVec, dotProduct, swapPair, Matrix.of_apply]
      rw [Finset.sum_eq_single (swapBits a a' y2)]
      · simp
      · intro z _ hz; simp [hz]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hsw : swapBits a3 a3' ((equivQubits3 n).symm (y1, y2, y3)) =
        (equivQubits3 n).symm (y1, swapBits a a' y2, y3) := by
      ext i
      simp only [swapBits, equivQubits3, Equiv.coe_fn_symm_mk]
      by_cases h1 : i.val < n
      · have hna : i ≠ a3 := fun heq => by have := congrArg Fin.val heq; dsimp [a3] at this; omega
        have hnb : i ≠ a3' := fun heq => by have := congrArg Fin.val heq; dsimp [a3'] at this; omega
        simp [hna, hnb, h1]
      · by_cases h2 : i.val < 2 * n
        · simp only [h1, h2, ↓reduceDIte]
          by_cases ha : i = a3
          · have ha' : (⟨i.val - n, by omega⟩ : Fin n) = a := Fin.ext (by have := congrArg Fin.val ha; dsimp [a3] at this; dsimp; omega)
            rw [if_pos ha, if_pos ha', dif_neg (by dsimp [a3']; omega), dif_pos (by dsimp [a3']; omega)]
            congr 1; exact Fin.ext (by simp [a3'])
          · have ha' : (⟨i.val - n, by omega⟩ : Fin n) ≠ a := fun heq => ha (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; dsimp [a3]; omega))
            by_cases hb : i = a3'
            · have hb' : (⟨i.val - n, by omega⟩ : Fin n) = a' := Fin.ext (by have := congrArg Fin.val hb; dsimp [a3'] at this; dsimp; omega)
              rw [if_neg ha, if_neg ha', if_pos hb, if_pos hb', dif_neg (by dsimp [a3]; omega), dif_pos (by dsimp [a3]; omega)]
              congr 1; exact Fin.ext (by simp [a3])
            · have hb' : (⟨i.val - n, by omega⟩ : Fin n) ≠ a' := fun heq => hb (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; dsimp [a3']; omega))
              simp [ha, ha', hb, hb', h1, h2]
        · have hna : i ≠ a3 := fun heq => by have := congrArg Fin.val heq; dsimp [a3] at this; omega
          have hnb : i ≠ a3' := fun heq => by have := congrArg Fin.val heq; dsimp [a3'] at this; omega
          simp [hna, hnb, h1, h2]
    rw [hmul, hsw] at h
    rw [hmul1, h]
  have hblkC : ∀ (y1 y2 : Qubits n),
      IsSymOn n (List.finRange n) (fun y3 => ψ ((equivQubits3 n).symm (y1, y2, y3))) := by
    intro y1 y2 a _ a' _
    ext y3
    let a3 : Fin (3 * n) := ⟨2 * n + a.val, by omega⟩
    let a3' : Fin (3 * n) := ⟨2 * n + a'.val, by omega⟩
    have hmemC : a3 ∈ blockList (3 * n) (2 * n) n (by omega) := (mem_blockList_iff _ a3).mpr ⟨by dsimp [a3]; omega, by dsimp [a3]; omega⟩
    have hmemC' : a3' ∈ blockList (3 * n) (2 * n) n (by omega) := (mem_blockList_iff _ a3').mpr ⟨by dsimp [a3']; omega, by dsimp [a3']; omega⟩
    have h := congrFun (hC a3 hmemC a3' hmemC') ((equivQubits3 n).symm (y1, y2, y3))
    have hmul : (swapPair (3 * n) a3 a3' *ᵥ ψ) ((equivQubits3 n).symm (y1, y2, y3)) =
        ψ (swapBits a3 a3' ((equivQubits3 n).symm (y1, y2, y3))) := by
      simp only [mulVec, dotProduct, swapPair, Matrix.of_apply]
      rw [Finset.sum_eq_single (swapBits a3 a3' ((equivQubits3 n).symm (y1, y2, y3)))]
      · simp
      · intro z _ hz; simp [hz]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hmul1 : (swapPair n a a' *ᵥ fun y3 => ψ ((equivQubits3 n).symm (y1, y2, y3))) y3 =
        ψ ((equivQubits3 n).symm (y1, y2, swapBits a a' y3)) := by
      simp only [mulVec, dotProduct, swapPair, Matrix.of_apply]
      rw [Finset.sum_eq_single (swapBits a a' y3)]
      · simp
      · intro z _ hz; simp [hz]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hsw : swapBits a3 a3' ((equivQubits3 n).symm (y1, y2, y3)) =
        (equivQubits3 n).symm (y1, y2, swapBits a a' y3) := by
      ext i
      simp only [swapBits, equivQubits3, Equiv.coe_fn_symm_mk]
      by_cases h1 : i.val < n
      · have hna : i ≠ a3 := fun heq => by have := congrArg Fin.val heq; dsimp [a3] at this; omega
        have hnb : i ≠ a3' := fun heq => by have := congrArg Fin.val heq; dsimp [a3'] at this; omega
        simp [hna, hnb, h1]
      · by_cases h2 : i.val < 2 * n
        · have hna : i ≠ a3 := fun heq => by have := congrArg Fin.val heq; dsimp [a3] at this; omega
          have hnb : i ≠ a3' := fun heq => by have := congrArg Fin.val heq; dsimp [a3'] at this; omega
          simp [hna, hnb, h1, h2]
        · simp only [h1, h2, ↓reduceDIte]
          by_cases ha : i = a3
          · have ha' : (⟨i.val - 2 * n, by omega⟩ : Fin n) = a := Fin.ext (by have := congrArg Fin.val ha; dsimp [a3] at this; dsimp; omega)
            rw [if_pos ha, if_pos ha', dif_neg (by dsimp [a3']; omega), dif_neg (by dsimp [a3']; omega)]
            congr 1; exact Fin.ext (by simp [a3'])
          · have ha' : (⟨i.val - 2 * n, by omega⟩ : Fin n) ≠ a := fun heq => ha (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; dsimp [a3]; omega))
            by_cases hb : i = a3'
            · have hb' : (⟨i.val - 2 * n, by omega⟩ : Fin n) = a' := Fin.ext (by have := congrArg Fin.val hb; dsimp [a3'] at this; dsimp; omega)
              rw [if_neg ha, if_neg ha', if_pos hb, if_pos hb', dif_neg (by dsimp [a3]; omega), dif_neg (by dsimp [a3]; omega)]
              congr 1; exact Fin.ext (by simp [a3])
            · have hb' : (⟨i.val - 2 * n, by omega⟩ : Fin n) ≠ a' := fun heq => hb (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; dsimp [a3']; omega))
              simp [ha, ha', hb, hb', h1, h2]
    rw [hmul, hsw] at h
    rw [hmul1, h]
  -- Now evaluate ((symIso3 n * (symIso3 n)ᴴ) *ᵥ ψ) x by factoring the 3 sums over y1, y2, y3!
  set P1 := symIso n * (symIso n)ᴴ
  have hP1 : ∀ (φ : Qubits n → ℂ), IsSymOn n (List.finRange n) φ → ∀ z, (P1 *ᵥ φ) z = φ z :=
    fun φ hφ z => congrFun (symIso_proj_fixes_sym n φ hφ) z
  have hP3 : ∀ (x y : Qubits (3 * n)),
      (symIso3 n * (symIso3 n)ᴴ) x y =
      P1 (split3 x).1 (split3 y).1 * P1 (split3 x).2.1 (split3 y).2.1 * P1 (split3 x).2.2 (split3 y).2.2 := by
    intro x y
    simp only [P1, mul_apply, conjTranspose_apply, symIso3, Matrix.of_apply, Fintype.sum_prod_type]
    calc (∑ a1 : Fin (n + 1), ∑ a2 : Fin (n + 1), ∑ a3 : Fin (n + 1),
            symIso n (split3 x).1 a1 * symIso n (split3 x).2.1 a2 * symIso n (split3 x).2.2 a3 *
            star (symIso n (split3 y).1 a1 * symIso n (split3 y).2.1 a2 * symIso n (split3 y).2.2 a3))
        = ∑ a1 : Fin (n + 1), (symIso n (split3 x).1 a1 * star (symIso n (split3 y).1 a1)) *
            (∑ a2 : Fin (n + 1), (symIso n (split3 x).2.1 a2 * star (symIso n (split3 y).2.1 a2)) *
              (∑ a3 : Fin (n + 1), symIso n (split3 x).2.2 a3 * star (symIso n (split3 y).2.2 a3))) := by
            simp_rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a1 _
            apply Finset.sum_congr rfl; intro a2 _
            apply Finset.sum_congr rfl; intro a3 _
            simp only [star_mul']; ring
      _ = _ := by
            simp only [← Finset.sum_mul]; ring
  simp only [mulVec, dotProduct]
  simp_rw [hP3]
  rw [← (equivQubits3 n).symm.sum_comp]
  have heq : ∀ y : Qubits n × Qubits n × Qubits n, split3 ((equivQubits3 n).symm y) = y :=
    fun y => (equivQubits3 n).apply_symm_apply y
  simp_rw [heq, Fintype.sum_prod_type]
  -- Apply hP1 on y3, then y2, then y1!
  have step3 : ∀ (y1 y2 : Qubits n),
      (∑ y3 : Qubits n,
        P1 (split3 x).1 y1 * P1 (split3 x).2.1 y2 * P1 (split3 x).2.2 y3 *
          ψ ((equivQubits3 n).symm (y1, y2, y3))) =
      P1 (split3 x).1 y1 * P1 (split3 x).2.1 y2 * ψ ((equivQubits3 n).symm (y1, y2, (split3 x).2.2)) := by
    intro y1 y2
    have h := hP1 (fun y3 => ψ ((equivQubits3 n).symm (y1, y2, y3))) (hblkC y1 y2) (split3 x).2.2
    simp only [mulVec, dotProduct] at h
    rw [← h, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y3 _; ring
  simp_rw [step3]
  have step2 : ∀ (y1 : Qubits n),
      (∑ y2 : Qubits n,
        P1 (split3 x).1 y1 * P1 (split3 x).2.1 y2 * ψ ((equivQubits3 n).symm (y1, y2, (split3 x).2.2))) =
      P1 (split3 x).1 y1 * ψ ((equivQubits3 n).symm (y1, (split3 x).2.1, (split3 x).2.2)) := by
    intro y1
    have h := hP1 (fun y2 => ψ ((equivQubits3 n).symm (y1, y2, (split3 x).2.2))) (hblkB y1 (split3 x).2.2) (split3 x).2.1
    simp only [mulVec, dotProduct] at h
    rw [← h, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y2 _; ring
  simp_rw [step2]
  have step1 := hP1 (fun y1 => ψ ((equivQubits3 n).symm (y1, (split3 x).2.1, (split3 x).2.2)))
    (hblkA (split3 x).2.1 (split3 x).2.2) (split3 x).1
  simp only [mulVec, dotProduct] at step1
  rw [step1]
  congr 1
  exact (equivQubits3 n).symm_apply_apply x


/-- Lifting a 2-block qubit operator `M` on `Qubits (2*n)` to `Qubits (3*n)` on any pair of
blocks `(1,2)`, `(2,3)`, or `(1,3)`. -/
def liftQubits12 {n : ℕ} (A : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ) :
    Matrix (Qubits (3 * n)) (Qubits (3 * n)) ℂ :=
  Matrix.of fun x y =>
    if (split3 x).2.2 = (split3 y).2.2 then
      A ((equivQubits2 n).symm ((split3 x).1, (split3 x).2.1))
        ((equivQubits2 n).symm ((split3 y).1, (split3 y).2.1))
    else 0

def liftQubits23 {n : ℕ} (A : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ) :
    Matrix (Qubits (3 * n)) (Qubits (3 * n)) ℂ :=
  Matrix.of fun x y =>
    if (split3 x).1 = (split3 y).1 then
      A ((equivQubits2 n).symm ((split3 x).2.1, (split3 x).2.2))
        ((equivQubits2 n).symm ((split3 y).2.1, (split3 y).2.2))
    else 0

def liftQubits13 {n : ℕ} (A : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ) :
    Matrix (Qubits (3 * n)) (Qubits (3 * n)) ℂ :=
  Matrix.of fun x y =>
    if (split3 x).2.1 = (split3 y).2.1 then
      A ((equivQubits2 n).symm ((split3 x).1, (split3 x).2.2))
        ((equivQubits2 n).symm ((split3 y).1, (split3 y).2.2))
    else 0

lemma liftQubits12_mul {n : ℕ} (A B : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ) :
    liftQubits12 (A * B) = liftQubits12 A * liftQubits12 B := by
  ext x y
  simp only [liftQubits12, mul_apply, Matrix.of_apply]
  rw [← (equivQubits3 n).symm.sum_comp]
  have heq : ∀ z : Qubits n × Qubits n × Qubits n, split3 ((equivQubits3 n).symm z) = z :=
    fun z => (equivQubits3 n).apply_symm_apply z
  simp_rw [heq, Fintype.sum_prod_type]
  by_cases h3 : (split3 x).2.2 = (split3 y).2.2
  · rw [if_pos h3]
    have hinner : ∀ z1 z2 : Qubits n,
        (∑ z3 : Qubits n,
          (if (split3 x).2.2 = z3 then A ((equivQubits2 n).symm ((split3 x).1, (split3 x).2.1)) ((equivQubits2 n).symm (z1, z2)) else 0) *
          (if z3 = (split3 y).2.2 then B ((equivQubits2 n).symm (z1, z2)) ((equivQubits2 n).symm ((split3 y).1, (split3 y).2.1)) else 0)) =
        A ((equivQubits2 n).symm ((split3 x).1, (split3 x).2.1)) ((equivQubits2 n).symm (z1, z2)) *
        B ((equivQubits2 n).symm (z1, z2)) ((equivQubits2 n).symm ((split3 y).1, (split3 y).2.1)) := by
      intro z1 z2
      rw [Finset.sum_eq_single (split3 x).2.2]
      · simp [h3]
      · intro z3 _ hz3; simp [Ne.symm hz3]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    simp_rw [hinner]
    rw [← (equivQubits2 n).symm.sum_comp, Fintype.sum_prod_type]
  · rw [if_neg h3]; symm
    apply Finset.sum_eq_zero; intro z1 _
    apply Finset.sum_eq_zero; intro z2 _
    apply Finset.sum_eq_zero; intro z3 _
    by_cases hz : (split3 x).2.2 = z3
    · subst hz; simp [h3]
    · simp [hz]

lemma liftQubits23_mul {n : ℕ} (A B : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ) :
    liftQubits23 (A * B) = liftQubits23 A * liftQubits23 B := by
  ext x y
  simp only [liftQubits23, mul_apply, Matrix.of_apply]
  rw [← (equivQubits3 n).symm.sum_comp]
  have heq : ∀ z : Qubits n × Qubits n × Qubits n, split3 ((equivQubits3 n).symm z) = z :=
    fun z => (equivQubits3 n).apply_symm_apply z
  simp_rw [heq, Fintype.sum_prod_type]
  by_cases h1 : (split3 x).1 = (split3 y).1
  · rw [if_pos h1]
    rw [Finset.sum_eq_single (split3 x).1]
    · simp only [↓reduceIte, h1]
      rw [← (equivQubits2 n).symm.sum_comp, Fintype.sum_prod_type]
    · intro z1 _ hz1; simp [Ne.symm hz1]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · rw [if_neg h1]; symm
    apply Finset.sum_eq_zero; intro z1 _
    by_cases hz : (split3 x).1 = z1
    · subst hz; simp [h1]
    · simp [hz]

lemma liftQubits13_mul {n : ℕ} (A B : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ) :
    liftQubits13 (A * B) = liftQubits13 A * liftQubits13 B := by
  ext x y
  simp only [liftQubits13, mul_apply, Matrix.of_apply]
  rw [← (equivQubits3 n).symm.sum_comp]
  have heq : ∀ z : Qubits n × Qubits n × Qubits n, split3 ((equivQubits3 n).symm z) = z :=
    fun z => (equivQubits3 n).apply_symm_apply z
  simp_rw [heq, Fintype.sum_prod_type]
  by_cases h2 : (split3 x).2.1 = (split3 y).2.1
  · rw [if_pos h2]
    have hinner : ∀ z1 : Qubits n,
        (∑ z2 : Qubits n, ∑ z3 : Qubits n,
          (if (split3 x).2.1 = z2 then A ((equivQubits2 n).symm ((split3 x).1, (split3 x).2.2)) ((equivQubits2 n).symm (z1, z3)) else 0) *
          (if z2 = (split3 y).2.1 then B ((equivQubits2 n).symm (z1, z3)) ((equivQubits2 n).symm ((split3 y).1, (split3 y).2.2)) else 0)) =
        ∑ z3 : Qubits n,
          A ((equivQubits2 n).symm ((split3 x).1, (split3 x).2.2)) ((equivQubits2 n).symm (z1, z3)) *
          B ((equivQubits2 n).symm (z1, z3)) ((equivQubits2 n).symm ((split3 y).1, (split3 y).2.2)) := by
      intro z1
      rw [Finset.sum_eq_single (split3 x).2.1]
      · simp [h2]
      · intro z2 _ hz2; simp [Ne.symm hz2]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    simp_rw [hinner]
    rw [← (equivQubits2 n).symm.sum_comp, Fintype.sum_prod_type]
  · rw [if_neg h2]; symm
    apply Finset.sum_eq_zero; intro z1 _
    apply Finset.sum_eq_zero; intro z2 _
    by_cases hz : (split3 x).2.1 = z2
    · subst hz; simp [h2]
    · simp [hz]

/-- Conjugating `liftQubits12 A` by `symIso3` yields `embed12 ((symIso2 n)ᴴ * A * symIso2 n)`. -/
lemma symIso3_conj_lift12 {n : ℕ} (A : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ) :
    (symIso3 n)ᴴ * liftQubits12 A * symIso3 n = embed12 n ((symIso2 n)ᴴ * A * symIso2 n) := by
  ext p q
  simp only [mul_apply, conjTranspose_apply, symIso3, liftQubits12, embed12, symIso2,
    Matrix.of_apply]
  rw [← (equivQubits3 n).symm.sum_comp]
  have heq : ∀ z : Qubits n × Qubits n × Qubits n, split3 ((equivQubits3 n).symm z) = z :=
    fun z => (equivQubits3 n).apply_symm_apply z
  simp_rw [heq, Fintype.sum_prod_type]
  -- Pull out the x3/y3 sum, which gives ((symIso n)ᴴ * symIso n) p.2.2 q.2.2 = δ_{p.2.2, q.2.2}!
  have hinner : ∀ y1 y2 y3 : Qubits n,
      (∑ x : Qubits (3 * n),
        star (symIso n (split3 x).1 p.1 * symIso n (split3 x).2.1 p.2.1 * symIso n (split3 x).2.2 p.2.2) *
        (if (split3 x).2.2 = y3 then A ((equivQubits2 n).symm ((split3 x).1, (split3 x).2.1)) ((equivQubits2 n).symm (y1, y2)) else 0)) =
      star (symIso n y3 p.2.2) *
      (∑ x1 : Qubits n, ∑ x2 : Qubits n,
        star (symIso n x1 p.1 * symIso n x2 p.2.1) *
        A ((equivQubits2 n).symm (x1, x2)) ((equivQubits2 n).symm (y1, y2))) := by
    intro y1 y2 y3
    rw [← (equivQubits3 n).symm.sum_comp]
    simp_rw [heq, Fintype.sum_prod_type]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x1 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x2 _
    rw [Finset.sum_eq_single y3]
    · simp only [↓reduceIte, star_mul']; ring
    · intro x3 _ hx3; simp [hx3]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  simp_rw [hinner]
  have hfactor :
      (∑ y1 : Qubits n, ∑ y2 : Qubits n, ∑ y3 : Qubits n,
        star (symIso n y3 p.2.2) *
        (∑ x1 : Qubits n, ∑ x2 : Qubits n,
          star (symIso n x1 p.1 * symIso n x2 p.2.1) *
          A ((equivQubits2 n).symm (x1, x2)) ((equivQubits2 n).symm (y1, y2))) *
        (symIso n y1 q.1 * symIso n y2 q.2.1 * symIso n y3 q.2.2)) =
      (∑ y3 : Qubits n, star (symIso n y3 p.2.2) * symIso n y3 q.2.2) *
      (∑ y1 : Qubits n, ∑ y2 : Qubits n,
        (∑ x1 : Qubits n, ∑ x2 : Qubits n,
          star (symIso n x1 p.1 * symIso n x2 p.2.1) *
          A ((equivQubits2 n).symm (x1, x2)) ((equivQubits2 n).symm (y1, y2))) *
        (symIso n y1 q.1 * symIso n y2 q.2.1)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y1 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y2 _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro y3 _; ring
  rw [hfactor]
  have h3 := congrFun (congrFun (symIso_orth n) p.2.2) q.2.2
  simp only [mul_apply, conjTranspose_apply, one_apply] at h3
  rw [h3]
  by_cases hpq3 : p.2.2 = q.2.2
  · rw [if_pos hpq3, if_pos hpq3, one_mul]
    symm
    rw [← (equivQubits2 n).symm.sum_comp]
    have heq2 : ∀ z : Qubits n × Qubits n, split2 ((equivQubits2 n).symm z) = z :=
      fun z => (equivQubits2 n).apply_symm_apply z
    simp_rw [heq2, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro y1 _
    apply Finset.sum_congr rfl; intro y2 _
    congr 1
    rw [← (equivQubits2 n).symm.sum_comp]
    simp_rw [heq2, Fintype.sum_prod_type]
  · rw [if_neg hpq3, if_neg hpq3, zero_mul]

lemma symIso3_conj_lift23 {n : ℕ} (A : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ) :
    (symIso3 n)ᴴ * liftQubits23 A * symIso3 n = embed23 n ((symIso2 n)ᴴ * A * symIso2 n) := by
  ext p q
  simp only [mul_apply, conjTranspose_apply, symIso3, liftQubits23, embed23, symIso2,
    Matrix.of_apply]
  rw [← (equivQubits3 n).symm.sum_comp]
  have heq : ∀ z : Qubits n × Qubits n × Qubits n, split3 ((equivQubits3 n).symm z) = z :=
    fun z => (equivQubits3 n).apply_symm_apply z
  simp_rw [heq, Fintype.sum_prod_type]
  have hinner : ∀ y1 y2 y3 : Qubits n,
      (∑ x : Qubits (3 * n),
        star (symIso n (split3 x).1 p.1 * symIso n (split3 x).2.1 p.2.1 * symIso n (split3 x).2.2 p.2.2) *
        (if (split3 x).1 = y1 then A ((equivQubits2 n).symm ((split3 x).2.1, (split3 x).2.2)) ((equivQubits2 n).symm (y2, y3)) else 0)) =
      star (symIso n y1 p.1) *
      (∑ x2 : Qubits n, ∑ x3 : Qubits n,
        star (symIso n x2 p.2.1 * symIso n x3 p.2.2) *
        A ((equivQubits2 n).symm (x2, x3)) ((equivQubits2 n).symm (y2, y3))) := by
    intro y1 y2 y3
    rw [← (equivQubits3 n).symm.sum_comp]
    simp_rw [heq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y1]
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x2 _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x3 _
      simp only [↓reduceIte, star_mul']; ring
    · intro x1 _ hx1; simp [hx1]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  simp_rw [hinner]
  have hfactor :
      (∑ y1 : Qubits n, ∑ y2 : Qubits n, ∑ y3 : Qubits n,
        star (symIso n y1 p.1) *
        (∑ x2 : Qubits n, ∑ x3 : Qubits n,
          star (symIso n x2 p.2.1 * symIso n x3 p.2.2) *
          A ((equivQubits2 n).symm (x2, x3)) ((equivQubits2 n).symm (y2, y3))) *
        (symIso n y1 q.1 * symIso n y2 q.2.1 * symIso n y3 q.2.2)) =
      (∑ y1 : Qubits n, star (symIso n y1 p.1) * symIso n y1 q.1) *
      (∑ y2 : Qubits n, ∑ y3 : Qubits n,
        (∑ x2 : Qubits n, ∑ x3 : Qubits n,
          star (symIso n x2 p.2.1 * symIso n x3 p.2.2) *
          A ((equivQubits2 n).symm (x2, x3)) ((equivQubits2 n).symm (y2, y3))) *
        (symIso n y2 q.2.1 * symIso n y3 q.2.2)) := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro y1 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y2 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y3 _; ring
  rw [hfactor]
  have h1 := congrFun (congrFun (symIso_orth n) p.1) q.1
  simp only [mul_apply, conjTranspose_apply, one_apply] at h1
  rw [h1]
  by_cases hpq1 : p.1 = q.1
  · rw [if_pos hpq1, if_pos hpq1, one_mul]
    symm
    rw [← (equivQubits2 n).symm.sum_comp]
    have heq2 : ∀ z : Qubits n × Qubits n, split2 ((equivQubits2 n).symm z) = z :=
      fun z => (equivQubits2 n).apply_symm_apply z
    simp_rw [heq2, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro y2 _
    apply Finset.sum_congr rfl; intro y3 _
    congr 1
    rw [← (equivQubits2 n).symm.sum_comp]
    simp_rw [heq2, Fintype.sum_prod_type]
  · rw [if_neg hpq1, if_neg hpq1, zero_mul]

lemma symIso3_conj_lift13 {n : ℕ} (A : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ) :
    (symIso3 n)ᴴ * liftQubits13 A * symIso3 n = embed13 n ((symIso2 n)ᴴ * A * symIso2 n) := by
  ext p q
  simp only [mul_apply, conjTranspose_apply, symIso3, liftQubits13, embed13, symIso2,
    Matrix.of_apply]
  rw [← (equivQubits3 n).symm.sum_comp]
  have heq : ∀ z : Qubits n × Qubits n × Qubits n, split3 ((equivQubits3 n).symm z) = z :=
    fun z => (equivQubits3 n).apply_symm_apply z
  simp_rw [heq, Fintype.sum_prod_type]
  have hinner : ∀ y1 y2 y3 : Qubits n,
      (∑ x : Qubits (3 * n),
        star (symIso n (split3 x).1 p.1 * symIso n (split3 x).2.1 p.2.1 * symIso n (split3 x).2.2 p.2.2) *
        (if (split3 x).2.1 = y2 then A ((equivQubits2 n).symm ((split3 x).1, (split3 x).2.2)) ((equivQubits2 n).symm (y1, y3)) else 0)) =
      star (symIso n y2 p.2.1) *
      (∑ x1 : Qubits n, ∑ x3 : Qubits n,
        star (symIso n x1 p.1 * symIso n x3 p.2.2) *
        A ((equivQubits2 n).symm (x1, x3)) ((equivQubits2 n).symm (y1, y3))) := by
    intro y1 y2 y3
    rw [← (equivQubits3 n).symm.sum_comp]
    simp_rw [heq, Fintype.sum_prod_type]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x1 _
    rw [Finset.sum_eq_single y2]
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x3 _
      simp only [↓reduceIte, star_mul']; ring
    · intro x2 _ hx2; simp [hx2]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  simp_rw [hinner]
  have hfactor :
      (∑ y1 : Qubits n, ∑ y2 : Qubits n, ∑ y3 : Qubits n,
        star (symIso n y2 p.2.1) *
        (∑ x1 : Qubits n, ∑ x3 : Qubits n,
          star (symIso n x1 p.1 * symIso n x3 p.2.2) *
          A ((equivQubits2 n).symm (x1, x3)) ((equivQubits2 n).symm (y1, y3))) *
        (symIso n y1 q.1 * symIso n y2 q.2.1 * symIso n y3 q.2.2)) =
      (∑ y2 : Qubits n, star (symIso n y2 p.2.1) * symIso n y2 q.2.1) *
      (∑ y1 : Qubits n, ∑ y3 : Qubits n,
        (∑ x1 : Qubits n, ∑ x3 : Qubits n,
          star (symIso n x1 p.1 * symIso n x3 p.2.2) *
          A ((equivQubits2 n).symm (x1, x3)) ((equivQubits2 n).symm (y1, y3))) *
        (symIso n y1 q.1 * symIso n y3 q.2.2)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y1 _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro y2 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y3 _; ring
  rw [hfactor]
  have h2 := congrFun (congrFun (symIso_orth n) p.2.1) q.2.1
  simp only [mul_apply, conjTranspose_apply, one_apply] at h2
  rw [h2]
  by_cases hpq2 : p.2.1 = q.2.1
  · rw [if_pos hpq2, if_pos hpq2, one_mul]
    symm
    rw [← (equivQubits2 n).symm.sum_comp]
    have heq2 : ∀ z : Qubits n × Qubits n, split2 ((equivQubits2 n).symm z) = z :=
      fun z => (equivQubits2 n).apply_symm_apply z
    simp_rw [heq2, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro y1 _
    apply Finset.sum_congr rfl; intro y3 _
    congr 1
    rw [← (equivQubits2 n).symm.sum_comp]
    simp_rw [heq2, Fintype.sum_prod_type]
  · rw [if_neg hpq2, if_neg hpq2, zero_mul]


/-! ## Section 8: Physical Spin-S Rational XXX R-Matrix and Braided YBE on V_S^{⊗3} -/

lemma R_list2_eq_lift12 (n : ℕ) (u : ℂ) :
    R_list2 (3 * n) (blockList (3 * n) 0 n (by omega)) (blockList (3 * n) n n (by omega)) u =
    liftQubits12 (R_list2 (2 * n) (blockList (2 * n) 0 n (by omega))
      (blockList (2 * n) n n (by omega)) u) := by
  have h12 : ∀ (As Bs : List (Fin (2 * n))) (v : ℂ),
      R_list2 (3 * n) (As.map fun i => ⟨i.val, by omega⟩) (Bs.map fun i => ⟨i.val, by omega⟩) v =
      liftQubits12 (R_list2 (2 * n) As Bs v) := by
    have hmul : ∀ (A B : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ),
        liftQubits12 (n := n) (A * B) = liftQubits12 A * liftQubits12 B := by
      intro A B; ext x y
      simp only [liftQubits12, mul_apply, Matrix.of_apply]
      rw [← (equivQubits3 n).symm.sum_comp]
      have heq3 : ∀ z : Qubits n × Qubits n × Qubits n, split3 ((equivQubits3 n).symm z) = z :=
        fun z => (equivQubits3 n).apply_symm_apply z
      simp_rw [heq3, Fintype.sum_prod_type]
      by_cases h3 : (split3 x).2.2 = (split3 y).2.2
      · rw [if_pos h3]
        rw [← (equivQubits2 n).symm.sum_comp]
        have heq2 : ∀ z : Qubits n × Qubits n, split2 ((equivQubits2 n).symm z) = z :=
          fun z => (equivQubits2 n).apply_symm_apply z
        simp_rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro z1 _
        apply Finset.sum_congr rfl; intro z2 _
        rw [Finset.sum_eq_single (split3 x).2.2]
        · simp [h3]
        · intro z3 _ hz3; simp [Ne.symm hz3]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · rw [if_neg h3]
        symm
        apply Finset.sum_eq_zero; intro z1 _
        apply Finset.sum_eq_zero; intro z2 _
        apply Finset.sum_eq_zero; intro z3 _
        by_cases hxz : (split3 x).2.2 = z3
        · have hyz : z3 ≠ (split3 y).2.2 := fun h => h3 (hxz.trans h)
          simp [hyz]
        · simp [hxz]
    have hone : liftQubits12 (n := n) (1 : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ) = 1 := by
      ext x y; simp only [liftQubits12, one_apply, Matrix.of_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [if_neg hxy]
        by_cases h3 : (split3 x).2.2 = (split3 y).2.2
        · rw [if_pos h3]
          have hne : (equivQubits2 n).symm ((split3 x).1, (split3 x).2.1) ≠
              (equivQubits2 n).symm ((split3 y).1, (split3 y).2.1) := by
            intro heq
            have h12 := (equivQubits2 n).symm.injective heq
            apply hxy
            exact (equivQubits3 n).injective (show split3 x = split3 y from Prod.ext ((Prod.mk.inj h12).1) (Prod.ext ((Prod.mk.inj h12).2) h3))
          rw [if_neg hne]
        · rw [if_neg h3]
    have hpair : ∀ (a b : Fin (2 * n)) (w : ℂ),
        Rpair (3 * n) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ w = liftQubits12 (Rpair (2 * n) a b w) := by
      intro a b w; ext x y
      simp only [Rpair, liftQubits12, Matrix.add_apply, Matrix.smul_apply, one_apply, swapPair,
        Matrix.of_apply, smul_eq_mul]
      have hsw3 : (split3 (swapBits ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ x)).2.2 = (split3 x).2.2 := by
        funext i; simp only [split3, swapBits]
        have hna : (⟨2 * n + i.val, by omega⟩ : Fin (3 * n)) ≠ ⟨a.val, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hnb : (⟨2 * n + i.val, by omega⟩ : Fin (3 * n)) ≠ ⟨b.val, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg hna, if_neg hnb]
      have hsw12 : (equivQubits2 n).symm ((split3 (swapBits ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ x)).1,
          (split3 (swapBits ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ x)).2.1) =
          swapBits a b ((equivQubits2 n).symm ((split3 x).1, (split3 x).2.1)) := by
        funext i
        simp only [equivQubits2, Equiv.coe_fn_symm_mk, split3, swapBits]
        by_cases hi : i.val < n
        · simp only [hi, ↓reduceDIte]
          by_cases ha : i = a
          · have ha3 : (⟨i.val, by omega⟩ : Fin (3 * n)) = ⟨a.val, by omega⟩ := Fin.ext (by simpa using congrArg Fin.val ha)
            rw [if_pos ha, if_pos ha3]
            by_cases hb : b.val < n
            · simp [hb]
            · simp only [hb, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
          · have ha3 : (⟨i.val, by omega⟩ : Fin (3 * n)) ≠ ⟨a.val, by omega⟩ :=
              fun h => ha (Fin.ext (by simpa using congrArg Fin.val h))
            rw [if_neg ha, if_neg ha3]
            by_cases hb : i = b
            · have hb3 : (⟨i.val, by omega⟩ : Fin (3 * n)) = ⟨b.val, by omega⟩ := Fin.ext (by simpa using congrArg Fin.val hb)
              rw [if_pos hb, if_pos hb3]
              by_cases ha' : a.val < n
              · simp [ha']
              · simp only [ha', ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
            · have hb3 : (⟨i.val, by omega⟩ : Fin (3 * n)) ≠ ⟨b.val, by omega⟩ :=
                fun h => hb (Fin.ext (by simpa using congrArg Fin.val h))
              rw [if_neg hb, if_neg hb3]
        · simp only [hi, ↓reduceDIte]
          by_cases ha : i = a
          · have ha3 : (⟨n + (i.val - n), by omega⟩ : Fin (3 * n)) = ⟨a.val, by omega⟩ :=
              Fin.ext (by have := congrArg Fin.val ha; dsimp; omega)
            rw [if_pos ha, if_pos ha3]
            by_cases hb : b.val < n
            · simp [hb]
            · simp only [hb, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
          · have ha3 : (⟨n + (i.val - n), by omega⟩ : Fin (3 * n)) ≠ ⟨a.val, by omega⟩ :=
              fun h => ha (Fin.ext (by have := congrArg Fin.val h; dsimp only [Fin.val_mk] at this ⊢; omega))
            rw [if_neg ha, if_neg ha3]
            by_cases hb : i = b
            · have hb3 : (⟨n + (i.val - n), by omega⟩ : Fin (3 * n)) = ⟨b.val, by omega⟩ :=
                Fin.ext (by have := congrArg Fin.val hb; dsimp; omega)
              rw [if_pos hb, if_pos hb3]
              by_cases ha' : a.val < n
              · simp [ha']
              · simp only [ha', ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
            · have hb3 : (⟨n + (i.val - n), by omega⟩ : Fin (3 * n)) ≠ ⟨b.val, by omega⟩ :=
                fun h => hb (Fin.ext (by have := congrArg Fin.val h; dsimp only [Fin.val_mk] at this ⊢; omega))
              rw [if_neg hb, if_neg hb3]
      by_cases h3 : (split3 x).2.2 = (split3 y).2.2
      · rw [if_pos h3]
        have hiff1 : x = y ↔ (equivQubits2 n).symm ((split3 x).1, (split3 x).2.1) =
            (equivQubits2 n).symm ((split3 y).1, (split3 y).2.1) := by
          constructor
          · intro h; subst h; rfl
          · intro h
            have h12 := (equivQubits2 n).symm.injective h
            exact (equivQubits3 n).injective (show split3 x = split3 y from Prod.ext ((Prod.mk.inj h12).1) (Prod.ext ((Prod.mk.inj h12).2) h3))
        have hiff2 : y = swapBits ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ x ↔
            (equivQubits2 n).symm ((split3 y).1, (split3 y).2.1) =
            swapBits a b ((equivQubits2 n).symm ((split3 x).1, (split3 x).2.1)) := by
          rw [← hsw12]
          constructor
          · intro h; subst h; rfl
          · intro h
            have h12 := (equivQubits2 n).symm.injective h
            exact (equivQubits3 n).injective (show split3 y = split3 (swapBits ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ x) from Prod.ext ((Prod.mk.inj h12).1) (Prod.ext ((Prod.mk.inj h12).2) (h3.symm.trans hsw3.symm)))
        simp only [hiff1, hiff2]
      · rw [if_neg h3]
        have h1 : x ≠ y := fun h => h3 (by subst h; rfl)
        have h2 : y ≠ swapBits ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ x :=
          fun h => h3 (by rw [h, hsw3])
        simp [h1, h2]
    have hL1 : ∀ (As : List (Fin (2 * n))) (b : Fin (2 * n)) (v : ℂ),
        R_list1 (3 * n) (As.map fun i => ⟨i.val, by omega⟩) ⟨b.val, by omega⟩ v =
        liftQubits12 (R_list1 (2 * n) As b v) := by
      intro As
      induction As with
      | nil => intro b v; simp [R_list1, hone]
      | cons a As ih =>
        intro b v; simp only [List.map_cons, R_list1, hpair, ih, ← hmul]
    intro As Bs
    induction Bs with
    | nil => intro v; simp [R_list2, hone]
    | cons b Bs ih =>
      intro v; simp only [List.map_cons, R_list2, hL1, ih, ← hmul]
  have hm1 : (blockList (2 * n) 0 n (by omega)).map (fun i => (⟨i.val, by omega⟩ : Fin (3 * n))) =
      blockList (3 * n) 0 n (by omega) := by
    simp [blockList, List.map_map]
  have hm2 : (blockList (2 * n) n n (by omega)).map (fun i => (⟨i.val, by omega⟩ : Fin (3 * n))) =
      blockList (3 * n) n n (by omega) := by
    simp [blockList, List.map_map]
  rw [← hm1, ← hm2]
  exact h12 _ _ u

lemma R_list2_eq_lift23 (n : ℕ) (u : ℂ) :
    R_list2 (3 * n) (blockList (3 * n) n n (by omega)) (blockList (3 * n) (2 * n) n (by omega)) u =
    liftQubits23 (R_list2 (2 * n) (blockList (2 * n) 0 n (by omega))
      (blockList (2 * n) n n (by omega)) u) := by
  have h23 : ∀ (As Bs : List (Fin (2 * n))) (v : ℂ),
      R_list2 (3 * n) (As.map fun i => ⟨n + i.val, by omega⟩) (Bs.map fun i => ⟨n + i.val, by omega⟩) v =
      liftQubits23 (R_list2 (2 * n) As Bs v) := by
    have hmul : ∀ (A B : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ),
        liftQubits23 (n := n) (A * B) = liftQubits23 A * liftQubits23 B := by
      intro A B; ext x y
      simp only [liftQubits23, mul_apply, Matrix.of_apply]
      rw [← (equivQubits3 n).symm.sum_comp]
      have heq3 : ∀ z : Qubits n × Qubits n × Qubits n, split3 ((equivQubits3 n).symm z) = z :=
        fun z => (equivQubits3 n).apply_symm_apply z
      simp_rw [heq3, Fintype.sum_prod_type]
      by_cases h1 : (split3 x).1 = (split3 y).1
      · rw [if_pos h1]
        symm
        rw [Finset.sum_eq_single (split3 x).1]
        · symm
          rw [← (equivQubits2 n).symm.sum_comp]
          simp_rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro z2 _
          apply Finset.sum_congr rfl; intro z3 _
          simp [h1]
        · intro z1 _ hz1
          apply Finset.sum_eq_zero; intro z2 _
          apply Finset.sum_eq_zero; intro z3 _
          simp [Ne.symm hz1]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · rw [if_neg h1]
        symm
        apply Finset.sum_eq_zero; intro z1 _
        apply Finset.sum_eq_zero; intro z2 _
        apply Finset.sum_eq_zero; intro z3 _
        by_cases hxz : (split3 x).1 = z1
        · have hyz : z1 ≠ (split3 y).1 := fun h => h1 (hxz.trans h)
          simp [hyz]
        · simp [hxz]
    have hone : liftQubits23 (n := n) (1 : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ) = 1 := by
      ext x y; simp only [liftQubits23, one_apply, Matrix.of_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [if_neg hxy]
        by_cases h1 : (split3 x).1 = (split3 y).1
        · rw [if_pos h1]
          have hne : (equivQubits2 n).symm ((split3 x).2.1, (split3 x).2.2) ≠
              (equivQubits2 n).symm ((split3 y).2.1, (split3 y).2.2) := by
            intro heq
            have h23 := (equivQubits2 n).symm.injective heq
            apply hxy; apply (equivQubits3 n).injective
            exact Prod.ext h1 (Prod.ext ((Prod.mk.inj h23).1) ((Prod.mk.inj h23).2))
          rw [if_neg hne]
        · rw [if_neg h1]
    have hpair : ∀ (a b : Fin (2 * n)) (w : ℂ),
        Rpair (3 * n) ⟨n + a.val, by omega⟩ ⟨n + b.val, by omega⟩ w = liftQubits23 (Rpair (2 * n) a b w) := by
      intro a b w; ext x y
      simp only [Rpair, liftQubits23, Matrix.add_apply, Matrix.smul_apply, one_apply, swapPair,
        Matrix.of_apply, smul_eq_mul]
      have hsw1 : (split3 (swapBits ⟨n + a.val, by omega⟩ ⟨n + b.val, by omega⟩ x)).1 = (split3 x).1 := by
        funext i; simp only [split3, swapBits]
        have hna : (⟨i.val, by omega⟩ : Fin (3 * n)) ≠ ⟨n + a.val, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hnb : (⟨i.val, by omega⟩ : Fin (3 * n)) ≠ ⟨n + b.val, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg hna, if_neg hnb]
      have hsw23 : (equivQubits2 n).symm ((split3 (swapBits ⟨n + a.val, by omega⟩ ⟨n + b.val, by omega⟩ x)).2.1,
          (split3 (swapBits ⟨n + a.val, by omega⟩ ⟨n + b.val, by omega⟩ x)).2.2) =
          swapBits a b ((equivQubits2 n).symm ((split3 x).2.1, (split3 x).2.2)) := by
        funext i
        simp only [equivQubits2, Equiv.coe_fn_symm_mk, split3, swapBits]
        by_cases hi : i.val < n
        · simp only [hi, ↓reduceDIte]
          by_cases ha : i = a
          · have ha3 : (⟨n + i.val, by omega⟩ : Fin (3 * n)) = ⟨n + a.val, by omega⟩ :=
              Fin.ext (by have := congrArg Fin.val ha; dsimp; omega)
            rw [if_pos ha, if_pos ha3]
            by_cases hb : b.val < n
            · simp [hb]
            · simp only [hb, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
          · have ha3 : (⟨n + i.val, by omega⟩ : Fin (3 * n)) ≠ ⟨n + a.val, by omega⟩ :=
              fun h => ha (Fin.ext (by have := congrArg Fin.val h; dsimp only [Fin.val_mk] at this ⊢; omega))
            rw [if_neg ha, if_neg ha3]
            by_cases hb : i = b
            · have hb3 : (⟨n + i.val, by omega⟩ : Fin (3 * n)) = ⟨n + b.val, by omega⟩ :=
                Fin.ext (by have := congrArg Fin.val hb; dsimp; omega)
              rw [if_pos hb, if_pos hb3]
              by_cases ha' : a.val < n
              · simp [ha']
              · simp only [ha', ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
            · have hb3 : (⟨n + i.val, by omega⟩ : Fin (3 * n)) ≠ ⟨n + b.val, by omega⟩ :=
                fun h => hb (Fin.ext (by have := congrArg Fin.val h; dsimp only [Fin.val_mk] at this ⊢; omega))
              rw [if_neg hb, if_neg hb3]
        · simp only [hi, ↓reduceDIte]
          by_cases ha : i = a
          · have ha3 : (⟨2 * n + (i.val - n), by omega⟩ : Fin (3 * n)) = ⟨n + a.val, by omega⟩ :=
              Fin.ext (by have := congrArg Fin.val ha; dsimp; omega)
            rw [if_pos ha, if_pos ha3]
            by_cases hb : b.val < n
            · simp [hb]
            · simp only [hb, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
          · have ha3 : (⟨2 * n + (i.val - n), by omega⟩ : Fin (3 * n)) ≠ ⟨n + a.val, by omega⟩ :=
              fun h => ha (Fin.ext (by have := congrArg Fin.val h; dsimp only [Fin.val_mk] at this ⊢; omega))
            rw [if_neg ha, if_neg ha3]
            by_cases hb : i = b
            · have hb3 : (⟨2 * n + (i.val - n), by omega⟩ : Fin (3 * n)) = ⟨n + b.val, by omega⟩ :=
                Fin.ext (by have := congrArg Fin.val hb; dsimp; omega)
              rw [if_pos hb, if_pos hb3]
              by_cases ha' : a.val < n
              · simp [ha']
              · simp only [ha', ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
            · have hb3 : (⟨2 * n + (i.val - n), by omega⟩ : Fin (3 * n)) ≠ ⟨n + b.val, by omega⟩ :=
                fun h => hb (Fin.ext (by have := congrArg Fin.val h; dsimp only [Fin.val_mk] at this ⊢; omega))
              rw [if_neg hb, if_neg hb3]
      by_cases h1 : (split3 x).1 = (split3 y).1
      · rw [if_pos h1]
        have hiff1 : x = y ↔ (equivQubits2 n).symm ((split3 x).2.1, (split3 x).2.2) =
            (equivQubits2 n).symm ((split3 y).2.1, (split3 y).2.2) := by
          constructor
          · intro h; subst h; rfl
          · intro h
            have h23 := (equivQubits2 n).symm.injective h
            exact (equivQubits3 n).injective (Prod.ext h1 (Prod.ext ((Prod.mk.inj h23).1) ((Prod.mk.inj h23).2)))
        have hiff2 : y = swapBits ⟨n + a.val, by omega⟩ ⟨n + b.val, by omega⟩ x ↔
            (equivQubits2 n).symm ((split3 y).2.1, (split3 y).2.2) =
            swapBits a b ((equivQubits2 n).symm ((split3 x).2.1, (split3 x).2.2)) := by
          rw [← hsw23]
          constructor
          · intro h; subst h; rfl
          · intro h
            have h23 := (equivQubits2 n).symm.injective h
            exact (equivQubits3 n).injective
              (Prod.ext (h1.symm.trans hsw1.symm) (Prod.ext ((Prod.mk.inj h23).1) ((Prod.mk.inj h23).2)))
        simp only [hiff1, hiff2]
      · rw [if_neg h1]
        have hne1 : x ≠ y := fun h => h1 (by subst h; rfl)
        have hne2 : y ≠ swapBits ⟨n + a.val, by omega⟩ ⟨n + b.val, by omega⟩ x :=
          fun h => h1 (by rw [h, hsw1])
        simp [hne1, hne2]
    have hL1 : ∀ (As : List (Fin (2 * n))) (b : Fin (2 * n)) (v : ℂ),
        R_list1 (3 * n) (As.map fun i => ⟨n + i.val, by omega⟩) ⟨n + b.val, by omega⟩ v =
        liftQubits23 (R_list1 (2 * n) As b v) := by
      intro As
      induction As with
      | nil => intro b v; simp [R_list1, hone]
      | cons a As ih =>
        intro b v; simp only [List.map_cons, R_list1, hpair, ih, ← hmul]
    intro As Bs
    induction Bs with
    | nil => intro v; simp [R_list2, hone]
    | cons b Bs ih =>
      intro v; simp only [List.map_cons, R_list2, hL1, ih, ← hmul]
  have hm1 : (blockList (2 * n) 0 n (by omega)).map (fun i => (⟨n + i.val, by omega⟩ : Fin (3 * n))) =
      blockList (3 * n) n n (by omega) := by
    simp [blockList, List.map_map]
  have hm2 : (blockList (2 * n) n n (by omega)).map (fun i => (⟨n + i.val, by omega⟩ : Fin (3 * n))) =
      blockList (3 * n) (2 * n) n (by omega) := by
    simp only [blockList, List.map_map]
    apply List.map_congr_left; intro k _; apply Fin.ext; dsimp; omega
  rw [← hm1, ← hm2]
  exact h23 _ _ u

lemma R_list2_eq_lift13 (n : ℕ) (u : ℂ) :
    R_list2 (3 * n) (blockList (3 * n) 0 n (by omega)) (blockList (3 * n) (2 * n) n (by omega)) u =
    liftQubits13 (R_list2 (2 * n) (blockList (2 * n) 0 n (by omega))
      (blockList (2 * n) n n (by omega)) u) := by
  let emb : Fin (2 * n) → Fin (3 * n) := fun i =>
    if i.val < n then ⟨i.val, by omega⟩ else ⟨n + i.val, by omega⟩
  have h13 : ∀ (As Bs : List (Fin (2 * n))) (v : ℂ),
      R_list2 (3 * n) (As.map emb) (Bs.map emb) v =
      liftQubits13 (R_list2 (2 * n) As Bs v) := by
    have hmul : ∀ (A B : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ),
        liftQubits13 (n := n) (A * B) = liftQubits13 A * liftQubits13 B := by
      intro A B; ext x y
      simp only [liftQubits13, mul_apply, Matrix.of_apply]
      rw [← (equivQubits3 n).symm.sum_comp]
      have heq3 : ∀ z : Qubits n × Qubits n × Qubits n, split3 ((equivQubits3 n).symm z) = z :=
        fun z => (equivQubits3 n).apply_symm_apply z
      simp_rw [heq3, Fintype.sum_prod_type]
      by_cases h2 : (split3 x).2.1 = (split3 y).2.1
      · rw [if_pos h2]
        rw [← (equivQubits2 n).symm.sum_comp]
        simp_rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro z1 _
        symm
        rw [Finset.sum_eq_single (split3 x).2.1]
        · apply Finset.sum_congr rfl; intro z3 _
          simp [h2]
        · intro z2 _ hz2
          apply Finset.sum_eq_zero; intro z3 _
          simp [Ne.symm hz2]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · rw [if_neg h2]
        symm
        apply Finset.sum_eq_zero; intro z1 _
        apply Finset.sum_eq_zero; intro z2 _
        apply Finset.sum_eq_zero; intro z3 _
        by_cases hxz : (split3 x).2.1 = z2
        · have hyz : z2 ≠ (split3 y).2.1 := fun h => h2 (hxz.trans h)
          simp [hyz]
        · simp [hxz]
    have hone : liftQubits13 (n := n) (1 : Matrix (Qubits (2 * n)) (Qubits (2 * n)) ℂ) = 1 := by
      ext x y; simp only [liftQubits13, one_apply, Matrix.of_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [if_neg hxy]
        by_cases h2 : (split3 x).2.1 = (split3 y).2.1
        · rw [if_pos h2]
          have hne : (equivQubits2 n).symm ((split3 x).1, (split3 x).2.2) ≠
              (equivQubits2 n).symm ((split3 y).1, (split3 y).2.2) := by
            intro heq
            have h13 := (equivQubits2 n).symm.injective heq
            apply hxy; apply (equivQubits3 n).injective
            exact show split3 x = split3 y from Prod.ext ((Prod.mk.inj h13).1) (Prod.ext h2 ((Prod.mk.inj h13).2))
          rw [if_neg hne]
        · rw [if_neg h2]
    have hpair : ∀ (a b : Fin (2 * n)) (w : ℂ),
        Rpair (3 * n) (emb a) (emb b) w = liftQubits13 (Rpair (2 * n) a b w) := by
      intro a b w; ext x y
      simp only [Rpair, liftQubits13, Matrix.add_apply, Matrix.smul_apply, one_apply, swapPair,
        Matrix.of_apply, smul_eq_mul]
      have hemb_ne2 : ∀ (c : Fin (2 * n)) (i : Fin n), (⟨n + i.val, by omega⟩ : Fin (3 * n)) ≠ emb c := by
        intro c i h
        have hv := congrArg Fin.val h
        dsimp only [emb] at hv; split_ifs at hv <;> dsimp only [Fin.val_mk] at hv <;> omega
      have hsw2 : (split3 (swapBits (emb a) (emb b) x)).2.1 = (split3 x).2.1 := by
        funext i; simp only [split3, swapBits]
        rw [if_neg (hemb_ne2 a i), if_neg (hemb_ne2 b i)]
      have hemb_val : ∀ (z : Qubits (3 * n)) (i : Fin (2 * n)),
          (equivQubits2 n).symm ((split3 z).1, (split3 z).2.2) i = z (emb i) := by
        intro z
        intro i; simp only [equivQubits2, Equiv.coe_fn_symm_mk, split3, emb]
        by_cases hi : i.val < n
        · simp [hi]
        · simp only [hi, ↓reduceDIte, ↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega)
      have hemb_inj : Function.Injective emb := by
        intro i j h
        have hv := congrArg Fin.val h
        dsimp only [emb] at hv; split_ifs at hv <;> dsimp only [Fin.val_mk] at hv <;> exact Fin.ext (by omega)
      have hsw13 : (equivQubits2 n).symm ((split3 (swapBits (emb a) (emb b) x)).1,
          (split3 (swapBits (emb a) (emb b) x)).2.2) =
          swapBits a b ((equivQubits2 n).symm ((split3 x).1, (split3 x).2.2)) := by
        funext i
        rw [hemb_val]
        simp only [swapBits]
        by_cases ha : i = a
        · subst ha; simp only [↓reduceIte]; rw [hemb_val]
        · have ha3 : emb i ≠ emb a := fun h => ha (hemb_inj h)
          rw [if_neg ha, if_neg ha3]
          by_cases hb : i = b
          · subst hb; simp only [↓reduceIte]; rw [hemb_val]
          · have hb3 : emb i ≠ emb b := fun h => hb (hemb_inj h)
            rw [if_neg hb, if_neg hb3, hemb_val]
      by_cases h2 : (split3 x).2.1 = (split3 y).2.1
      · rw [if_pos h2]
        have hiff1 : x = y ↔ (equivQubits2 n).symm ((split3 x).1, (split3 x).2.2) =
            (equivQubits2 n).symm ((split3 y).1, (split3 y).2.2) := by
          constructor
          · intro h; subst h; rfl
          · intro h
            have h13 := (equivQubits2 n).symm.injective h
            exact (equivQubits3 n).injective (show split3 x = split3 y from Prod.ext ((Prod.mk.inj h13).1) (Prod.ext h2 ((Prod.mk.inj h13).2)))
        have hiff2 : y = swapBits (emb a) (emb b) x ↔
            (equivQubits2 n).symm ((split3 y).1, (split3 y).2.2) =
            swapBits a b ((equivQubits2 n).symm ((split3 x).1, (split3 x).2.2)) := by
          rw [← hsw13]
          constructor
          · intro h; subst h; rfl
          · intro h
            have h13 := (equivQubits2 n).symm.injective h
            exact (equivQubits3 n).injective (show split3 y = split3 (swapBits (emb a) (emb b) x) from Prod.ext ((Prod.mk.inj h13).1) (Prod.ext (h2.symm.trans hsw2.symm) ((Prod.mk.inj h13).2)))
        simp only [hiff1, hiff2]
      · rw [if_neg h2]
        have hne1 : x ≠ y := fun h => h2 (by subst h; rfl)
        have hne2 : y ≠ swapBits (emb a) (emb b) x := fun h => h2 (by rw [h, hsw2])
        simp [hne1, hne2]
    have hL1 : ∀ (As : List (Fin (2 * n))) (b : Fin (2 * n)) (v : ℂ),
        R_list1 (3 * n) (As.map emb) (emb b) v = liftQubits13 (R_list1 (2 * n) As b v) := by
      intro As
      induction As with
      | nil => intro b v; simp [R_list1, hone]
      | cons a As ih =>
        intro b v; simp only [List.map_cons, R_list1, hpair, ih, ← hmul]
    intro As Bs
    induction Bs with
    | nil => intro v; simp [R_list2, hone]
    | cons b Bs ih =>
      intro v; simp only [List.map_cons, R_list2, hL1, ih, ← hmul]
  have hm1 : (blockList (2 * n) 0 n (by omega)).map emb = blockList (3 * n) 0 n (by omega) := by
    simp only [blockList, List.map_map]
    apply List.map_congr_left; intro k _
    apply Fin.ext; simp [emb, k.isLt]
  have hm2 : (blockList (2 * n) n n (by omega)).map emb = blockList (3 * n) (2 * n) n (by omega) := by
    simp only [blockList, List.map_map]
    apply List.map_congr_left; intro k _
    apply Fin.ext; simp only [Function.comp_apply, emb]
    rw [if_neg (by omega)]; dsimp; omega
  rw [← hm1, ← hm2]
  exact h13 _ _ u

/-- **Physical Spin-`S` Yang–Baxter Equation on `V_S^{⊗3}`** for ALL `n : ℕ` and ALL `u, v : ℂ`! -/
theorem R_phys_ybe (n : ℕ) (u v : ℂ) :
    embed12 n (R_phys n (u - v)) * embed13 n (R_phys n u) * embed23 n (R_phys n v) =
    embed23 n (R_phys n v) * embed13 n (R_phys n u) * embed12 n (R_phys n (u - v)) := by
  let A := blockList (3 * n) 0 n (by omega)
  let B := blockList (3 * n) n n (by omega)
  let C := blockList (3 * n) (2 * n) n (by omega)
  let R12 := R_list2 (3 * n) A B (u - v)
  let R13 := R_list2 (3 * n) A C u
  let R23 := R_list2 (3 * n) B C v
  have hndA : A.Nodup := blockList_nodup _ _ _ _
  have hndB : B.Nodup := blockList_nodup _ _ _ _
  have hndC : C.Nodup := blockList_nodup _ _ _ _
  have hAB : ∀ a ∈ A, a ∉ B := fun a ha hb => by
    have h1 := (mem_blockList_iff _ a).mp ha
    have h2 := (mem_blockList_iff _ a).mp hb; omega
  have hAC : ∀ a ∈ A, a ∉ C := fun a ha hc => by
    have h1 := (mem_blockList_iff _ a).mp ha
    have h2 := (mem_blockList_iff _ a).mp hc; omega
  have hBC : ∀ b ∈ B, b ∉ C := fun b hb hc => by
    have h1 := (mem_blockList_iff _ b).mp hb
    have h2 := (mem_blockList_iff _ b).mp hc; omega
  have hybe := R_list2_ybe A B C hndA hndB hndC hAB hAC hBC (u - v) u
  have huv : u - (u - v) = v := by ring
  rw [huv] at hybe
  -- Helper: any matrix M preserving IsSymOn A, B, C satisfies (P * M * S = M * S) where P = S * Sᴴ
  let S := symIso3 n
  let P := S * Sᴴ
  have hS_sym : ∀ (q : Site3 n),
      IsSymOn (3 * n) A (fun x => S x q) ∧
      IsSymOn (3 * n) B (fun x => S x q) ∧
      IsSymOn (3 * n) C (fun x => S x q) := by
    intro q
    have hcol : ∀ (blk : List (Fin (3 * n))) (a a' : Fin (3 * n))
        (hpop : ∀ x : Qubits (3 * n),
          popcount (split3 (swapBits a a' x)).1 = popcount (split3 x).1 ∧
          popcount (split3 (swapBits a a' x)).2.1 = popcount (split3 x).2.1 ∧
          popcount (split3 (swapBits a a' x)).2.2 = popcount (split3 x).2.2),
        swapPair (3 * n) a a' *ᵥ (fun x => S x q) = fun x => S x q := by
      intro blk a a' hpop; ext x
      simp only [mulVec, dotProduct, swapPair, Matrix.of_apply]
      rw [Finset.sum_eq_single (swapBits a a' x)]
      · simp only [↓reduceIte, one_mul, S, symIso3, symIso, Matrix.of_apply]
        have hp := hpop x; rw [hp.1, hp.2.1, hp.2.2]
      · intro z _ hz; simp [hz]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    refine ⟨?_, ?_, ?_⟩
    · intro a ha a' ha'
      have ha_lt : a.val < n := by have := ((mem_blockList_iff _ a).mp ha).2; omega
      have ha'_lt : a'.val < n := by have := ((mem_blockList_iff _ a').mp ha').2; omega
      apply hcol A a a'; intro x
      have h1 : (split3 (swapBits a a' x)).1 = swapBits ⟨a.val, ha_lt⟩ ⟨a'.val, ha'_lt⟩ (split3 x).1 := by
        funext i; simp only [split3, swapBits]
        by_cases hia : (⟨i.val, by omega⟩ : Fin (3 * n)) = a
        · have hia' : i = ⟨a.val, ha_lt⟩ := Fin.ext (by simpa using congrArg Fin.val hia)
          rw [if_pos hia, if_pos hia']
        · have hia' : i ≠ ⟨a.val, ha_lt⟩ := fun h => hia (Fin.ext (by simpa using congrArg Fin.val h))
          rw [if_neg hia, if_neg hia']
          by_cases hib : (⟨i.val, by omega⟩ : Fin (3 * n)) = a'
          · have hib' : i = ⟨a'.val, ha'_lt⟩ := Fin.ext (by simpa using congrArg Fin.val hib)
            rw [if_pos hib, if_pos hib']
          · have hib' : i ≠ ⟨a'.val, ha'_lt⟩ := fun h => hib (Fin.ext (by simpa using congrArg Fin.val h))
            rw [if_neg hib, if_neg hib']
      have h2 : (split3 (swapBits a a' x)).2.1 = (split3 x).2.1 := by
        funext i; simp only [split3, swapBits]
        have h1 : (⟨n + i.val, by omega⟩ : Fin (3 * n)) ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨n + i.val, by omega⟩ : Fin (3 * n)) ≠ a' := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg h1, if_neg h2]
      have h3 : (split3 (swapBits a a' x)).2.2 = (split3 x).2.2 := by
        funext i; simp only [split3, swapBits]
        have h1 : (⟨2 * n + i.val, by omega⟩ : Fin (3 * n)) ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨2 * n + i.val, by omega⟩ : Fin (3 * n)) ≠ a' := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg h1, if_neg h2]
      rw [h1, h2, h3, popcount_swapBits]; exact ⟨rfl, rfl, rfl⟩
    · intro b hb b' hb'
      have hb_b := (mem_blockList_iff _ b).mp hb
      have hb'_b := (mem_blockList_iff _ b').mp hb'
      apply hcol B b b'; intro x
      have h1 : (split3 (swapBits b b' x)).1 = (split3 x).1 := by
        funext i; simp only [split3, swapBits]
        have h1 : (⟨i.val, by omega⟩ : Fin (3 * n)) ≠ b := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨i.val, by omega⟩ : Fin (3 * n)) ≠ b' := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg h1, if_neg h2]
      have h2 : (split3 (swapBits b b' x)).2.1 =
          swapBits ⟨b.val - n, by omega⟩ ⟨b'.val - n, by omega⟩ (split3 x).2.1 := by
        funext i; simp only [split3, swapBits]
        by_cases hia : (⟨n + i.val, by omega⟩ : Fin (3 * n)) = b
        · have hia' : i = ⟨b.val - n, by omega⟩ := Fin.ext (by have := congrArg Fin.val hia; dsimp only [Fin.val_mk] at this ⊢; omega)
          rw [if_pos hia, if_pos hia']; congr 1; exact Fin.ext (by dsimp only; omega)
        · have hia' : i ≠ ⟨b.val - n, by omega⟩ := fun h => hia (Fin.ext (by have := congrArg Fin.val h; dsimp only [Fin.val_mk] at this ⊢; omega))
          rw [if_neg hia, if_neg hia']
          by_cases hib : (⟨n + i.val, by omega⟩ : Fin (3 * n)) = b'
          · have hib' : i = ⟨b'.val - n, by omega⟩ := Fin.ext (by have := congrArg Fin.val hib; dsimp only [Fin.val_mk] at this ⊢; omega)
            rw [if_pos hib, if_pos hib']; congr 1; exact Fin.ext (by dsimp only; omega)
          · have hib' : i ≠ ⟨b'.val - n, by omega⟩ := fun h => hib (Fin.ext (by have := congrArg Fin.val h; dsimp only [Fin.val_mk] at this ⊢; omega))
            rw [if_neg hib, if_neg hib']
      have h3 : (split3 (swapBits b b' x)).2.2 = (split3 x).2.2 := by
        funext i; simp only [split3, swapBits]
        have h1 : (⟨2 * n + i.val, by omega⟩ : Fin (3 * n)) ≠ b := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨2 * n + i.val, by omega⟩ : Fin (3 * n)) ≠ b' := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg h1, if_neg h2]
      rw [h1, h2, h3, popcount_swapBits]; exact ⟨rfl, rfl, rfl⟩
    · intro c hc c' hc'
      have hc_b := (mem_blockList_iff _ c).mp hc
      have hc'_b := (mem_blockList_iff _ c').mp hc'
      apply hcol C c c'; intro x
      have h1 : (split3 (swapBits c c' x)).1 = (split3 x).1 := by
        funext i; simp only [split3, swapBits]
        have h1 : (⟨i.val, by omega⟩ : Fin (3 * n)) ≠ c := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨i.val, by omega⟩ : Fin (3 * n)) ≠ c' := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg h1, if_neg h2]
      have h2 : (split3 (swapBits c c' x)).2.1 = (split3 x).2.1 := by
        funext i; simp only [split3, swapBits]
        have h1 : (⟨n + i.val, by omega⟩ : Fin (3 * n)) ≠ c := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨n + i.val, by omega⟩ : Fin (3 * n)) ≠ c' := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg h1, if_neg h2]
      have h3 : (split3 (swapBits c c' x)).2.2 =
          swapBits ⟨c.val - 2 * n, by omega⟩ ⟨c'.val - 2 * n, by omega⟩ (split3 x).2.2 := by
        funext i; simp only [split3, swapBits]
        by_cases hia : (⟨2 * n + i.val, by omega⟩ : Fin (3 * n)) = c
        · have hia' : i = ⟨c.val - 2 * n, by omega⟩ := Fin.ext (by have := congrArg Fin.val hia; dsimp only [Fin.val_mk] at this ⊢; omega)
          rw [if_pos hia, if_pos hia']; congr 1; exact Fin.ext (by dsimp only; omega)
        · have hia' : i ≠ ⟨c.val - 2 * n, by omega⟩ := fun h => hia (Fin.ext (by have := congrArg Fin.val h; dsimp only [Fin.val_mk] at this ⊢; omega))
          rw [if_neg hia, if_neg hia']
          by_cases hib : (⟨2 * n + i.val, by omega⟩ : Fin (3 * n)) = c'
          · have hib' : i = ⟨c'.val - 2 * n, by omega⟩ := Fin.ext (by have := congrArg Fin.val hib; dsimp only [Fin.val_mk] at this ⊢; omega)
            rw [if_pos hib, if_pos hib']; congr 1; exact Fin.ext (by dsimp only; omega)
          · have hib' : i ≠ ⟨c'.val - 2 * n, by omega⟩ := fun h => hib (Fin.ext (by have := congrArg Fin.val h; dsimp only [Fin.val_mk] at this ⊢; omega))
            rw [if_neg hib, if_neg hib']
      rw [h1, h2, h3, popcount_swapBits]; exact ⟨rfl, rfl, rfl⟩
  -- Helper: R_list2 preserves IsSymOn on a disjoint third block D!
  have hpres_disj : ∀ (X Y D : List (Fin (3 * n))) (w : ℂ) (ψ : Qubits (3 * n) → ℂ),
      (∀ d ∈ D, d ∉ X) → (∀ d ∈ D, d ∉ Y) → IsSymOn (3 * n) D ψ →
      IsSymOn (3 * n) D (R_list2 (3 * n) X Y w *ᵥ ψ) := by
    intro X Y D w ψ hDX hDY hψ d hd d' hd'
    have hcomm : swapPair (3 * n) d d' * R_list2 (3 * n) X Y w =
        R_list2 (3 * n) X Y w * swapPair (3 * n) d d' := by
      have hcomm1 : ∀ (As : List (Fin (3 * n))) (b : Fin (3 * n)) (v : ℂ),
          (∀ a ∈ As, a ≠ d ∧ a ≠ d') → b ≠ d → b ≠ d' →
          swapPair (3 * n) d d' * R_list1 (3 * n) As b v =
          R_list1 (3 * n) As b v * swapPair (3 * n) d d' := by
        intro As
        induction As with
        | nil => intro b v _ _ _; simp [R_list1]
        | cons a As ih =>
          intro b v hAs hbd hbd'
          have ha := hAs a (by simp)
          have hAs' : ∀ x ∈ As, x ≠ d ∧ x ≠ d' := fun x hx => hAs x (List.mem_cons_of_mem a hx)
          simp only [R_list1, ← Matrix.mul_assoc]
          have hp : swapPair (3 * n) d d' * Rpair (3 * n) a b v =
              Rpair (3 * n) a b v * swapPair (3 * n) d d' := by
            simp only [Rpair, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
            rw [swapPair_comm_disjoint ha.1.symm hbd.symm ha.2.symm hbd'.symm]
          rw [hp, Matrix.mul_assoc, ih b (v + 1) hAs' hbd hbd', ← Matrix.mul_assoc]
      have hX : ∀ a ∈ X, a ≠ d ∧ a ≠ d' := fun a ha =>
        ⟨fun h => hDX d hd (h ▸ ha), fun h => hDX d' hd' (h ▸ ha)⟩
      induction Y generalizing w with
      | nil => simp [R_list2]
      | cons b Y ih =>
        have hbd : b ≠ d := fun h => hDY d hd (h ▸ List.mem_cons_self)
        have hbd' : b ≠ d' := fun h => hDY d' hd' (h ▸ List.mem_cons_self)
        have hDY' : ∀ e ∈ D, e ∉ Y := fun e he hmem => hDY e he (List.mem_cons_of_mem b hmem)
        simp only [R_list2, ← Matrix.mul_assoc]
        rw [ih (w - 1) hDY', Matrix.mul_assoc, hcomm1 X b w hX hbd hbd', ← Matrix.mul_assoc]
    rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, hψ d hd d' hd']
  -- Thus P * R_ij * S = R_ij * S for each of R12, R13, R23!
  have hP_pres : ∀ (M : Matrix (Qubits (3 * n)) (Qubits (3 * n)) ℂ),
      (∀ ψ, IsSymOn (3 * n) A ψ → IsSymOn (3 * n) B ψ → IsSymOn (3 * n) C ψ →
        IsSymOn (3 * n) A (M *ᵥ ψ) ∧ IsSymOn (3 * n) B (M *ᵥ ψ) ∧ IsSymOn (3 * n) C (M *ᵥ ψ)) →
      P * (M * S) = M * S := by
    intro M hM; ext x q
    have hcol : (P * (M * S)) *ᵥ Pi.single q 1 = (M * S) *ᵥ Pi.single q 1 := by
      rw [← mulVec_mulVec (Pi.single q 1) P (M * S), ← mulVec_mulVec (Pi.single q 1) M S]
      have hSq : S *ᵥ Pi.single q (1 : ℂ) = fun x => S x q := by
        ext z; simp [mulVec_single]
      rw [hSq]
      have hsym := hS_sym q
      have hMsym := hM (fun x => S x q) hsym.1 hsym.2.1 hsym.2.2
      exact symIso3_proj_fixes n (M *ᵥ fun x => S x q) hMsym.1 hMsym.2.1 hMsym.2.2
    have hx := congrFun hcol x
    simpa [mulVec_single] using hx
  have hR12_P : P * (R12 * S) = R12 * S := hP_pres R12 fun ψ hA hB hC =>
    ⟨R_list2_preserves_sym_A A B hndA hAB _ ψ hA,
     R_list2_preserves_sym_B A B hndA hndB hAB _ ψ hB,
     hpres_disj A B C _ ψ (fun c hc ha => hAC c ha hc) (fun c hc hb => hBC c hb hc) hC⟩
  have hR13_P : P * (R13 * S) = R13 * S := hP_pres R13 fun ψ hA hB hC =>
    ⟨R_list2_preserves_sym_A A C hndA hAC _ ψ hA,
     hpres_disj A C B _ ψ (fun b hb ha => hAB b ha hb) (fun b hb hc => hBC b hb hc) hB,
     R_list2_preserves_sym_B A C hndA hndC hAC _ ψ hC⟩
  have hR23_P : P * (R23 * S) = R23 * S := hP_pres R23 fun ψ hA hB hC =>
    ⟨hpres_disj B C A _ ψ (fun a ha hb => hAB a ha hb) (fun a ha hc => hAC a ha hc) hA,
     R_list2_preserves_sym_A B C hndB hBC _ ψ hB,
     R_list2_preserves_sym_B B C hndB hndC hBC _ ψ hC⟩
  have he12 : embed12 n (R_phys n (u - v)) = Sᴴ * R12 * S := by
    dsimp only [R_phys, R12, S]; rw [R_list2_eq_lift12, symIso3_conj_lift12]
  have he13 : embed13 n (R_phys n u) = Sᴴ * R13 * S := by
    dsimp only [R_phys, R13, S]; rw [R_list2_eq_lift13, symIso3_conj_lift13]
  have he23 : embed23 n (R_phys n v) = Sᴴ * R23 * S := by
    dsimp only [R_phys, R23, S]; rw [R_list2_eq_lift23, symIso3_conj_lift23]
  rw [he12, he13, he23]
  have hprod : ∀ (X Y Z : Matrix (Qubits (3 * n)) (Qubits (3 * n)) ℂ),
      P * (Y * S) = Y * S → P * (Z * S) = Z * S →
      (Sᴴ * X * S) * (Sᴴ * Y * S) * (Sᴴ * Z * S) = Sᴴ * (X * Y * Z) * S := by
    intro X Y Z hY hZ
    calc (Sᴴ * X * S) * (Sᴴ * Y * S) * (Sᴴ * Z * S)
        = Sᴴ * X * (P * (Y * S)) * (Sᴴ * Z * S) := by simp only [P, Matrix.mul_assoc]
      _ = Sᴴ * X * (Y * S) * (Sᴴ * Z * S) := by rw [hY]
      _ = Sᴴ * X * Y * (P * (Z * S)) := by simp only [P, Matrix.mul_assoc]
      _ = Sᴴ * X * Y * (Z * S) := by rw [hZ]
      _ = Sᴴ * (X * Y * Z) * S := by simp only [Matrix.mul_assoc]
  rw [hprod R12 R13 R23 hR13_P hR23_P, hprod R23 R13 R12 hR13_P hR12_P]; dsimp only [R12, R13, R23]; rw [hybe]

/-- **Braided Physical Spin-`S` Yang–Baxter Equation on `V_S^{⊗3}`** for ALL `n : ℕ` and ALL `u, v : ℂ`! -/
theorem R_braid_ybe (n : ℕ) (u v : ℂ) :
    embed12 n (R_braid n (u - v)) * embed23 n (R_braid n u) * embed12 n (R_braid n v) =
    embed23 n (R_braid n v) * embed12 n (R_braid n u) * embed23 n (R_braid n (u - v)) :=
  braided_ybe_of_ybe n (R_phys n) (R_phys_ybe n) u v

end AllSpin
