import OMAStatements.S_oeis_a254460

-- Credit: @sobrien032

namespace OMA.S_oeis_a254460_Proof

open OMA.S_oeis_a254460

-- Elementary identities in ZMod 2

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  revert x y h; decide

private lemma zmod2_three_eq {a b c : ZMod 2} (h : a + b + c = 0) : c = a + b := by
  revert a b c h; decide

private lemma zmod2_cancel_two (a b c : ZMod 2) : a + b + (c + b + a) = c := by
  revert a b c; decide

private lemma zmod2_eq_of_add_eq_zero_right {a x y : ZMod 2}
    (h1 : x + a = 0) (h2 : y + a = 0) : x = y := by
  revert a x y h1 h2; decide

-- 1D closed-neighborhood operator L and factorization of step

private def L (n : ℕ) (x : Fin n → ZMod 2) (i : Fin n) : ZMod 2 :=
  ∑ j : Fin n, if |(i.val : ℤ) - (j.val : ℤ)| ≤ 1 then x j else 0

private lemma L_add (n : ℕ) (x y : Fin n → ZMod 2) : L n (x + y) = L n x + L n y := by
  funext i
  simp only [L, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

private lemma L_smul (n : ℕ) (c : ZMod 2) (x : Fin n → ZMod 2) :
    L n (fun j => c * x j) = fun i => c * L n x i := by
  funext i
  simp only [L, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

private lemma sum_mul_L (n : ℕ) (x y : Fin n → ZMod 2) :
    ∑ i : Fin n, x i * L n y i = ∑ j : Fin n, L n x j * y j := by
  simp only [L, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [abs_sub_comm (i.val : ℤ) (j.val : ℤ)]
  split_ifs <;> ring

private lemma L_one (x : Fin 1 → ZMod 2) (i : Fin 1) : L 1 x i = x i := by
  fin_cases i
  simp [L]

private lemma L_at_zero {n : ℕ} (h2 : 2 ≤ n) (x : Fin n → ZMod 2) :
    L n x ⟨0, by omega⟩ = x ⟨0, by omega⟩ + x ⟨1, by omega⟩ := by
  unfold L
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : b ∈ Finset.univ.erase a := by
    simp [a, b, Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [← Finset.add_sum_erase _ _ hab]
  have hrest :
      ∑ j ∈ (Finset.univ.erase a).erase b,
        (if |((0 : ℕ) : ℤ) - (j.val : ℤ)| ≤ 1 then x j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne1 : j.val ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hne0 : j.val ≠ 0 :=
      fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
    have hgt : ¬ |((0 : ℕ) : ℤ) - (j.val : ℤ)| ≤ 1 := by
      rw [abs_le]
      omega
    exact if_neg hgt
  rw [hrest, add_zero]
  have ha : |((0 : ℕ) : ℤ) - (a.val : ℤ)| ≤ 1 := by rw [abs_le]; dsimp [a]; omega
  have hb : |((0 : ℕ) : ℤ) - (b.val : ℤ)| ≤ 1 := by rw [abs_le]; dsimp [b]; omega
  rw [if_pos ha, if_pos hb]

private lemma L_at_mid {n k : ℕ} (hk : k + 2 < n) (x : Fin n → ZMod 2) :
    L n x ⟨k + 1, by omega⟩ =
      x ⟨k, by omega⟩ + x ⟨k + 1, by omega⟩ + x ⟨k + 2, by omega⟩ := by
  unfold L
  let a : Fin n := ⟨k, by omega⟩
  let b : Fin n := ⟨k + 1, by omega⟩
  let c : Fin n := ⟨k + 2, by omega⟩
  have hb : b ∈ Finset.univ.erase a := by simp [a, b, Fin.ext_iff]
  have hc : c ∈ (Finset.univ.erase a).erase b := by simp [a, b, c, Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [← Finset.add_sum_erase _ _ hb]
  rw [← Finset.add_sum_erase _ _ hc]
  have hrest :
      ∑ j ∈ ((Finset.univ.erase a).erase b).erase c,
        (if |((k + 1 : ℕ) : ℤ) - (j.val : ℤ)| ≤ 1 then x j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne2 : j.val ≠ k + 2 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hj1 := (Finset.mem_erase.mp hj).2
    have hne1 : j.val ≠ k + 1 := fun h => (Finset.mem_erase.mp hj1).1 (Fin.ext h)
    have hne0 : j.val ≠ k := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj1).2).1 (Fin.ext h)
    have hgt : ¬ |((k + 1 : ℕ) : ℤ) - (j.val : ℤ)| ≤ 1 := by
      rw [abs_le]
      omega
    exact if_neg hgt
  rw [hrest, add_zero]
  have ha : |((k + 1 : ℕ) : ℤ) - (a.val : ℤ)| ≤ 1 := by rw [abs_le]; dsimp [a]; omega
  have hb' : |((k + 1 : ℕ) : ℤ) - (b.val : ℤ)| ≤ 1 := by rw [abs_le]; dsimp [b]; omega
  have hc' : |((k + 1 : ℕ) : ℤ) - (c.val : ℤ)| ≤ 1 := by rw [abs_le]; dsimp [c]; omega
  rw [if_pos ha, if_pos hb', if_pos hc', add_assoc]

private lemma L_at_last {n : ℕ} (h2 : 2 ≤ n) (x : Fin n → ZMod 2) :
    L n x ⟨n - 1, by omega⟩ = x ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩ := by
  unfold L
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : b ∈ Finset.univ.erase a := by simp [a, b, Fin.ext_iff]; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [← Finset.add_sum_erase _ _ hab]
  have hrest :
      ∑ j ∈ (Finset.univ.erase a).erase b,
        (if |((n - 1 : ℕ) : ℤ) - (j.val : ℤ)| ≤ 1 then x j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne1 : j.val ≠ n - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hne0 : j.val ≠ n - 2 :=
      fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
    have hlt := j.isLt
    have hgt : ¬ |((n - 1 : ℕ) : ℤ) - (j.val : ℤ)| ≤ 1 := by
      rw [abs_le]
      omega
    exact if_neg hgt
  rw [hrest, add_zero]
  have ha : |((n - 1 : ℕ) : ℤ) - (a.val : ℤ)| ≤ 1 := by rw [abs_le]; dsimp [a]; omega
  have hb : |((n - 1 : ℕ) : ℤ) - (b.val : ℤ)| ≤ 1 := by rw [abs_le]; dsimp [b]; omega
  rw [if_pos ha, if_pos hb]

private lemma step_eq_sum (n : ℕ) (s : Fin n × Fin n → ZMod 2) (i j : Fin n) :
    step n s (i, j) =
      ∑ i' : Fin n, ∑ j' : Fin n,
        if |(i.val : ℤ) - (i'.val : ℤ)| ≤ 1 ∧ |(j.val : ℤ) - (j'.val : ℤ)| ≤ 1 then
          s (i', j')
        else 0 := by
  classical
  have hnotmem : (i, j) ∉ (gridGraph n).neighborFinset (i, j) := by
    rw [SimpleGraph.mem_neighborFinset]
    exact (gridGraph n).loopless.irrefl (i, j)
  have hset :
      insert (i, j) ((gridGraph n).neighborFinset (i, j)) =
        Finset.univ.filter fun w : Fin n × Fin n =>
          |(i.val : ℤ) - (w.1.val : ℤ)| ≤ 1 ∧ |(j.val : ℤ) - (w.2.val : ℤ)| ≤ 1 := by
    ext w
    rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, gridGraph]
    constructor
    · rintro (rfl | ⟨_, h1, h2⟩)
      · simp
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hw : w = (i, j)
      · exact Or.inl hw
      · exact Or.inr ⟨Ne.symm hw, h1, h2⟩
  unfold step
  rw [← Finset.sum_insert hnotmem, hset, Finset.sum_filter, Fintype.sum_prod_type]

private def rowL (n : ℕ) (s : Fin n × Fin n → ZMod 2) (i j : Fin n) : ZMod 2 :=
  L n (fun j' => s (i, j')) j

private lemma step_eq_L_rowL (n : ℕ) (s : Fin n × Fin n → ZMod 2) (i j : Fin n) :
    step n s (i, j) = L n (fun i' => rowL n s i' j) i := by
  rw [step_eq_sum]
  simp only [L, rowL]
  refine Finset.sum_congr rfl fun i' _ => ?_
  split_ifs with h <;> simp [h]

private lemma step_add (n : ℕ) (s t : Fin n × Fin n → ZMod 2) :
    step n (s + t) = step n s + step n t := by
  funext ⟨i, j⟩
  rw [Pi.add_apply, step_eq_L_rowL, step_eq_L_rowL, step_eq_L_rowL]
  have hrow : (fun i' => rowL n (s + t) i' j) =
      (fun i' => rowL n s i' j) + (fun i' => rowL n t i' j) := by
    funext i'
    change L n ((fun j' => s (i', j')) + (fun j' => t (i', j'))) j =
      L n (fun j' => s (i', j')) j + L n (fun j' => t (i', j')) j
    rw [L_add]
    rfl
  rw [hrow, L_add, Pi.add_apply]

private lemma step_rankOne (n : ℕ) (u v : Fin n → ZMod 2) :
    step n (fun p => u p.1 * v p.2) = fun p => L n u p.1 * L n v p.2 := by
  funext ⟨i, j⟩
  rw [step_eq_L_rowL]
  have hrow : (fun i' => rowL n (fun p => u p.1 * v p.2) i' j) =
      fun i' => L n v j * u i' := by
    funext i'
    simp only [rowL]
    rw [congr_fun (L_smul n (u i') v) j, mul_comm]
  rw [hrow, congr_fun (L_smul n (L n v j) u) i, mul_comm]

-- Exact kernel of L n

private def w (n : ℕ) (i : Fin n) : ZMod 2 :=
  if i.val % 3 = 2 then 0 else 1

private lemma w_rec {n m : ℕ} (hm : m + 2 < n) :
    w n ⟨m, by omega⟩ + w n ⟨m + 1, by omega⟩ = w n ⟨m + 2, hm⟩ := by
  simp only [w]
  have h : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases h with h0 | h1 | h2
  · have h1' : (m + 1) % 3 = 1 := by omega
    have h2' : (m + 2) % 3 = 2 := by omega
    simp [h0, h1', h2', zmod2_add_self]
  · have h1' : (m + 1) % 3 = 2 := by omega
    have h2' : (m + 2) % 3 = 0 := by omega
    simp [h1, h1', h2']
  · have h1' : (m + 1) % 3 = 0 := by omega
    have h2' : (m + 2) % 3 = 1 := by omega
    simp [h2, h1', h2']

private lemma ker_L_eq_mul_w {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ZMod 2}
    (hx : L n x = 0) (i : Fin n) : x i = x ⟨0, hn⟩ * w n i := by
  suffices h : ∀ k (hk : k < n), x ⟨k, hk⟩ = x ⟨0, hn⟩ * w n ⟨k, hk⟩ from
    h i.val i.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 =>
      simp [w]
    | 1 =>
      have h2 : 2 ≤ n := by omega
      have h0 := congr_fun hx ⟨0, hn⟩
      rw [L_at_zero h2] at h0
      simp only [Pi.zero_apply] at h0
      have h10 : x ⟨1, hk⟩ = x ⟨0, hn⟩ := (zmod2_eq_of_add_eq_zero h0).symm
      simp [w, h10]
    | m + 2 =>
      have hmid := congr_fun hx ⟨m + 1, by omega⟩
      rw [L_at_mid hk] at hmid
      simp only [Pi.zero_apply] at hmid
      have hrec : x ⟨m + 2, hk⟩ = x ⟨m, by omega⟩ + x ⟨m + 1, by omega⟩ :=
        zmod2_three_eq hmid
      rw [hrec, ih m (by omega) (by omega), ih (m + 1) (by omega) (by omega), ← mul_add, w_rec hk]

private lemma ker_L_eq_zero {n : ℕ} (hn : 1 ≤ n) (hmod : n % 3 = 0 ∨ n % 3 = 1)
    {x : Fin n → ZMod 2} (hx : L n x = 0) : x = 0 := by
  have hx0 : x ⟨0, hn⟩ = 0 := by
    by_cases hn1 : n = 1
    · subst hn1
      have h0 := congr_fun hx ⟨0, by omega⟩
      simpa [L_one] using h0
    · have h2 : 2 ≤ n := by omega
      have hlast := congr_fun hx ⟨n - 1, by omega⟩
      rw [L_at_last h2] at hlast
      simp only [Pi.zero_apply] at hlast
      rw [ker_L_eq_mul_w hn hx ⟨n - 2, by omega⟩, ker_L_eq_mul_w hn hx ⟨n - 1, by omega⟩,
        ← mul_add] at hlast
      have hw1 : w n ⟨n - 2, by omega⟩ + w n ⟨n - 1, by omega⟩ = 1 := by
        simp only [w]
        rcases hmod with h0 | h1
        · have ha : (n - 2) % 3 = 1 := by omega
          have hb : (n - 1) % 3 = 2 := by omega
          simp [ha, hb]
        · have ha : (n - 2) % 3 = 2 := by omega
          have hb : (n - 1) % 3 = 0 := by omega
          simp [ha, hb]
      simpa [hw1] using hlast
  funext i
  rw [ker_L_eq_mul_w hn hx i, hx0, zero_mul]
  rfl

private lemma case_mod_0_or_1 {n : ℕ} (hn : 1 ≤ n) (hmod : n % 3 = 0 ∨ n % 3 = 1) :
    a n = 1 := by
  have hinj : Function.Injective (step n) := by
    intro s₁ s₂ hst
    have hdiff : step n (s₁ + s₂) = 0 := by
      rw [step_add, hst]
      funext p
      exact zmod2_add_self _
    have hrow0 : ∀ i j : Fin n, rowL n (s₁ + s₂) i j = 0 := by
      intro i j
      have hcol : L n (fun i' => rowL n (s₁ + s₂) i' j) = 0 := by
        funext i'
        rw [← step_eq_L_rowL, hdiff]
        rfl
      exact congr_fun (ker_L_eq_zero hn hmod hcol) i
    funext ⟨i, j⟩
    have hrow : L n (fun j' => (s₁ + s₂) (i, j')) = 0 := by
      funext j'
      exact hrow0 i j'
    have h0 : s₁ (i, j) + s₂ (i, j) = 0 := congr_fun (ker_L_eq_zero hn hmod hrow) j
    exact zmod2_eq_of_add_eq_zero h0
  have hbij : Function.Bijective (step n) := Finite.injective_iff_bijective.mp hinj
  rcases hbij.2 (fun _ => 1) with ⟨s₀, hs₀⟩
  classical
  have hfilt : (Finset.univ.filter fun s : Fin n × Fin n → ZMod 2 => step n s = fun _ => 1) =
      {s₀} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hs
      exact hinj (hs.trans hs₀.symm)
    · rintro rfl
      exact hs₀
  unfold a
  convert congr_arg Finset.card hfilt
  simp

-- Case n % 3 = 2: explicit predecessor, right inverse phi, and bijection

private lemma L_w {n : ℕ} (hmod : n % 3 = 2) : L n (w n) = 0 := by
  have h2 : 2 ≤ n := by omega
  funext i
  have hilt := i.isLt
  simp only [Pi.zero_apply]
  by_cases hi0 : i.val = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi, L_at_zero h2]
    simp [w, zmod2_add_self]
  · by_cases hil : i.val = n - 1
    · have hi : i = ⟨n - 1, by omega⟩ := Fin.ext hil
      rw [hi, L_at_last h2]
      simp only [w]
      have ha : (n - 2) % 3 = 0 := by omega
      have hb : (n - 1) % 3 = 1 := by omega
      simp [ha, hb, zmod2_add_self]
    · have hk : (i.val - 1) + 2 < n := by omega
      have hi : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, L_at_mid hk, w_rec hk, zmod2_add_self]

private def v (n : ℕ) (i : Fin n) : ZMod 2 :=
  if i.val % 3 = 0 then 1 else 0

private lemma L_v {n : ℕ} (hmod : n % 3 = 2) : L n (v n) = fun _ => 1 := by
  have h2 : 2 ≤ n := by omega
  funext i
  have hilt := i.isLt
  by_cases hi0 : i.val = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi, L_at_zero h2]
    simp [v]
  · by_cases hil : i.val = n - 1
    · have hi : i = ⟨n - 1, by omega⟩ := Fin.ext hil
      rw [hi, L_at_last h2]
      simp only [v]
      have ha : (n - 2) % 3 = 0 := by omega
      have hb : (n - 1) % 3 = 1 := by omega
      simp [ha, hb]
    · set k := i.val - 1
      have hk : k + 2 < n := by omega
      have hi : i = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, L_at_mid hk]
      simp only [v]
      have h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases h with h0 | h1 | h2'
      · have h1' : (k + 1) % 3 = 1 := by omega
        have h2'' : (k + 2) % 3 = 2 := by omega
        simp [h0, h1', h2'']
      · have h1' : (k + 1) % 3 = 2 := by omega
        have h2'' : (k + 2) % 3 = 0 := by omega
        simp [h1, h1', h2'']
      · have h1' : (k + 1) % 3 = 0 := by omega
        have h2'' : (k + 2) % 3 = 1 := by omega
        simp [h2', h1', h2'']

private def sStar (n : ℕ) : Fin n × Fin n → ZMod 2 :=
  fun p => v n p.1 * v n p.2

private lemma step_sStar {n : ℕ} (hmod : n % 3 = 2) :
    step n (sStar n) = fun _ => 1 := by
  unfold sStar
  rw [step_rankOne, L_v hmod]
  funext p
  simp

private lemma sum_w_mul_L {n : ℕ} (hmod : n % 3 = 2) (x : Fin n → ZMod 2) :
    ∑ i : Fin n, w n i * L n x i = 0 := by
  rw [sum_mul_L, L_w hmod]
  simp

private def solveAux (n : ℕ) (y : Fin n → ZMod 2) : ℕ → ZMod 2
  | 0 => 0
  | 1 => if h : 0 < n then y ⟨0, h⟩ else 0
  | k + 2 =>
      (if h : k + 1 < n then y ⟨k + 1, h⟩ else 0) + solveAux n y (k + 1) + solveAux n y k

private def phi (n : ℕ) (y : Fin n → ZMod 2) (i : Fin n) : ZMod 2 :=
  solveAux n y i.val

private lemma phi_at_zero {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ZMod 2) :
    phi n y ⟨0, hn⟩ = 0 := rfl

private lemma L_phi_lt {n : ℕ} (h2 : 2 ≤ n) (y : Fin n → ZMod 2)
    (i : Fin n) (hi : i.val < n - 1) : L n (phi n y) i = y i := by
  by_cases hi0 : i.val = 0
  · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hieq, L_at_zero h2]
    simp [phi, solveAux, (by omega : 0 < n)]
  · set k := i.val - 1
    have hk : k + 2 < n := by omega
    have hieq : i = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hieq, L_at_mid hk]
    simp only [phi, solveAux, (by omega : k + 1 < n), dite_true]
    exact zmod2_cancel_two (solveAux n y k) (solveAux n y (k + 1)) (y ⟨k + 1, by omega⟩)

private lemma L_phi {n : ℕ} (hmod : n % 3 = 2) {y : Fin n → ZMod 2}
    (hy : ∑ i : Fin n, w n i * y i = 0) : L n (phi n y) = y := by
  have h2 : 2 ≤ n := by omega
  funext i
  have hilt := i.isLt
  by_cases hi : i.val < n - 1
  · exact L_phi_lt h2 y i hi
  · let last : Fin n := ⟨n - 1, by omega⟩
    have hieq : i = last := Fin.ext (by dsimp [last]; omega)
    rw [hieq]
    have hL0 : ∑ j : Fin n, w n j * L n (phi n y) j = 0 := sum_w_mul_L hmod (phi n y)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)] at hL0 hy
    have herase :
        ∑ j ∈ Finset.univ.erase last, w n j * L n (phi n y) j =
          ∑ j ∈ Finset.univ.erase last, w n j * y j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjne : j ≠ last := (Finset.mem_erase.mp hj).1
      have hjlt : j.val < n - 1 := by
        have := j.isLt
        have : j.val ≠ n - 1 := fun h => hjne (Fin.ext h)
        omega
      rw [L_phi_lt h2 y j hjlt]
    rw [herase] at hL0
    have hwlast : w n last = 1 := by
      simp only [w, last]
      have : (n - 1) % 3 = 1 := by omega
      simp [this]
    rw [hwlast, one_mul] at hL0 hy
    exact zmod2_eq_of_add_eq_zero_right hL0 hy

private lemma eq_of_L_eq_and_zero_eq {n : ℕ} (hn : 1 ≤ n) {x₁ x₂ : Fin n → ZMod 2}
    (hL : L n x₁ = L n x₂) (h0 : x₁ ⟨0, hn⟩ = x₂ ⟨0, hn⟩) : x₁ = x₂ := by
  have hdiff : L n (x₁ + x₂) = 0 := by
    rw [L_add, hL]
    funext i
    exact zmod2_add_self _
  funext i
  have hker := ker_L_eq_mul_w hn hdiff i
  have hzero : (x₁ + x₂) ⟨0, hn⟩ = 0 := by
    simp [Pi.add_apply, h0, zmod2_add_self]
  rw [hzero, zero_mul] at hker
  exact zmod2_eq_of_add_eq_zero hker

private def extend (n : ℕ) (c' : Fin (n - 1) → ZMod 2) (j : Fin n) : ZMod 2 :=
  if hj : j.val = 0 then
    ∑ k : Fin (n - 1), w n ⟨k.val + 1, by have := k.isLt; have := j.isLt; omega⟩ * c' k
  else
    c' ⟨j.val - 1, by have := j.isLt; omega⟩

private lemma sum_erase_zero_eq {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ZMod 2) :
    ∑ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), f j =
      ∑ k : Fin (n - 1), f ⟨k.val + 1, by have := k.isLt; omega⟩ := by
  refine Finset.sum_bij (fun j hj => ⟨j.val - 1, by
      have hne : j ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hj).1
      have : j.val ≠ 0 := fun h => hne (Fin.ext h)
      have := j.isLt
      omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ hj₁ j₂ hj₂ h
    have h1 : j₁.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hj₁).1 (Fin.ext h0)
    have h2 : j₂.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hj₂).1 (Fin.ext h0)
    have hval : j₁.val - 1 = j₂.val - 1 := congr_arg Fin.val h
    exact Fin.ext (by omega)
  · intro k _
    refine ⟨⟨k.val + 1, by have := k.isLt; omega⟩, ?_, Fin.ext (by simp)⟩
    simp [Fin.ext_iff]
  · intro j hj
    have h1 : j.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    congr 1
    exact Fin.ext (by dsimp; omega)

private lemma sum_w_mul_extend {n : ℕ} (hn : 1 ≤ n) (c' : Fin (n - 1) → ZMod 2) :
    ∑ j : Fin n, w n j * extend n c' j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  rw [sum_erase_zero_eq hn]
  have hw0 : w n ⟨0, hn⟩ = 1 := by simp [w]
  have he0 : extend n c' ⟨0, hn⟩ =
      ∑ k : Fin (n - 1), w n ⟨k.val + 1, by have := k.isLt; omega⟩ * c' k := by
    simp [extend]
  have herase :
      ∑ k : Fin (n - 1),
          w n ⟨k.val + 1, by have := k.isLt; omega⟩ *
            extend n c' ⟨k.val + 1, by have := k.isLt; omega⟩ =
        ∑ k : Fin (n - 1), w n ⟨k.val + 1, by have := k.isLt; omega⟩ * c' k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [extend]
  rw [hw0, one_mul, he0, herase]
  exact zmod2_add_self _

private lemma extend_tail_eq {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ZMod 2}
    (hc : ∑ j : Fin n, w n j * c j = 0) :
    extend n (fun k => c ⟨k.val + 1, by have := k.isLt; omega⟩) = c := by
  funext j
  by_cases hj : j.val = 0
  · have hjeq : j = ⟨0, hn⟩ := Fin.ext hj
    rw [hjeq]
    simp only [extend, ↓reduceDIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)), sum_erase_zero_eq hn] at hc
    have hw0 : w n ⟨0, hn⟩ = 1 := by simp [w]
    rw [hw0, one_mul] at hc
    exact (zmod2_eq_of_add_eq_zero hc).symm
  · simp only [extend, hj, ↓reduceDIte]
    congr 1
    exact Fin.ext (by dsimp; omega)

private def toKer (n : ℕ) (p : (Fin (n - 1) → ZMod 2) × (Fin n → ZMod 2)) :
    Fin n × Fin n → ZMod 2 :=
  fun ij => w n ij.1 * phi n (extend n p.1) ij.2 + p.2 ij.1 * w n ij.2

private lemma rowL_toKer {n : ℕ} (hmod : n % 3 = 2)
    (p : (Fin (n - 1) → ZMod 2) × (Fin n → ZMod 2)) (i j : Fin n) :
    rowL n (toKer n p) i j = w n i * extend n p.1 j := by
  have hn : 1 ≤ n := by omega
  unfold rowL toKer
  have hfn :
      (fun j' => w n i * phi n (extend n p.1) j' + p.2 i * w n j') =
        (fun j' => w n i * phi n (extend n p.1) j') + (fun j' => p.2 i * w n j') := rfl
  rw [hfn, L_add, Pi.add_apply, congr_fun (L_smul n (w n i) _) j,
    congr_fun (L_smul n (p.2 i) (w n)) j, L_phi hmod (sum_w_mul_extend hn p.1), L_w hmod]
  simp

private lemma step_toKer {n : ℕ} (hmod : n % 3 = 2)
    (p : (Fin (n - 1) → ZMod 2) × (Fin n → ZMod 2)) :
    step n (toKer n p) = 0 := by
  funext ⟨i, j⟩
  rw [step_eq_L_rowL]
  have hrow : (fun i' => rowL n (toKer n p) i' j) = fun i' => extend n p.1 j * w n i' := by
    funext i'
    rw [rowL_toKer hmod, mul_comm]
  rw [hrow, congr_fun (L_smul n (extend n p.1 j) (w n)) i, L_w hmod]
  simp

private def fromKer (n : ℕ) (hn : 1 ≤ n) (s : Fin n × Fin n → ZMod 2) :
    (Fin (n - 1) → ZMod 2) × (Fin n → ZMod 2) :=
  (fun k => rowL n s ⟨0, hn⟩ ⟨k.val + 1, by have := k.isLt; omega⟩, fun i => s (i, ⟨0, hn⟩))

private lemma fromKer_toKer {n : ℕ} (hmod : n % 3 = 2) (hn : 1 ≤ n)
    (p : (Fin (n - 1) → ZMod 2) × (Fin n → ZMod 2)) :
    fromKer n hn (toKer n p) = p := by
  refine Prod.ext (funext fun k => ?_) (funext fun i => ?_)
  · simp only [fromKer, rowL_toKer hmod]
    have hw0 : w n ⟨0, hn⟩ = 1 := by simp [w]
    simp [hw0, extend]
  · simp only [fromKer, toKer, phi_at_zero hn]
    have hw0 : w n ⟨0, hn⟩ = 1 := by simp [w]
    simp [hw0]

private lemma toKer_fromKer {n : ℕ} (hmod : n % 3 = 2) (hn : 1 ≤ n)
    {s : Fin n × Fin n → ZMod 2} (hs : step n s = 0) :
    toKer n (fromKer n hn s) = s := by
  let c : Fin n → ZMod 2 := fun j => rowL n s ⟨0, hn⟩ j
  have hc_orth : ∑ j : Fin n, w n j * c j = 0 := sum_w_mul_L hmod (fun j' => s (⟨0, hn⟩, j'))
  have hext : extend n (fromKer n hn s).1 = c := extend_tail_eq hn hc_orth
  have hrow_eq : ∀ i j : Fin n, rowL n s i j = w n i * c j := by
    intro i j
    have hcol : L n (fun i' => rowL n s i' j) = 0 := by
      funext i'
      rw [← step_eq_L_rowL, hs]
      rfl
    have hk := ker_L_eq_mul_w hn hcol i
    simpa [c, mul_comm] using hk
  funext ⟨i, j⟩
  have hLrow : L n (fun j' => toKer n (fromKer n hn s) (i, j')) = L n (fun j' => s (i, j')) := by
    funext j'
    change rowL n (toKer n (fromKer n hn s)) i j' = rowL n s i j'
    rw [rowL_toKer hmod, hext, hrow_eq]
  have h0row : toKer n (fromKer n hn s) (i, ⟨0, hn⟩) = s (i, ⟨0, hn⟩) := by
    simp only [toKer, fromKer, phi_at_zero hn]
    have hw0 : w n ⟨0, hn⟩ = 1 := by simp [w]
    simp [hw0]
  exact congr_fun (eq_of_L_eq_and_zero_eq hn hLrow h0row) j

private lemma case_mod_2 {n : ℕ} (hmod : n % 3 = 2) : a n = 2 ^ (2 * n - 1) := by
  have hn : 1 ≤ n := by omega
  let e1 : { s : Fin n × Fin n → ZMod 2 // step n s = fun _ => 1 } ≃
      { s : Fin n × Fin n → ZMod 2 // step n s = 0 } :=
    { toFun := fun ⟨s, hs⟩ =>
        ⟨s + sStar n, by
          rw [step_add, hs, step_sStar hmod]
          funext p
          exact zmod2_add_self 1⟩
      invFun := fun ⟨s, hs⟩ =>
        ⟨s + sStar n, by
          rw [step_add, hs, step_sStar hmod]
          funext p
          simp⟩
      left_inv := fun ⟨s, _⟩ => by
        ext p
        simp [Pi.add_apply, add_assoc, zmod2_add_self]
      right_inv := fun ⟨s, _⟩ => by
        ext p
        simp [Pi.add_apply, add_assoc, zmod2_add_self] }
  let e2 : ((Fin (n - 1) → ZMod 2) × (Fin n → ZMod 2)) ≃
      { s : Fin n × Fin n → ZMod 2 // step n s = 0 } :=
    { toFun := fun p => ⟨toKer n p, step_toKer hmod p⟩
      invFun := fun ⟨s, _⟩ => fromKer n hn s
      left_inv := fun p => fromKer_toKer hmod hn p
      right_inv := fun ⟨s, hs⟩ => Subtype.ext (toKer_fromKer hmod hn hs) }
  classical
  have ha : a n = Fintype.card { s : Fin n × Fin n → ZMod 2 // step n s = fun _ => 1 } := by
    unfold a
    rw [Fintype.card_subtype]
  rw [ha, Fintype.card_congr (e1.trans e2.symm), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_add]
  congr 1
  omega

private lemma solution :
    ∀ n : ℕ, 1 ≤ n →
      ((n % 3 = 0 ∨ n % 3 = 1) → a n = 1) ∧
      (n % 3 = 2 → a n = 2 ^ (2 * n - 1)) := by
  intro n hn
  exact ⟨fun h => case_mod_0_or_1 hn h, fun h => case_mod_2 h⟩

end OMA.S_oeis_a254460_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a254460.main :=
  OMA.S_oeis_a254460_Proof.solution
