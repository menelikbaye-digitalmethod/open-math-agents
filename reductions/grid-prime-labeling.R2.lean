import OMAStatements.S_grid_prime_labeling

/-!
Let n be a positive multiple of six with p = n+1 prime. The 4 × n grid
has a prime labeling. Rotate the consecutive block in row r by r places,
then interchange 1 with p and 3 with 3p. Most edges now have difference
one or p. The transpositions separate the multiples of p in the last
column. The row seams account for the divisibility condition on n.
-/
namespace OMA.R_grid_prime_labeling_R2

open OMA.S_grid_prime_labeling

lemma ordinary_gap {a p : ℕ} (hp : p.Prime) (lo : 0 < a) (hi : a < 4*p)
    (h1 : a ≠ p) (h2 : a ≠ 2*p) (h3 : a ≠ 3*p) : a.Coprime (a+p) := by
  rw [Nat.coprime_self_add_right, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  rintro ⟨z, hz⟩
  have hz4 : z < 4 := by
    by_contra! hh
    have := Nat.mul_le_mul_left p hh
    omega
  interval_cases z <;> simp_all [Nat.mul_comm]

lemma exceptional_pairs {n : ℕ} (hn : n % 6 = 0) :
    (n+1).Coprime 2 ∧ (2:ℕ).Coprime (3*(n+1)) ∧ (3*(n+1)).Coprime 4 ∧
    (3*(n+1)).Coprime (n+1+3) ∧ (3*n).Coprime (2*n+1) ∧
    (2*(n+1)).Coprime 3 ∧ (4*n).Coprime (3*n+1) ∧ (3*n+2).Coprime 3 := by
  have oddTwo (x : ℕ) (h : x % 2 = 1) : (2:ℕ).Coprime x :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have oddFour (x : ℕ) (h : x % 2 = 1) : (4:ℕ).Coprime x :=
    (oddTwo x h).pow_left 2
  have noThree (x : ℕ) (h : x % 3 ≠ 0) : (3:ℕ).Coprime x :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  refine ⟨(oddTwo _ (by omega)).symm, oddTwo _ (by omega),
    (oddFour _ (by omega)).symm, ?_, ?_, (noThree _ (by omega)).symm,
    ?_, (noThree _ (by omega)).symm⟩
  · apply Nat.Coprime.mul_left (noThree _ (by omega))
    simpa using (noThree (n+1) (by omega)).symm
  · apply Nat.Coprime.mul_left (noThree _ (by omega))
    simp
  · apply Nat.Coprime.mul_left (oddFour _ (by omega))
    simp

lemma edge_classification {n a b : ℕ} (hn : n % 6 = 0) (hp : (n+1).Prime)
    (h : a = 1 ∨ b = 1 ∨ b = a+1 ∨ a = b+1 ∨
      (b = a+(n+1) ∧ 0 < a ∧ a < 4*(n+1) ∧ a ≠ n+1 ∧ a ≠ 2*(n+1) ∧ a ≠ 3*(n+1)) ∨
      (a = n+1 ∧ b = 2) ∨ (a = 2 ∧ b = 3*(n+1)) ∨ (a = 3*(n+1) ∧ b = 4) ∨
      (a = 3*(n+1) ∧ b = n+1+3) ∨ (a = 3*n ∧ b = 2*n+1) ∨
      (a = 2*(n+1) ∧ b = 3) ∨ (a = 4*n ∧ b = 3*n+1) ∨ (a = 3*n+2 ∧ b = 3)) :
    a.Coprime b := by
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8⟩ := exceptional_pairs hn
  rcases h with rfl | rfl | rfl | rfl | ⟨rfl,hl,hu,h1,h2,h3⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | assumption | solve | simp | exact ordinary_gap hp hl hu h1 h2 h3

set_option maxHeartbeats 3000000 in
lemma rotated_edges {n : ℕ} (hsize : 6 ≤ n) (hn : n % 6 = 0) (hp : (n+1).Prime) :
    let value (r c : ℕ) :=
      if r = 0 then (if c = 0 then n+1 else if c = 2 then 3*(n+1) else c+1)
      else if c+1 = n ∧ r = 1 then 1
      else if c+1 = n ∧ r = 3 then 3
      else if c+r < n then r*(n+1)+c+1 else r*(n+1)+c+1-n
    ∀ r c s d : ℕ, r < 4 → s < 4 → c < n → d < n →
      (s = r ∧ d = c+1 ∨ s = r+1 ∧ d = c) → (value r c).Coprime (value s d) := by
  dsimp only
  intro r c s d hr hs hc hd h
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> subst s <;> subst d <;> interval_cases r <;>
    simp only [Nat.reduceAdd, Nat.reduceEqDiff, Nat.zero_add, Nat.add_zero,
      zero_mul, one_mul, and_true, and_false, if_true, if_false] <;>
    split_ifs <;> apply edge_classification hn hp <;> omega

lemma four_rows {n : ℕ} (hsize : 6 ≤ n) (hn : n % 6 = 0) (hp : (n+1).Prime) :
    ∃ f : Fin 4 × Fin n ≃ Fin (4*n), ∀ x y, gridAdj 4 n x y →
      ((f x).val+1).Coprime ((f y).val+1) := by
  let shear := Equiv.prodShear (Equiv.refl (Fin 4))
    (fun i : Fin 4 => finCycle (⟨i.val, by have := i.isLt; omega⟩ : Fin n))
  let base : Fin 4 × Fin n ≃ Fin (4*n) := shear.trans finProdFinEquiv
  let A : Fin (4*n) := ⟨0, by omega⟩
  let B : Fin (4*n) := ⟨n, by omega⟩
  let C : Fin (4*n) := ⟨2, by omega⟩
  let D : Fin (4*n) := ⟨3*n+2, by omega⟩
  let swap := (Equiv.swap A B).trans (Equiv.swap C D)
  let f := base.trans swap
  let value (r c : ℕ) :=
    if r = 0 then (if c = 0 then n+1 else if c = 2 then 3*(n+1) else c+1)
    else if c+1 = n ∧ r = 1 then 1
    else if c+1 = n ∧ r = 3 then 3
    else if c+r < n then r*(n+1)+c+1 else r*(n+1)+c+1-n
  have transposed (z : Fin (4*n)) :
      (swap z).val = (if z.val = 0 then n else if z.val = n then 0
        else if z.val = 2 then 3*n+2 else if z.val = 3*n+2 then 2 else z.val) := by
    simp only [swap, Equiv.trans_apply, Equiv.swap_apply_def, Fin.ext_iff, A, B, C, D]
    split_ifs <;> simp only [Fin.val_mk] at * <;> omega
  have evalLabel (r : Fin 4) (c : Fin n) : (f (r,c)).val+1 = value r c := by
    change (swap (base (r,c))).val+1 = _
    rw [transposed]
    have baseVal : (base (r,c)).val = (c.val+r.val)%n+n*r.val := rfl
    rw [baseVal]
    have hr := r.isLt
    have hc := c.isLt
    have rem : (c.val+r.val)%n = if c.val+r.val < n then c.val+r.val else c.val+r.val-n := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [rem]
    unfold value
    interval_cases r.val <;> simp only [ Nat.zero_mul, Nat.mul_zero, Nat.mul_one,
      Nat.zero_add, Nat.add_zero, Nat.reduceEqDiff, and_true, and_false, if_true, if_false] <;>
      split_ifs <;> omega
  refine ⟨f, ?_⟩
  rintro ⟨r,c⟩ ⟨s,d⟩ h
  rw [evalLabel,evalLabel]
  have edge := rotated_edges hsize hn hp
  rcases h with ⟨he,ha|ha⟩ | ⟨he,ha|ha⟩
  · exact edge _ _ _ _ r.isLt s.isLt c.isLt d.isLt (Or.inl ⟨congrArg Fin.val he.symm,ha.symm⟩)
  · exact (edge _ _ _ _ s.isLt r.isLt d.isLt c.isLt (Or.inl ⟨congrArg Fin.val he,ha.symm⟩)).symm
  · exact edge _ _ _ _ r.isLt s.isLt c.isLt d.isLt (Or.inr ⟨ha.symm,congrArg Fin.val he.symm⟩)
  · exact (edge _ _ _ _ s.isLt r.isLt d.isLt c.isLt (Or.inr ⟨ha.symm,congrArg Fin.val he⟩)).symm

/-- Remaining four-row widths. -/
def H1 : Prop := ∀ n : ℕ, (n < 6 ∨ n % 6 ≠ 0 ∨ ¬(n+1).Prime) →
  ∃ f : Fin 4 × Fin n ≃ Fin (4*n), ∀ x y, gridAdj 4 n x y →
    ((f x).val+1).Coprime ((f y).val+1)

/-- Grids with neither side equal to four. -/
def H2 : Prop := ∀ m n : ℕ, m ≠ 4 → n ≠ 4 →
  ∃ f : Fin m × Fin n ≃ Fin (m*n), ∀ x y, gridAdj m n x y →
    ((f x).val+1).Coprime ((f y).val+1)

theorem main : H1 → H2 → type_of% @OMA.S_grid_prime_labeling.main := by
  intro h₁ h₂
  have allFour (n : ℕ) : ∃ f : Fin 4 × Fin n ≃ Fin (4*n), ∀ x y, gridAdj 4 n x y →
      ((f x).val+1).Coprime ((f y).val+1) := by
    by_cases h : 6 ≤ n ∧ n % 6 = 0 ∧ (n+1).Prime
    · exact four_rows h.1 h.2.1 h.2.2
    · apply h₁
      by_cases hsize : 6 ≤ n
      · tauto
      · exact Or.inl (by omega)
  intro m n
  by_cases hm : m = 4
  · subst m
    exact allFour n
  by_cases hn : n = 4
  · subst n
    obtain ⟨g,hg⟩ := allFour m
    refine ⟨(Equiv.prodComm _ _).trans (g.trans (finCongr (Nat.mul_comm _ _))), ?_⟩
    intro x y h
    apply hg
    exact h.symm
  exact h₂ m n hm hn

end OMA.R_grid_prime_labeling_R2
