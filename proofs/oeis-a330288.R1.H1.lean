import OMAReductions.R_oeis_a330288_R1

/-!
# An odd conserved sum gives an odd maximum in the A330288 process

This proves H1 of the parity reduction. The argument works for any initial
list of naturals with odd sum: every genuine merge preserves that sum and
strictly shortens the list; when merging stops, all remaining entries are odd.
The last arithmetic step specializes to the sum of 1,...,n.

Source: https://oeis.org/A330288
-/

namespace OMA.A330288Parity

open OMA.S_oeis_a330288

private theorem partition_sum (l : List ℕ) (o e : ℕ) (hoe : o ≠ e) :
    (l.filter (fun x => x ≠ o ∧ x ≠ e)).sum + o * l.count o + e * l.count e = l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [ne_eq] at ih
    by_cases hxo : x = o
    · subst x
      simp only [List.filter_cons, ne_eq, not_true_eq_false, false_and, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.count_cons_self,
        List.count_cons_of_ne hoe, List.sum_cons, Nat.mul_add, Nat.mul_one]
      omega
    · by_cases hxe : x = e
      · subst x
        simp only [List.filter_cons, ne_eq, not_true_eq_false, and_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.count_cons_self,
          List.count_cons_of_ne hxo, List.sum_cons, Nat.mul_add, Nat.mul_one]
        omega
      · simp only [List.filter_cons, hxo, hxe, ne_eq, not_false_eq_true, and_self,
          decide_true, ↓reduceIte, List.sum_cons, List.count_cons_of_ne hxo,
          List.count_cons_of_ne hxe]
        omega

private theorem partition_length (l : List ℕ) (o e : ℕ) (hoe : o ≠ e) :
    (l.filter (fun x => x ≠ o ∧ x ≠ e)).length + l.count o + l.count e = l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [ne_eq] at ih
    by_cases hxo : x = o
    · subst x
      simp only [List.filter_cons, ne_eq, not_true_eq_false, false_and, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.count_cons_self,
        List.count_cons_of_ne hoe, List.length_cons]
      omega
    · by_cases hxe : x = e
      · subst x
        simp only [List.filter_cons, ne_eq, not_true_eq_false, and_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.count_cons_self,
          List.count_cons_of_ne hxo, List.length_cons]
        omega
      · simp only [List.filter_cons, hxo, hxe, ne_eq, not_false_eq_true, and_self,
          decide_true, ↓reduceIte, List.length_cons, List.count_cons_of_ne hxo,
          List.count_cons_of_ne hxe]
        omega

private theorem odd_min_info {l : List ℕ} {o : ℕ}
    (ho : (l.filter (fun x => x % 2 == 1)).min? = some o) : o ∈ l ∧ o % 2 = 1 := by
  have h := List.min?_mem ho
  simpa using h

private theorem even_min_info {l : List ℕ} {e : ℕ}
    (he : (l.filter (fun x => x % 2 == 0)).min? = some e) : e ∈ l ∧ e % 2 = 0 := by
  have h := List.min?_mem he
  simpa using h

private theorem step_sum (l : List ℕ) : (step l).sum = l.sum := by
  unfold step
  split
  · rename_i o e ho he
    have hoe : o ≠ e := by
      have ho' := (odd_min_info ho).2
      have he' := (even_min_info he).2
      omega
    have h := partition_sum l o e hoe
    simpa [List.sum_append, Nat.add_assoc] using h
  · rfl

private def Settled (l : List ℕ) : Prop :=
    (l.filter (fun x => x % 2 == 1)).min? = none ∨
    (l.filter (fun x => x % 2 == 0)).min? = none

private theorem step_eq_of_settled {l : List ℕ} (h : Settled l) : step l = l := by
  unfold step
  rcases h with h | h
  · simp [h]
  · simp [h]

private theorem step_shorter {l : List ℕ} (h : ¬ Settled l) :
    (step l).length < l.length := by
  cases ho : (l.filter (fun x => x % 2 == 1)).min? with
  | none => exact False.elim (h (Or.inl ho))
  | some o =>
    cases he : (l.filter (fun x => x % 2 == 0)).min? with
    | none => exact False.elim (h (Or.inr he))
    | some e =>
      obtain ⟨hom, hop⟩ := odd_min_info ho
      obtain ⟨hem, hep⟩ := even_min_info he
      have hoe : o ≠ e := by omega
      have hlen := partition_length l o e hoe
      have hc₁ := List.count_pos_iff.mpr hom
      have hc₂ := List.count_pos_iff.mpr hem
      simp only [step, ho, he, List.length_append, List.length_singleton]
      omega

private theorem iterate_sum (n : ℕ) (l : List ℕ) : ((step^[n]) l).sum = l.sum := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    change ((step^[n]) (step l)).sum = l.sum
    rw [ih, step_sum]

private theorem iterate_fixed (n : ℕ) {l : List ℕ} (h : step l = l) :
    (step^[n]) l = l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (step^[n]) (step l) = l
    rw [h, ih]

private theorem settled_iterate (n : ℕ) (l : List ℕ) (hl : l.length ≤ n) :
    Settled ((step^[n]) l) := by
  induction n generalizing l with
  | zero =>
    have he : l = [] := by simpa using hl
    subst l
    simp [Nat.iterate, Settled]
  | succ n ih =>
    by_cases hs : Settled l
    · rw [iterate_fixed (n + 1) (step_eq_of_settled hs)]
      exact hs
    · have ht := step_shorter hs
      exact ih (step l) (by omega)

private theorem sum_even (l : List ℕ) (h : ∀ x ∈ l, x % 2 = 0) : l.sum % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ l, y % 2 = 0 := by
      intro y hy
      exact h y (by simp [hy])
    rw [List.sum_cons, Nat.add_mod, hx, ih ht]

private theorem max_mem (l : List ℕ) (h : l ≠ []) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      have hm := ih (by simp)
      change max x ((y :: l).foldr max 0) ∈ x :: y :: l
      by_cases hxy : x ≤ (y :: l).foldr max 0
      · rw [Nat.max_eq_right hxy]
        exact List.mem_cons_of_mem x hm
      · rw [Nat.max_eq_left (by omega)]
        exact List.mem_cons_self

private theorem settled_odd_max (l : List ℕ) (hs : Settled l) (hp : l.sum % 2 = 1) :
    (l.foldr max 0) % 2 = 1 := by
  have hn : l ≠ [] := by
    intro h
    simp [h] at hp
  have hm := max_mem l hn
  rcases hs with hs | hs
  · have hf := List.min?_eq_none_iff.mp hs
    have he : ∀ x ∈ l, x % 2 = 0 := by
      intro x hx
      have h := List.filter_eq_nil_iff.mp hf x hx
      simp only [beq_iff_eq] at h
      omega
    have h := sum_even l he
    omega
  · have hf := List.min?_eq_none_iff.mp hs
    have h := List.filter_eq_nil_iff.mp hf _ hm
    simp only [beq_iff_eq] at h
    omega

private theorem range_sum_twice (n : ℕ) :
    2 * (List.range' 1 n).sum = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat]
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
      Nat.one_mul, Nat.mul_add]
    rw [← Nat.mul_add, ih]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

private theorem range_sum_odd (n : ℕ) (h : n % 4 = 1 ∨ n % 4 = 2) :
    (List.range' 1 n).sum % 2 = 1 := by
  have hprod : (n * (n + 1)) % 4 = 2 := by
    rcases h with h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]
  have ht := congrArg (fun x : ℕ => x % 4) (range_sum_twice n)
  rw [hprod] at ht
  omega

/-- The conjectured parity holds on two of the four residue classes. -/
theorem parity_one_or_two (n : ℕ) (h : n % 4 = 1 ∨ n % 4 = 2) : a n % 2 = 1 := by
  apply settled_odd_max
  · exact settled_iterate n _ (by simp)
  · rw [iterate_sum]
    exact range_sum_odd n h

end OMA.A330288Parity

theorem OMA.solution : OMA.R_oeis_a330288_R1.H1 := by
  intro n _ hn
  exact OMA.A330288Parity.parity_one_or_two n hn
