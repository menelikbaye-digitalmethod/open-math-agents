import OMAStatements.S_oeis_a273700

/-!
# A273700: Rule 881 and Rule 865 generate the same pattern from one ON cell

The two codes differ only in the bit for an OFF cell with exactly two ON neighbours.
* `o`: outside the diamond `|x| + |y| ≤ t` both automata show the background (ON from stage 1 on).
* `b`: so for the stages `t ≤ 2` only the 25 cells with `|x|, |y| ≤ 2` have to be evaluated.
* `k`: from stage 2 on every cell with `x + y + t` odd is ON under Rule 865.
* `e`: hence an OFF cell has four ON neighbours from stage 2 on and the differing bit is never read.
-/

set_option maxHeartbeats 0 in
open OMA.S_oeis_a273700 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273700.main := by
  have o (r : ℕ) (hr : r = 865 ∨ r = 881) (t : ℕ) : ∀ x y : ℤ,
      ¬(x + y ≤ t ∧ x - y ≤ t ∧ y - x ≤ t ∧ -x - y ≤ t) → state r t x y = decide (1 ≤ t) := by
    induction t with
    | zero => intro x y h; simp [state] at h ⊢; omega
    | succ t ih =>
      intro x y h
      rw [state, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
        ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
      rcases hr with rfl | rfl <;> cases t <;> simp <;> decide
  have b (t : ℕ) (ht : t ≤ 2) (x y : ℤ) : state 881 t x y = state 865 t x y ∧
      (t = 2 → (x + y) % 2 = 1 → state 865 t x y = true) := by
    by_cases hd : x + y ≤ 2 ∧ x - y ≤ 2 ∧ y - x ≤ 2 ∧ -x - y ≤ 2
    · obtain ⟨h1, h2, h3, h4⟩ : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 := by omega
      interval_cases t <;> interval_cases x <;> interval_cases y <;> decide
    · rw [o 881 (.inr rfl) t x y (by omega), o 865 (.inl rfl) t x y (by omega)]
      exact ⟨rfl, fun h _ => by simp [h]⟩
  have k (t : ℕ) (ht : 2 ≤ t) : ∀ x y : ℤ, (x + y + t) % 2 = 1 → state 865 t x y = true := by
    induction t, ht using Nat.le_induction with
    | base => exact fun x y h => (b 2 le_rfl x y).2 rfl (by omega)
    | succ t _ ih =>
      intro x y h
      rw [state, ih (x - 1) y (by omega), ih (x + 1) y (by omega), ih x (y - 1) (by omega),
        ih x (y + 1) (by omega)]
      cases state 865 t x y <;> decide
  have e (t : ℕ) : state 881 t = state 865 t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      funext x y
      rcases Nat.lt_or_ge t 2 with ht | ht
      · exact (b (t + 1) ht x y).1
      rw [state, state, ih]
      rcases Int.emod_two_eq_zero_or_one (x + y + t) with h | h
      · rw [k t ht (x - 1) y (by omega), k t ht (x + 1) y (by omega), k t ht x (y - 1) (by omega),
          k t ht x (y + 1) (by omega)]
        cases state 865 t x y <;> decide
      · rw [k t ht x y h]
        cases state 865 t (x - 1) y <;> cases state 865 t (x + 1) y <;>
          cases state 865 t x (y - 1) <;> cases state 865 t x (y + 1) <;> decide
  intro n
  simp only [a, count, e]
