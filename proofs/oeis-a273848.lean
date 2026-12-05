import OMAStatements.S_oeis_a273848

/-!
# A273848: Rules 969 and 985 from one ON cell

* `s`: the entry's automaton is `stateOf 969`.
* `o`: outside the diamond `|x| + |y| ≤ t` both automata show the background (ON from stage 1 on).
* `b`: so for the stages `t ≤ 5` only the 121 cells with `|x|, |y| ≤ 5` have to be evaluated; the two
  rules agree there, and at stage 5 every cell is ON.
* `k`: the all-ON plane is a fixed point of both rules.
* The count in the square of radius `2^n - 1 ≥ 5` is therefore `(2^(n+1) - 1)^2`.
-/

set_option maxHeartbeats 0 in
open OMA.S_oeis_a273848 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273848.main := by
  have s (t : ℕ) : state t = stateOf 969 t := by
    induction t with
    | zero => rfl
    | succ t ih => funext p; simp only [state, stateOf, ih]; rfl
  have o (r : ℕ) (hr : r = 969 ∨ r = 985) (t : ℕ) : ∀ x y : ℤ,
      ¬(x + y ≤ t ∧ x - y ≤ t ∧ y - x ≤ t ∧ -x - y ≤ t) → stateOf r t (x, y) = decide (1 ≤ t) := by
    induction t with
    | zero => intro x y h; simp [stateOf] at h ⊢; omega
    | succ t ih =>
      intro x y h
      rw [stateOf]
      simp only [nbrs, List.countP_cons, List.countP_nil]
      rw [ih x y (by omega), ih (x + 1) y (by omega), ih (x - 1) y (by omega),
        ih x (y + 1) (by omega), ih x (y - 1) (by omega)]
      rcases hr with rfl | rfl <;> cases t <;> simp [ruleOf] <;> decide
  have b (t : ℕ) (ht : t ≤ 5) (x y : ℤ) : stateOf 985 t (x, y) = stateOf 969 t (x, y) ∧
      (t = 5 → stateOf 969 t (x, y) = true) := by
    by_cases hd : x + y ≤ 5 ∧ x - y ≤ 5 ∧ y - x ≤ 5 ∧ -x - y ≤ 5
    · obtain ⟨h1, h2, h3, h4⟩ : -5 ≤ x ∧ x ≤ 5 ∧ -5 ≤ y ∧ y ≤ 5 := by omega
      interval_cases t <;> interval_cases x <;> interval_cases y <;> decide +kernel
    · rw [o 985 (.inr rfl) t x y (by omega), o 969 (.inl rfl) t x y (by omega)]
      exact ⟨rfl, fun h => by simp [h]⟩
  have k (r : ℕ) (hr : r = 969 ∨ r = 985) (t : ℕ) (ht : 5 ≤ t) :
      ∀ x y : ℤ, stateOf r t (x, y) = true := by
    induction t, ht using Nat.le_induction with
    | base =>
      intro x y
      rcases hr with rfl | rfl
      · exact (b 5 le_rfl x y).2 rfl
      · rw [(b 5 le_rfl x y).1]; exact (b 5 le_rfl x y).2 rfl
    | succ t _ ih =>
      intro x y
      rw [stateOf]
      simp only [nbrs, List.countP_cons, List.countP_nil, ih]
      rcases hr with rfl | rfl <;> decide
  have e (t : ℕ) : stateOf 985 t = stateOf 969 t := by
    funext ⟨x, y⟩
    rcases Nat.le_total t 5 with h | h
    · exact (b t h x y).1
    · rw [k 985 (.inr rfl) t h, k 969 (.inl rfl) t h]
  refine ⟨fun n => by simp only [a, aOf, s, e], fun n hn => ?_⟩
  have h8 : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 8 := ⟨2 ^ n - 8, by omega⟩
  have hk (p : ℤ × ℤ) : stateOf 969 (2 ^ n - 1) p = true := k 969 (.inl rfl) _ (by omega) p.1 p.2
  have ha : a n = (2 * (2 ^ n - 1) + 1) * (2 * (2 ^ n - 1) + 1) := by simp [a, s, hk]
  have hq : (2 : ℚ) ^ n = m + 8 := by exact_mod_cast hm
  rw [ha, hm, show m + 8 - 1 = m + 7 by omega,
    show (4 : ℚ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num, hq]
  push_cast
  ring
