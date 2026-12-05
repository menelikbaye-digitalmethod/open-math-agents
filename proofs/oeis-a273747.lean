import OMAStatements.S_oeis_a273747

set_option maxHeartbeats 0 in
open OMA.S_oeis_a273747 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273747.main := by
  let f (t : ℕ) (x y : ℤ) := decide (x + y ≤ t ∧ x - y ≤ t ∧ y - x ≤ t ∧ -x - y ≤ t)
  have k (t : ℕ) : ∀ x y : ℤ, (x + y + t) % 2 = 0 ∨ f t x y = false → state 918 t x y = f t x y := by
    induction t with
    | zero => intro x y _; simp only [state, f, Nat.cast_zero, decide_eq_decide]; omega
    | succ t ih =>
      intro x y h
      have := ih x y
      simp only [state]
      rw [ih (x - 1) y, ih (x + 1) y, ih x (y - 1), ih x (y + 1)]
      · clear ih
        cases h0 : state 918 t x y <;> cases h1 : f t (x - 1) y <;> cases h2 : f t (x + 1) y <;>
          cases h3 : f t x (y - 1) <;> cases h4 : f t x (y + 1) <;> cases h5 : f (t + 1) x y <;>
          first | decide | (simp [f, h0] at *; omega)
      all_goals simp [f] at h ⊢; omega
  have e (t) : state 982 t = state 918 t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      funext x y
      simp only [state, ih]
      have := k t x y
      have := k t (x - 1) y
      have := k t (x + 1) y
      have := k t x (y - 1)
      have := k t x (y + 1)
      cases h6 : state 918 t x y <;> cases h7 : state 918 t (x - 1) y <;> cases h8 : state 918 t (x + 1) y <;>
        cases h9 : state 918 t x (y - 1) <;> cases h10 : state 918 t x (y + 1) <;>
        first | decide | (simp [f, h6, h7, h8, h9, h10] at *; omega)
  intro n
  simp only [a, count, e]
