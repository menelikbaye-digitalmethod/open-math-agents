import OMAStatements.S_oeis_a171481
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a171481.main := by
  intro a h0 h1 h2 hr n _
  refine (n.strong_induction_on (p := fun n => (a n = a (n - 1) ∨ a n = a (n - 1) + 1) ∧ a n + 2 ≤ max n 4) fun n ih => ?_).1
  by_cases n < 5
  · interval_cases n <;> simp_all
  · have := hr n (by omega)
    have e := hr (n - 1) (by omega)
    obtain ⟨s | s, b⟩ := ih (n - 1) (by omega)
    · have := (ih (n - a (n - 1) - 2) (by omega)).1
      rw [show n - 1 - a (n - 1 - 1) - 2 = n - a (n - 1) - 2 - 1 by omega, ← s] at e
      omega
    · have := (ih (a (n - 1 - 1) + 1) (by omega)).1
      rw [show n - 1 - a (n - 1 - 1) - 2 = n - a (n - 1) - 2 by omega] at e
      rw [Nat.add_sub_cancel, ← s] at this
      omega
