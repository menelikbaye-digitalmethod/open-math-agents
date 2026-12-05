import OMAStatements.S_oeis_a171482
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a171482.main := by
  intro a _ _ _ r
  have key : ∀ n, (a n = a (n - 1) ∨ a n = a (n - 1) + 1) ∧ 1 ≤ a n ∧ (a n + 2 ≤ n ∨ n < 4) :=
    Nat.strongRec fun n ih => by
    by_cases n < 5
    · interval_cases n <;> simp [*]
    obtain _ | m := n
    · omega
    have e := r (m + 1)
    have f := r m
    simp at *
    obtain ⟨s | s, p, b⟩ := ih m (by omega)
    · have k := (ih (m + 1 - a m - 2) (by omega)).1
      rw [show m - a (m - 1) - 2 = m + 1 - a m - 2 - 1 by omega, ← s] at f
      omega
    · have k := (ih (a m) (by omega)).1
      simp [s] at e k
      omega
  exact fun n _ => (key n).1
