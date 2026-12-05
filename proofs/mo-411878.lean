import OMAStatements.S_mo_411878
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_411878.main := by
  intro a b A B hab hA0 hB0 hA hB
  have inv : ∀ n, ((A n).1 + (A n).2 + (B n).1 + (B n).2) % 2 = 1 := by
    intro n
    induction n with
    | zero => rw [hA0, hB0]; simpa using hab
    | succ k ih =>
      rcases hA k with h1 | h1 | h1 | h1 <;> rcases hB k with h2 | h2 | h2 | h2 <;>
        rw [h1, h2] <;> simp only at ih ⊢ <;> omega
  intro n h
  have := inv n
  rw [h] at this
  omega
