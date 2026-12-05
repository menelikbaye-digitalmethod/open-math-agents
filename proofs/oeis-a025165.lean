import OMAStatements.S_oeis_a025165
import Mathlib

open OMA.S_oeis_a025165 in
theorem OMA.solution : type_of% @OMA.S_oeis_a025165.main := by
  have e : ∀ j : ℕ, j % 2 = 0 → a (j + 2) = a (j + 1) - (j + 1) * a j := fun j h => by
    obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
    simp only [a, hermiteOne, show (2 * m + 2) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
      show 2 * m / 2 = m by omega]
    push_cast
    field_simp
    ring
  have o : ∀ j : ℕ, j % 2 = 1 → a (j + 2) = 2 * a (j + 1) - (j + 1) * a j := fun j h => by
    obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
    simp only [a, hermiteOne, show (2 * m + 1 + 2) / 2 = m + 1 by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1) / 2 = m by omega]
    push_cast
    field_simp
    ring
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  rw [show k + 5 - 1 = k + 4 from rfl, show k + 5 - 2 = k + 3 from rfl, show k + 5 - 3 = k + 2 from rfl,
    show k + 5 - 4 = k + 1 from rfl, show k + 5 - 5 = k from rfl]
  push_cast
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have r0 := e k h
    have r1 := o (k + 1) (by omega)
    have r2 := e (k + 2) (by omega)
    have r3 := o (k + 3) (by omega)
    push_cast at r0 r1 r2 r3
    linear_combination r3 + 3 * r2 + ((k : ℚ) + 4) * r1 + ((k : ℚ) + 2) * r0
  · have r0 := o k h
    have r1 := e (k + 1) (by omega)
    have r2 := o (k + 2) (by omega)
    have r3 := e (k + 3) (by omega)
    push_cast at r0 r1 r2 r3
    linear_combination r3 + 2 * r2 + ((k : ℚ) + 5) * r1 + ((k : ℚ) + 2) * r0
