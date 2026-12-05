import OMAStatements.S_oeis_a123922
import Mathlib

open OMA.S_oeis_a123922 in
theorem OMA.solution : type_of% @OMA.S_oeis_a123922.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k <;>
  simp (disch := omega) [a, b, mul_add, add_assoc, show ∀ c, (2*i+c)/2 = i+c/2 by omega,
    show ∀ c, (2*i+c)%2 = c%2 by omega, Nat.cast_choose ℚ,
    show ∀ m c, m ≤ c → 3*i+c-(i+m) = 2*i+(c-m) by omega, show 3*i-i = 2*i by omega,
    Nat.factorial_succ] <;>
  field_simp <;> ring
