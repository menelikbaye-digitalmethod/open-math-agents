import OMAStatements.S_oeis_a116385
import Mathlib

open OMA.S_oeis_a116385 in
theorem OMA.solution : type_of% @OMA.S_oeis_a116385.main := by
  intro n hn
  rcases lt_or_ge n 8 with h | h
  · interval_cases n <;> norm_num [a, besselCoeff, Nat.choose]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [← Int.cast_inj (α := ℚ)]
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k <;>
  simp (disch := omega) [a, besselCoeff, mul_add, add_assoc, show ∀ c, (2*i+c)/2 = i+c/2 by omega,
    show ∀ c, (2*i+c)%2 = c%2 by omega, show ∀ c d, d ≤ c → d ≤ 2*i+c by omega, Nat.cast_choose ℚ,
    show ∀ m c, m ≤ c → 2*i+c-(i+m) = i+(c-m) by omega, show ∀ c, 2*i+c-i = i+c by omega,
    Nat.factorial_succ] <;>
  field_simp <;> ring
