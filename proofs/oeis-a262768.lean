import OMAStatements.S_oeis_a262768
import Mathlib

open OMA.S_oeis_a262768 in
theorem OMA.solution : type_of% @OMA.S_oeis_a262768.main := by
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases j with _ | k
  · norm_num [a, Nat.choose]
  rw [← Int.cast_inj (α := ℚ)]
  simp (disch := omega) [a, mul_add, add_assoc, Nat.cast_choose ℚ,
    show ∀ m c, m ≤ c → 2*k+c-(k+m) = k+(c-m) by omega, show ∀ c, 2*k+c-k = k+c by omega,
    Nat.factorial_succ]
  field_simp
  ring
