import OMAStatements.S_oeis_a221703
import Mathlib

open OMA.S_oeis_a221703 in
theorem OMA.solution : type_of% @OMA.S_oeis_a221703.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp (disch := omega) [a, f, mul_add, add_assoc, pow_succ, Nat.cast_choose ℚ,
    show ∀ m c, m ≤ c → 2*k+c-(k+m) = k+(c-m) by omega, show ∀ c, 2*k+c-k = k+c by omega,
    Nat.factorial_succ]
  field_simp
  ring
