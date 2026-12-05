import OMAStatements.S_oeis_a027171
import Mathlib

open OMA.S_oeis_a027171 in
theorem OMA.solution : type_of% @OMA.S_oeis_a027171.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← Int.cast_inj (α := ℚ)]
  simp (disch := omega) [a, T, t, mul_add, add_assoc, Nat.cast_choose ℚ,
    show ∀ m c, m ≤ c → 2*k+c-(k+m) = k+(c-m) by omega, show ∀ c, 2*k+c-k = k+c by omega, show 2*k-k = k by omega,
    Nat.factorial_succ]
  field_simp
  ring
