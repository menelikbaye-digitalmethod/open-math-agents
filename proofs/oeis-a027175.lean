import OMAStatements.S_oeis_a027175
import Mathlib

open OMA.S_oeis_a027175 in
theorem OMA.solution : type_of% @OMA.S_oeis_a027175.main := by
  intro k
  rw [← Int.cast_inj (α := ℚ)]
  simp (disch := omega) [a, mul_add, add_assoc, Nat.cast_choose ℚ,
    show ∀ m c, m ≤ c → 2*k+c-(k+m) = k+(c-m) by omega, show ∀ c, 2*k+c-k = k+c by omega,
    Nat.factorial_succ]
  field_simp
  ring
