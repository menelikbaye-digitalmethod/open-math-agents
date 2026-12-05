import OMAStatements.S_oeis_a124753
import Mathlib

open OMA.S_oeis_a124753 in
theorem OMA.solution : type_of% @OMA.S_oeis_a124753.main := by
  intro n hn
  obtain ⟨i, rfl | rfl | rfl⟩ : ∃ i, n = 3*i+6 ∨ n = 3*i+7 ∨ n = 3*i+8 := ⟨(n-6)/3, by omega⟩ <;>
  · simp (disch := omega) [a, Nat.cast_choose ℚ,
      show ∀ c d, d ≤ c → 4*i+c-(i+d)=3*i+(c-d) by omega,
      show ∀ c, 4*i+c-i=3*i+c by omega, show 4*i-i=3*i by omega, show ∀ c, (3*i+c)/3 = i+c/3 by omega, show ∀ c, (3*i+c)%3 = c%3 by omega, mul_add, Nat.factorial_succ]
    field_simp
    ring
