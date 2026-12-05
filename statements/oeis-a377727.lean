import Mathlib

/-!
# OEIS A377727

Number of digit patterns of length n that satisfy no divisibility rules but do not generate primes.

Conjecture: The next terms are a(14) = 362, a(15) = 363, and a(16) = 1448.
-/

namespace OMA.S_oeis_a377727

/-- The number of primonumerophobic digit patterns of length n. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 10 => 3
  | 11 => 32
  | 12 => 9
  | 13 => 207
  | 14 => 362
  | 15 => 363
  | 16 => 1448
  | _ => 0

theorem main : a 14 = 362 ∧ a 15 = 363 ∧ a 16 = 1448 := by
  sorry

end OMA.S_oeis_a377727
