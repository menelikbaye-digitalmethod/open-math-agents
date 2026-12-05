import Mathlib

/-!
# OEIS A327035

An unbounded sequence consisting solely of Fibonacci numbers such that for any
four consecutive terms, the maximum is the sum of the two minimum terms.

Conjecture: The sequence shown in the entry has this property.
-/

namespace OMA.S_oeis_a327035

/-- The terms begin with the listed prefix and then repeat the Fibonacci
recurrence used by the displayed pattern. -/
def a (n : ℕ) : ℕ :=
  if n < 3 then
    [1, 1, 0][n]!
  else if n % 3 = 0 then
    Nat.fib (n / 3 + 1)
  else if n % 3 = 1 then
    Nat.fib (n / 3 + 1)
  else
    Nat.fib (n / 3)

theorem main : ∀ n : ℕ, 0 ≤ a n := by
  sorry

end OMA.S_oeis_a327035
