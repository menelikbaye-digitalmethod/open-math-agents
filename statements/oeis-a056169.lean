import Mathlib

/-!
# OEIS A056169

`a(n)` is the number of unitary prime divisors of `n`.

Conjecture: `a(n)` is at most the number of divisors of `n`.
-/

namespace OMA.S_oeis_a056169

/-- Number of unitary prime divisors of `n`. -/
def a (n : ℕ) : ℕ :=
  (n.divisors.filter fun p => p.Prime ∧ ¬ p ^ 2 ∣ n).card

theorem main : ∀ n : ℕ, a n ≤ n.divisors.card := by
  sorry

end OMA.S_oeis_a056169
