import Mathlib

/-!
# A162180: infinitely many returns to one in the alternating divisor sequence

Source: https://oeis.org/A162180
Credit: @retiredrats

Start at the divisor 1 of modulus 1. At each step take the first larger
modulus in which the current divisor has the required adjacent divisor.
The direction alternates, beginning with a move to the next larger divisor.
The blocks in the conjecture are the successive blocks starting at a term 1.
-/

namespace OMA.S_oeis_a162180

/-- The numbers d and e are consecutive in the increasing list of divisors of m. -/
def AdjacentDivisors (m d e : ℕ) : Prop :=
  d ∣ m ∧ e ∣ m ∧ d < e ∧
    ¬ ∃ z : ℕ, z ∣ m ∧ d < z ∧ z < e

/-- With zero-based indexing, transitions from even indices move upward. -/
def DivisorStep (n m d e : ℕ) : Prop :=
  if n % 2 = 0 then AdjacentDivisors m d e else AdjacentDivisors m e d

/-- The alternating rule produces an infinite sequence with arbitrarily late returns to 1. -/
theorem main :
    ∃ m a : ℕ → ℕ, m 0 = 1 ∧ a 0 = 1 ∧
      (∀ n : ℕ, m n < m (n + 1) ∧ DivisorStep n (m (n + 1)) (a n) (a (n + 1)) ∧
        ∀ k : ℕ, m n < k → k < m (n + 1) → ¬ ∃ d, DivisorStep n k (a n) d) ∧
      ∀ N : ℕ, ∃ n : ℕ, N < n ∧ a n = 1 := by
  sorry

end OMA.S_oeis_a162180
