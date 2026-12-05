import Mathlib

/-!
# OEIS A214790: The sole nonprime with a specified Fibonacci divisibility minimum

Sources: https://oeis.org/A214790 and https://oeis.org/A214789

Retain the positive integer n if the least k ≥ 2 for which
n divides Fibonacci(k - 1) + 8 is n - 6. The conjecture says
10 is the sole nonprime retained integer.
-/

namespace OMA.S_oeis_a214790

def IsTerm (n : ℕ) : Prop :=
  IsLeast {k : ℕ | 2 ≤ k ∧ n ∣ Nat.fib (k - 1) + 8} (n - 6)

theorem main : ∀ n : ℕ, 0 < n → ((IsTerm n ∧ ¬ n.Prime) ↔ n = 10) := by
  sorry

end OMA.S_oeis_a214790
