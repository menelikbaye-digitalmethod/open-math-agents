import Mathlib

/-!
# When is σ(n! - 1) a perfect square?

Source: https://mathoverflow.net/questions/255524

Credit: @max-otc

The question asks whether there are positive integers (m, n) other than (12, 5) and (1, 2) with σ(n! - 1) = m^2, where σ is the sum of divisors function.
Stated as asked: there exists such a pair (m, n) with m, n positive, different from those two.
Conventions: σ is `ArithmeticFunction.sigma 1`. Since n ≥ 1 and m ≥ 1 are required, the degenerate case n = 1 (n! - 1 = 0) gives σ 0 = 0 = 0^2 in Mathlib, but m = 0 is excluded by positivity.
-/

namespace OMA.S_mo_255524

open ArithmeticFunction

theorem main :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (m, n) ≠ (12, 5) ∧ (m, n) ≠ (1, 2) ∧
      sigma 1 (n.factorial - 1) = m ^ 2 := by
  sorry

end OMA.S_mo_255524
