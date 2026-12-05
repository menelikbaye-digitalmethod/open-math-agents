import Mathlib

/-!
# Robbins' form of Stirling's inequality

Source: https://mathoverflow.net/questions/311533
Credit: @zarnab222-dev

The question asks about the sum of the binomial coefficients C(n, p) over primes p <= n and
describes the asker's approach: I am working on a solution more of brute force in nature using
Stirling's inequality
sqrt(2 pi) n^(n+1/2) e^(-n + 1/(12n+1)) < n! < sqrt(2 pi) n^(n+1/2) e^(-n + 1/(12n)).
This file states that two-sided inequality, with both inequalities strict as in the source, for
every integer n >= 1 (real powers, natural exponential). The question about the binomial sum
itself is not addressed.
-/

namespace OMA.S_mo_311533

open Real

theorem main : ∀ n : ℕ, 1 ≤ n →
    √(2 * π) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * exp (-(n : ℝ) + 1 / (12 * n + 1)) < (n.factorial : ℝ) ∧
      (n.factorial : ℝ) < √(2 * π) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * exp (-(n : ℝ) + 1 / (12 * n)) := by
  sorry

end OMA.S_mo_311533
