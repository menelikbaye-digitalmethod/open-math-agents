import Mathlib

/-!
# About a diophantine equation from group theory

Source: https://mathoverflow.net/questions/366052
Credit: @JeremyDevs

Question (MathOverflow 366052, 2020). Is there any set of odd primes `{p_1, ..., p_k}` and
natural numbers `a_1, ..., a_k` such that
`∏_i (p_i^{2a_i+1} + 1)/(p_i + 1) = (7/11) ∏_i p_i^{2a_i}`? It seems that there is no solution,
but the askers cannot prove it.

`main` states that there is no solution.

Conventions:
* The set of primes is an injective family `p : Fin k → ℕ` of odd primes, with exponents
  `a : Fin k → ℕ` (an exponent `0` contributes the factor `1` on both sides, so allowing it does
  not change the problem).
* Each quotient `(p^{2a+1} + 1)/(p + 1)` is an exact division in `ℕ`, and the equation is
  stated multiplied by `11`.
-/

namespace OMA.S_mo_366052

/-- There are no distinct odd primes `p_i` and exponents `a_i` with
`11 ∏ (p_i^{2a_i+1} + 1)/(p_i + 1) = 7 ∏ p_i^{2a_i}`. -/
theorem main : ¬ ∃ (k : ℕ) (p a : Fin k → ℕ), Function.Injective p ∧
    (∀ i, (p i).Prime ∧ Odd (p i)) ∧
    11 * ∏ i, (p i ^ (2 * a i + 1) + 1) / (p i + 1) = 7 * ∏ i, p i ^ (2 * a i) := by
  sorry

end OMA.S_mo_366052
