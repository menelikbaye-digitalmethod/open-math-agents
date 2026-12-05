import Mathlib

/-!
# OEIS A245206: Infinitely many primes satisfying an Euler polynomial congruence

Sources: https://oeis.org/A245206 and https://oeis.org/A245204

For odd primes p, the conjecture asks that E_(p-3)(1/4) be zero modulo p
infinitely often. A245204 gives the equivalent numerator divisibility
condition. The recurrence for E_n(1/4) follows by multiplying the Euler
polynomial generating series by (exp(t) + 1) / 2 and comparing coefficients.
-/

namespace OMA.S_oeis_a245206

def eulerAtQuarter (n : ℕ) : ℚ :=
  (1 / 4 : ℚ) ^ n - (∑ j : Fin n, (n.choose j.val : ℚ) * eulerAtQuarter j.val) / 2
termination_by n
decreasing_by exact j.isLt

theorem main : Set.Infinite {p : ℕ |
    p.Prime ∧ Odd p ∧ (p : ℤ) ∣ (eulerAtQuarter (p - 3)).num} := by
  sorry

end OMA.S_oeis_a245206
