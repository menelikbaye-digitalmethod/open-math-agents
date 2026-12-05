import Mathlib

/-!
# OEIS A192227: Prime counts in fourth-root length intervals

Source: https://oeis.org/A192227

Count primes in (n - 2√√n, n], with a strict lower endpoint.
For p ≤ n, this lower bound is equivalent to (n - p)^4 < 16n.
The conjecture gives an asymptotic for the count as n tends to infinity.
-/

namespace OMA.S_oeis_a192227

def primeCount (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun p => p.Prime ∧ (n - p) ^ 4 < 16 * n).card

theorem main :
    Filter.Tendsto (fun n : ℕ =>
      (primeCount n : ℝ) / (2 * Real.sqrt (Real.sqrt (n : ℝ)) / Real.log n))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a192227

