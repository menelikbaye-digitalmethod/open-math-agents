import Mathlib

/-!
# OEIS A349791: median of the primes between n^2 and (n+1)^2

Source: https://oeis.org/A349791
Credit: @max-otc

Claim: with a(n) the median of the primes strictly between n^2 and (n+1)^2 (n ≥ 2), a(n)/n - n tends to 1 as n → ∞.
Conventions: offset 2. For an even number of primes the median is the mean of the two central elements, so a is ℚ-valued. The two central indices are (k-1)/2 and k/2, which coincide when k is odd.
The limit is taken over all n, which only depends on large n.
Not stated here: the plot in the Links.
-/

namespace OMA.S_oeis_a349791

/-- The sorted list of primes strictly between n^2 and (n+1)^2. -/
def primesBetween (n : ℕ) : List ℕ :=
  ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).sort (· ≤ ·)

/-- Median of the primes between n^2 and (n+1)^2 (mean of the two central elements). -/
def a (n : ℕ) : ℚ :=
  let l := primesBetween n
  (((l.getD ((l.length - 1) / 2) 0 : ℕ) : ℚ) + ((l.getD (l.length / 2) 0 : ℕ) : ℚ)) / 2

theorem main : Filter.Tendsto (fun n : ℕ => ((a n : ℝ) / (n : ℝ) - (n : ℝ))) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a349791
