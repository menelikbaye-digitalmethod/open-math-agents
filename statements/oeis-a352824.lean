import Mathlib

/-!
# OEIS A352824: fixed points of the partition with Heinz number n

Source: https://oeis.org/A352824

Credit: @max-otc

a(n) is the number of fixed points y(i) = i (1-indexed) of the integer partition y with Heinz number n.
The partition is written in weakly decreasing order, so its parts are the prime indices of n
(pi(p) for each prime factor p, with multiplicity) sorted in decreasing order. Offset is 1.
Conjecture: the mean of a(n) approaches 1/4, i.e. (1/N) * sum_{n=1}^N a(n) tends to 1/4 as N tends to infinity.
-/

namespace OMA.S_oeis_a352824

/-- The partition with Heinz number n, as a weakly decreasing list of prime indices. -/
def part (n : ℕ) : List ℕ := (n.primeFactorsList.reverse).map Nat.primeCounting

/-- Number of fixed points y(i) = i (1-indexed) of the partition with Heinz number n. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (part n).length).filter (fun i => (part n).getD i 0 = i + 1)).card

theorem main : Filter.Tendsto
    (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) / (N : ℝ))
    Filter.atTop (nhds (1 / 4 : ℝ)) := by
  sorry

end OMA.S_oeis_a352824
