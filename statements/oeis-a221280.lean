import Mathlib

/-!
# OEIS A221280: numbers m with lambda(m) = lambda(m+1)

Source: https://oeis.org/A221280
Credit: Sudharsan Rajendiran

A221280 lists the numbers m ≥ 1 such that lambda(m) = lambda(m+1), where lambda = A008836 is the
Liouville function. The entry says the density is conjecturally 1/2 (it is easy to show it is at
least 1/4). We state the conjectured natural density: the proportion of m ≤ N in the sequence tends
to 1/2.

Conventions: lambda(n) = (-1)^Omega(n), with Omega = ArithmeticFunction.cardFactors (number of prime
factors counted with multiplicity); the count runs over 1 ≤ m ≤ N.
-/

namespace OMA.S_oeis_a221280

/-- The Liouville function lambda(n) = (-1)^Omega(n). -/
def liouville (n : ℕ) : ℤ := (-1) ^ (ArithmeticFunction.cardFactors n)

/-- The number of terms of A221280 that are at most N. -/
def count (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun m => liouville m = liouville (m + 1)).card

theorem main :
    Filter.Tendsto (fun N : ℕ => (count N : ℝ) / N) Filter.atTop (nhds (1 / 2)) := by
  sorry

end OMA.S_oeis_a221280
