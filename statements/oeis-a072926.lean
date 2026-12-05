import Mathlib

/-!
# A072926: Sum of distances to the nearest prime.

Source: https://oeis.org/A072926
Credit: @jsnider3

Benoit Cloitre, Aug 11 2002:
Conjecture: a(n) is asymptotic to C*n*log(n) with C = 0.29... .

Conventions:
* A051699 starts at 0, but A072926(n) sums A051699(k) from k = 1 through n.
* To find the minimum distance it suffices to inspect primes up to 2k+2:
  the prime 2 is within distance k+2, whereas any larger candidate beyond
  the search bound is farther away.
* The logarithm is natural, and 0.29... is read as a real decimal prefix,
  0.29 ≤ C < 0.30. A later estimate of about 0.44 is recorded in the entry.
  The sibling Lean statement for A051699 requires only C > 0.
-/

namespace OMA.S_oeis_a072926

open Filter Asymptotics

def primeDistance (k : ℕ) : ℕ :=
  (((Finset.range (2 * k + 3)).filter Nat.Prime).image (Nat.dist k)).min.getD (Nat.dist k 2)

def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, primeDistance k

theorem main :
    ∃ C : ℝ, 0.29 ≤ C ∧ C < 0.30 ∧
      (fun n : ℕ => (a n : ℝ)) ~[atTop] (fun n : ℕ => C * n * Real.log n) := by
  sorry

end OMA.S_oeis_a072926
