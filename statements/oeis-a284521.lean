import Mathlib

/-!
# OEIS A284521: sum of largest prime power factors of numbers <= n

Source: https://oeis.org/A284521
Credit: @max-otc

Claim: a(n) = O(n^2 / log n), where a(n) is the sum over k = 1..n of A034699(k).
Conventions: offset 1. A034699(k) is the largest p^e exactly dividing k (p prime), with value 1 for k = 1.
The big-O is taken as n tends to infinity, with values cast to ℝ.
-/

namespace OMA.S_oeis_a284521

/-- Largest prime power exactly dividing k (A034699); equals 1 for k = 1. -/
def f (k : ℕ) : ℕ := max 1 (k.primeFactors.sup (fun p => p ^ (k.factorization p)))

/-- A284521: partial sums of A034699, a(n) = sum_{k=1}^n f k. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, f k

theorem main :
    (fun n : ℕ => (a n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2 / Real.log n) := by
  sorry

end OMA.S_oeis_a284521
