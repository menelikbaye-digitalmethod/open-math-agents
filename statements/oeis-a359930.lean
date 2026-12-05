import Mathlib

/-!
# A359930: The number of practical numbers strictly between A005153(n) and A005153(n)^(1+1/n).

Source: https://oeis.org/A359930
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A359930 (Hal M. Switkay, Jan 18 2023), Sun conjecture
quoted in the first comment: This sequence is based on Sun's conjecture that A005153(n)^(1/n) is a
strictly decreasing sequence for n >= 3.

Conventions:
* The sequence has offset 1 (data 0, 0, 1, 1, 1, 2, 2, 2, 1, 3, 3, 2, ...).
* A positive integer m is practical (A005153) if every natural number k <= sigma(m) is a sum of
  distinct divisors of m; this is the helper `Practical`, where sigma(m) is the sum over
  `Nat.divisors m` and a sum of distinct divisors is the sum over a subset of `Nat.divisors m`. 0
  is not practical.
* A005153(n), the n-th practical number (A005153(1) = 1), is `Nat.nth Practical (n - 1)` (helper
  `P`). Strictly decreasing for n >= 3 says P(n+1)^(1/(n+1)) < P(n)^(1/n) for all n >= 3, with
  real powers.
-/

namespace OMA.S_oeis_a359930

/-- m is a practical number (A005153): m > 0 and every k <= sigma(m) is a sum of distinct
divisors of m. -/
def Practical (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, k ≤ ∑ d ∈ m.divisors, d → ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k

/-- A005153(n), the n-th practical number. -/
noncomputable def P (n : ℕ) : ℕ := Nat.nth Practical (n - 1)

/-- The conjecture recorded in A359930. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    (P (n + 1) : ℝ) ^ (1 / ((n : ℝ) + 1)) < (P n : ℝ) ^ (1 / (n : ℝ)) := by
  sorry

end OMA.S_oeis_a359930
