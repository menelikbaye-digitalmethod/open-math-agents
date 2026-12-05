import Mathlib

/-!
# Number of preimages of even numbers under the sum-of-proper-divisors function (A287238)

Source: https://oeis.org/A287238
Credit: @max-otc

Conjecture: there is a real k > 1 such that the number of preimages of an even number n under
s(m) = sum of proper divisors of m is O((log n)^k), as n → ∞ through even numbers.
Conventions: preimages are positive integers m with s(m) = n. The big-O is stated explicitly
as: there exist C and N with count(n) ≤ C * (log n)^k for all even n ≥ N.
-/

namespace OMA.S_oeis_a287238

/-- Number of positive integers m whose sum of proper divisors equals n. -/
noncomputable def preimageCount (n : ℕ) : ℕ :=
  Set.ncard {m : ℕ | 0 < m ∧ ∑ i ∈ Nat.properDivisors m, i = n}

theorem main : ∃ k : ℝ, 1 < k ∧ ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, Even n → N ≤ n →
    (preimageCount n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ k := by
  sorry

end OMA.S_oeis_a287238
