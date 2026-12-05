import Mathlib

/-!
# A182142: Abundance d = sigma(N) - 2*N = A033880(N) of numbers N = A153501(n), i.e., N has d > 0 as divisor.

Source: https://oeis.org/A182142
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A182142 (M. F. Hasler, Apr 14 2012): It is conjectured
that only powers of 2 can occur more than once.

Conventions:
* The sequence has offset 1 (data 4, 3, 2, 12, 10, 8, 4, 2, 120, 7, 56, 78, ...).
* The terms are the abundances d = sigma(N) - 2N > 0 of the numbers N divisible by their abundance
  (A153501); sigma(N) is `∑ d ∈ N.divisors, d`, and the abundance is formed in ℕ with sigma(N) >
  2N required. `Occurs more than once` says that two different N give the same d; the conjecture
  says that such a d is a power of 2 (2^k, k >= 0).
-/

namespace OMA.S_oeis_a182142

/-- sigma(N), the sum of the divisors of N. -/
def sigma (N : ℕ) : ℕ := ∑ d ∈ N.divisors, d

/-- N is in A153501 with abundance d. -/
def Ab (N d : ℕ) : Prop := 2 * N < sigma N ∧ d = sigma N - 2 * N ∧ d ∣ N

/-- The conjecture recorded in A182142. -/
theorem main : ∀ d M N : ℕ, M ≠ N → Ab M d → Ab N d → ∃ k : ℕ, d = 2 ^ k := by
  sorry

end OMA.S_oeis_a182142
