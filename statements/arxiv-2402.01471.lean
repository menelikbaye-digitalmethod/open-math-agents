import Mathlib

/-!
# The Freiman-Lev conjecture on restricted sumsets

Source: https://arxiv.org/abs/2402.01471
(Yujie Wang, Min Tang, Restricted sumsets in Z)
Credit: @faddat

From the paper. For a set A of integers, 2^A denotes the set of all sums of two distinct
elements of A, and gcd(A) the greatest common divisor of the nonzero elements of A.

Conjecture (Freiman-Lev). Let A be a set of k > 7 integers such that A is contained in
[0, l], 0 and l belong to A, and gcd(A) = 1. Then
  |2^A| >= l + k - 2   if l <= 2k - 5,
  |2^A| >= 3k - 7      if l >= 2k - 4.

The abstract reports that the conjecture is still open in the case a_{k-1} >= 2k - 2 and
a_{k-2} >= 2k - 4 (where a_{k-1} = l is the largest and a_{k-2} the second largest
element of A).
-/

namespace OMA.S_arxiv_2402_01471

/-- The restricted sumset `2^A`: sums of two distinct elements of `A`. -/
def restrictedSumset (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)

/-- The Freiman–Lev conjecture. -/
theorem main : ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A →
    (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    (l + 5 ≤ 2 * A.card → l + A.card - 2 ≤ (restrictedSumset A).card) ∧
    (2 * A.card ≤ l + 4 → 3 * A.card - 7 ≤ (restrictedSumset A).card) := by
  sorry

end OMA.S_arxiv_2402_01471
