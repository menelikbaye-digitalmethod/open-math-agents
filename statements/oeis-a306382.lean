import Mathlib

/-!
# A306382: Positive integers not representable as Pen(x) + Pen(y) + 2*Pen(z), where x, y, z are nonnegative integers, and Pen(k) denotes the pentagonal number k*(3k-1)/2.

Source: https://oeis.org/A306382
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A306382 (Zhi-Wei Sun, Feb 11 2019), Conjecture 1:
Conjecture 1: This sequence only has 49 terms as listed.

Conventions:
* The sequence has offset 1 (data 9, 18, 21, 28, 31, 39, 43, 55, 69, 74, 89, 90, ...).
* Pen(k) = k*(3*k-1)/2 for k >= 0 (the subtraction is not truncated for k >= 1 and the term is 0
  for k = 0). The terms are the positive integers n not of the form Pen(x) + Pen(y) + 2*Pen(z);
  `only has 49 terms as listed` says that the set of terms equals the set of the 49 listed data
  terms.
-/

namespace OMA.S_oeis_a306382

/-- Pen(k) = k*(3k-1)/2. -/
def Pen (k : ℕ) : ℕ := k * (3 * k - 1) / 2

/-- The conjecture recorded in A306382. -/
theorem main : {n : ℕ | 0 < n ∧ ¬ ∃ x y z : ℕ, n = Pen x + Pen y + 2 * Pen z} =
    ({9, 18, 21, 28, 31, 39, 43, 55, 69, 74, 89, 90, 98, 109, 111, 113, 134, 135, 144, 193,
      202, 214, 230, 243, 260, 265, 273, 275, 310, 510, 553, 698, 699, 749, 773, 780, 865,
      878, 945, 965, 1219, 1398, 1413, 2153, 2168, 2335, 2828, 3178, 3793} : Set ℕ) := by
  sorry

end OMA.S_oeis_a306382
