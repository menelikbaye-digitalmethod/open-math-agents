import Mathlib

/-!
# A232558: a(1)=5, q=a(n) is the smallest prime > a(n-1) such that q-2*n = p prime.

Source: https://oeis.org/A232558
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A232558 (Pierre CAMI, Nov 26 2013): Conjecture: the
sequence is infinite.

Conventions:
* The sequence has offset 1 (data 5, 7, 11, 13, 17, 19, 31, 47, 59, 61, 83, 97, ...).
* The sequence is infinite when every term exists, i.e. when there is an infinite sequence a(1),
  a(2), ... with a(1) = 5 such that for every n > 1 the term a(n) is the least prime q > a(n-1)
  with q - 2*n prime (`IsLeast`; the truncated subtraction gives the non-prime 0 when q <= 2*n).
  The value of the function at 0 is irrelevant.
-/

namespace OMA.S_oeis_a232558

/-- The conjecture recorded in A232558. -/
theorem main : ∃ a : ℕ → ℕ, a 1 = 5 ∧ ∀ n : ℕ, 1 < n →
    IsLeast {q : ℕ | q.Prime ∧ a (n - 1) < q ∧ (q - 2 * n).Prime} (a n) := by
  sorry

end OMA.S_oeis_a232558
