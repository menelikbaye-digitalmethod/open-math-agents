import Mathlib

/-!
# A247965: a(n) is the smallest number k such that m*k^2+1 is prime for all m = 1 to n.

Source: https://oeis.org/A247965
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A247965 (Michel Lagneau, Sep 28 2014): Conjecture : the
sequence is infinite.

Conventions:
* The sequence has offset 1 (data 1, 1, 6, 3240, 113730, 30473520, 3776600100, 16341921960,
  3332396388090, 9328409578841430, 433871469806557860, 55119263286518170740, ...).
* The sequence is infinite when a(n) exists for every n >= 1, i.e. when for every n there is a
  positive integer k such that m*k^2 + 1 is prime for all m = 1, ..., n (a smallest such k then
  exists).
-/

namespace OMA.S_oeis_a247965

/-- The conjecture recorded in A247965. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 1 ≤ m → m ≤ n → (m * k ^ 2 + 1).Prime := by
  sorry

end OMA.S_oeis_a247965
