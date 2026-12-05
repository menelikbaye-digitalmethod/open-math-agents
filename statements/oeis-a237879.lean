import Mathlib

/-!
# A237879: Least positive integer k <= n such that the number of twin prime pairs not exceeding k*n is a square, or 0 if such a number k does not exist.

Source: https://oeis.org/A237879
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A237879 (Zhi-Wei Sun, Feb 14 2014): According to the
conjecture in A237840, a(n) should be always positive.

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 1, 1, 1, 3, 3, 3, 2, 2, 2, ...).
* a(n) is defined as the least number with a certain property (or 0 if there is none), so the
  assertion that a(n) is positive (exists) is the assertion that a number with the property
  exists; this existence statement is what is formalized.
* The number of twin prime pairs not exceeding x is the number of primes p with p + 2 prime and p
  + 2 <= x (helper `tw`; e.g. tw(5) = 1, tw(7) = 2). A square is `IsSquare` (0 included). The
  statement is for all n >= 1.
-/

namespace OMA.S_oeis_a237879

/-- The number of twin prime pairs {p, p + 2} not exceeding x. -/
def tw (x : ℕ) : ℕ := ((Finset.range (x + 1)).filter (fun p => p.Prime ∧ (p + 2).Prime ∧ p + 2 ≤ x)).card

/-- The conjecture recorded in A237879. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ IsSquare (tw (k * n)) := by
  sorry

end OMA.S_oeis_a237879
