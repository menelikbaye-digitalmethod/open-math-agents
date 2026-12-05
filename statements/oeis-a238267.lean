import Mathlib

/-!
# OEIS A238267: numbers with exactly n representations as 2^k1 p1^k2 + 2^k3 p2^k4

Source: https://oeis.org/A238267
Credit: Sudharsan Rajendiran

A238267(n) is the number of integers that can be written in the form 2^k1 * p1^k2 + 2^k3 * p2^k4 in
exactly n distinct ways, where p1, p2 are odd primes and k1, k2, k3, k4 are nonnegative integers.
The entry conjectures that a(n) > 0 for all n > 0, i.e. for every n ≥ 1 some integer has exactly n
such representations.

Conventions: a summand is a number of the form 2^a * p^c with p an odd prime and a, c ≥ 0 (this
includes the powers of 2); a way of writing m is an unordered pair of summands x ≤ m - x with sum m.
This reading reproduces the data (for example 2 = 1 + 1 and 3 = 1 + 2 are the only numbers with one
way, so a(1) = 2).
-/

namespace OMA.S_oeis_a238267

/-- x has the form 2^a * p^c with p an odd prime. -/
def IsForm (x : ℕ) : Prop := ∃ a c p : ℕ, p.Prime ∧ Odd p ∧ x = 2 ^ a * p ^ c

open Classical in
/-- The number of ways to write m as x + y with x ≤ y both of the form 2^a * p^c. -/
noncomputable def ways (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter fun x => 2 * x ≤ m ∧ IsForm x ∧ IsForm (m - x)).card

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, ways m = n := by
  sorry

end OMA.S_oeis_a238267
