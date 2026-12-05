import Mathlib

/-!
# OEIS A281789: conjecture on square terms

Source: https://oeis.org/A281789

Credit: @max-otc

Claim: if a term n of A281789 is a perfect square, then 10000*n is also a term.
Conventions: n ≥ 1. n^3-1 is a sum of cubes 'in 1 way' when exactly one pair 1 ≤ a ≤ b of positive integers has a^3+b^3 = n^3-1.
It is a difference of cubes 'in 2 ways' when exactly two pairs 1 ≤ b < a have a^3-b^3 = n^3-1; this count includes the trivial pair (n,1).
Not stated here: the comment about n^3+1.
-/

namespace OMA.S_oeis_a281789

/-- n is a term: n^3-1 is a sum of two positive cubes in exactly 1 way and a difference of two positive cubes in exactly 2 ways. -/
def IsTerm (n : ℕ) : Prop :=
  1 ≤ n ∧
  Set.ncard {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 ^ 3 + p.2 ^ 3 = n ^ 3 - 1} = 1 ∧
  Set.ncard {p : ℕ × ℕ | 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ^ 3 = p.2 ^ 3 + (n ^ 3 - 1)} = 2

theorem main : ∀ n : ℕ, IsTerm n → (∃ m : ℕ, n = m ^ 2) → IsTerm (10000 * n) := by
  sorry

end OMA.S_oeis_a281789
