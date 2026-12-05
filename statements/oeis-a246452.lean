import Mathlib

/-!
# OEIS A246452: minimal decompositions of terms of A005574 as sums of two terms of A005574

Source: https://oeis.org/A246452
Credit: Sudharsan Rajendiran

Let `A` be the set of numbers `m` with `m^2 + 1` prime (A005574: 1, 2, 4, 6, 10, ...). A246452
lists, for each `m > 1` in `A`, the pair `(a, b)` with `m = a + b`, `a ≤ b`, both in `A` and `a`
minimal. The entry conjectures that for `n > 1`, A005574(n) = a + b with `a` and `b` in A005574;
i.e. such a pair always exists (J. K. Andersen, Aug 2014; apparently already considered by
Goldbach). We state: every `m > 1` with `m^2 + 1` prime is a sum `a + b` of two numbers with
`a^2 + 1` and `b^2 + 1` prime.

Conventions: `n > 1` in A005574 (offset 1, A005574(1) = 1) is the same as `m > 1`; `0` is not in
`A` since `0^2 + 1 = 1` is not prime.
-/

namespace OMA.S_oeis_a246452

/-- Membership in A005574: `m^2 + 1` is prime. -/
def InA (m : ℕ) : Prop := (m ^ 2 + 1).Prime

/-- Conjecture: every term `m > 1` of A005574 is a sum of two terms of A005574. -/
theorem main : ∀ m : ℕ, InA m → 1 < m → ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  sorry

end OMA.S_oeis_a246452
