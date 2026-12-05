import Mathlib

/-!
# OEIS A351327: trajectories of the product-of-squares-of-nonzero-digits map that reach 1

Source: https://oeis.org/A351327
Credit: Sudharsan Rajendiran

A351327 lists the numbers whose trajectory under iteration of the map `f` (square of the product
of the nonzero decimal digits) includes 1. The entry (Feb 2022) conjectures that if `k` is a term,
then the number of iterations required to reach 1 is at most 3.

Conventions: `f k = (product of the nonzero digits of k)^2`, with the digits taken from
`Nat.digits 10 k`. Since `f 1 = 1`, reaching 1 within at most 3 iterations is equivalent to
`f^[3] k = 1`. Terms are positive integers, as in the entry.
-/

namespace OMA.S_oeis_a351327

/-- The square of the product of the nonzero decimal digits of `k`. -/
def f (k : ℕ) : ℕ := ((Nat.digits 10 k).filter (· ≠ 0)).prod ^ 2

/-- Membership in A351327: the trajectory of `k` under `f` includes 1. -/
def IsTerm (k : ℕ) : Prop := 0 < k ∧ ∃ i : ℕ, f^[i] k = 1

/-- Conjecture: every term reaches 1 in at most 3 iterations. -/
theorem main : ∀ k : ℕ, IsTerm k → f^[3] k = 1 := by
  sorry

end OMA.S_oeis_a351327
