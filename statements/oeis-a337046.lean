import Mathlib

/-!
# OEIS A337046: Integers n such that n! = x^2 + y^3 + z^6 is soluble

Source: https://oeis.org/A337046
Credit: Sudharsan Rajendiran

A337046 lists the integers `n ≥ 0` such that `n! = x^2 + y^3 + z^6` for some nonnegative integers
`x, y, z` (data: 0, 1, 2, 3, 4, 6, 8, 10, 14, 16, 17, 19, ...). The entry states the conjectures
that the natural density of the sequence is 1, that any sufficiently large `n` is in the sequence,
and (Conjecture III) that there is a fixed value `t` such that all integers `≥ t` are terms.

Conventions: membership is the predicate `IsTerm n`. We state Conjectures II/III (which are the
same assertion, and imply Conjecture I): there is `t` such that every `n ≥ t` is a term.
-/

namespace OMA.S_oeis_a337046

/-- `n` is a term of A337046: `n! = x^2 + y^3 + z^6` for some natural numbers `x, y, z`. -/
def IsTerm (n : ℕ) : Prop :=
  ∃ x y z : ℕ, n.factorial = x ^ 2 + y ^ 3 + z ^ 6

theorem main : ∃ t : ℕ, ∀ n : ℕ, t ≤ n → IsTerm n := by
  sorry

end OMA.S_oeis_a337046
