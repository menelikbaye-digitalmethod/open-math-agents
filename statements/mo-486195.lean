import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Defs

/-!
# Is it ever decidable if a finite set of identities implies a non-reflexive identity?

Source: https://mathoverflow.net/questions/486195
Credit: @yhay81

The question asks whether implication between identities of a binary operation is ever
decidable for a fixed non-reflexive target identity. In a comment, Daniel Wagner recalls an
implication between ring identities that he likes (a theorem of Jacobson): if a ring satisfies
`x^3 = x` for all `x`, then it also satisfies `x y = y x` for all `x, y`.

That theorem is stated here for every ring (associative with `1`, not assumed commutative).

Not stated here: the question's decidability problem.
-/

namespace OMA.S_mo_486195

/-- A ring in which `x^3 = x` for every `x` is commutative. -/
theorem main :
    ∀ (R : Type) [Ring R], (∀ x : R, x ^ 3 = x) → ∀ x y : R, x * y = y * x := by
  sorry

end OMA.S_mo_486195
