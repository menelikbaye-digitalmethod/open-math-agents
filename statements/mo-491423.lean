import Mathlib

/-!
# Is uniform convexity a three-space property?

Source: https://mathoverflow.net/questions/491423 (asked by Evangelopoulos Foivos)

Question: suppose that `V ⊆ X` is a closed subspace of a normed space `X`, with both `V` and
`X / V` uniformly convex. Can one conclude that `X` is uniformly convex?

Formalization notes:
* Normed spaces are real normed spaces; `X / V` carries the quotient norm.
* Uniform convexity is Mathlib's `UniformConvexSpace`: for every `ε > 0` there is `δ > 0` such
  that unit vectors `x, y` with `‖x - y‖ ≥ ε` satisfy `‖x + y‖ ≤ 2 - δ`. This is equivalent to the
  sequential definition used in the question.
* `main` is the affirmative answer.
-/

namespace OMA.S_mo_491423

/-- If a closed subspace `V` of a real normed space `X` and the quotient `X / V` are uniformly
convex, then `X` is uniformly convex. -/
theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (V : Submodule ℝ X),
    IsClosed (V : Set X) → UniformConvexSpace V → UniformConvexSpace (X ⧸ V) →
      UniformConvexSpace X := by
  sorry

end OMA.S_mo_491423
