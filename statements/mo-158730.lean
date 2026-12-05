import Mathlib

/-!
# Birkhoff orthogonal of a Banach space in its bidual

Source: https://mathoverflow.net/questions/158730 (M.González, CC BY-SA 3.0).
Credit: @jeremyfo

The source: let `X` be a Banach space embedded in `X**` in the usual way. We consider the set
`O_X := {x** ∈ X** : ‖x** - x‖ ≥ ‖x‖ for all x ∈ X}`. Suppose that `X` is (isometrically) a
dual space with unique predual `X_*`. Hence `X** = X ⊕ X_*^⊥` and, since the associated
projection `X** → X` has norm one, `X_*^⊥ ⊂ O_X`. Question: is it true in this special case
that `X_*^⊥ = O_X`?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Banach spaces are over the real numbers.
* That `X` is isometrically a dual space with predual `X_*` is given by a Banach space `Z`
  (the predual `X_*`) and a surjective linear isometry `e` from `X` onto the dual `Z*`. Then
  `X_*^⊥` is the set of the functionals in `X**` that vanish on the canonical image of `Z`
  in `X*`: the image of `z ∈ Z` is the functional `x ↦ (e x)(z)` on `X`.
* `X` has a unique predual when every Banach space `W` whose dual is isometrically isomorphic
  to `X` is isometrically isomorphic to `Z`; the spaces `W` range over the universe of `X`.

Status (not part of the statement): no answer was posted under the source; the comments point
to a survey without settling the question.
-/

namespace OMA.S_mo_158730

universe u

theorem main :
    ∀ (X Z : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      (e : X ≃ₗᵢ[ℝ] StrongDual ℝ Z),
      (∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W],
        Nonempty (StrongDual ℝ W ≃ₗᵢ[ℝ] X) → Nonempty (W ≃ₗᵢ[ℝ] Z)) →
      {φ : StrongDual ℝ (StrongDual ℝ X) |
          ∀ x : X, ‖x‖ ≤ ‖φ - NormedSpace.inclusionInDoubleDual ℝ X x‖} =
        {φ : StrongDual ℝ (StrongDual ℝ X) |
          ∀ z : Z, φ ((NormedSpace.inclusionInDoubleDual ℝ Z z).comp
            (e.toContinuousLinearEquiv : X →L[ℝ] StrongDual ℝ Z)) = 0} := by
  sorry

end OMA.S_mo_158730
