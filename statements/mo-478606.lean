import Mathlib

/-!
# Rigid plane curves

Source: https://mathoverflow.net/questions/478606
Credit: @huddster2000

The question (D. S. Lipham): a curve is a continuous one-to-one image of the real line `ℝ`. A
space `X` is rigid if the only homeomorphism of `X` onto itself is the identity. Is there a
rigid curve in the plane?

The asker adds that he is specifically interested in self-entwined curves (no open set meets the
curve in an arc) and is willing to assume the curves smooth; these are preferences, not part of
the question, and are not imposed here.

Conventions:
* The plane is `ℝ × ℝ` with the product topology. A curve in the plane is the range of a
  continuous injective map `f : ℝ → ℝ × ℝ`, with the subspace topology.
* Rigid: every self-homeomorphism of the curve is the identity.
* The source asks a yes/no question; `main` states the affirmative answer, and a disproof
  answers no.
-/

namespace OMA.S_mo_478606

/-- A topological space is rigid if its only self-homeomorphism is the identity. -/
def IsRigid (X : Type) [TopologicalSpace X] : Prop :=
  ∀ h : X ≃ₜ X, ∀ x : X, h x = x

/-- There is a rigid curve in the plane. -/
theorem main :
    ∃ f : ℝ → ℝ × ℝ, Continuous f ∧ Function.Injective f ∧ IsRigid (Set.range f) := by
  sorry

end OMA.S_mo_478606
