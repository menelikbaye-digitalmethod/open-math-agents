import Mathlib

/-!
# Can the square of a universal self-map fail to be universal?

Source: https://mathoverflow.net/questions/130437
Credit: @petepp2

A continuous map `u : X → Y` is universal if for every continuous `f : X → Y` there is a point
`p ∈ X` with `f(p) = u(p)` (Holsztyński, early 1960s). Does there exist a topological space `X` and
a universal map `u : X → X` such that `u ∘ u` is not universal? (The poser is convinced that the
answer is yes, most likely with `X` a finite polyhedron.)

We state the positive answer.
-/

namespace OMA.S_mo_130437

/-- The self-map `u` of `X` is universal. -/
def Universal {X : Type} [TopologicalSpace X] (u : X → X) : Prop :=
  Continuous u ∧ ∀ f : X → X, Continuous f → ∃ p, f p = u p

/-- MathOverflow 130437: some universal self-map has a non-universal square. -/
theorem main : ∃ (X : Type) (_ : TopologicalSpace X) (u : X → X), Universal u ∧ ¬ Universal (u ∘ u) := by
  sorry

end OMA.S_mo_130437
