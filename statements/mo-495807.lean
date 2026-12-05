import Mathlib

/-!
# Jordan–Brouwer separation for immersed spheres

Source: https://mathoverflow.net/questions/495807

Let `f : 𝕊^{n-1} → ℝ^n` be an immersion. The complement `ℝ^n \ f(𝕊^{n-1})` may have
many connected components. Is at least one of them bounded?

Encoding: the immersion is given as the restriction to the unit sphere of a `C¹` map
`f : ℝ^n → ℝ^n`. (Every `C¹` map on the sphere extends to such a map, for example
radially.) The immersion condition says that the derivative of `f` at each point `x` of
the sphere is injective on the tangent space `{v | ⟪x, v⟫ = 0}`. We take `n ≥ 2`: for
`n = 1` the condition is vacuous and a constant map gives a counterexample.
The statement asserts the affirmative answer.
-/

namespace OMA.S_mo_495807

open Metric

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    ContDiff ℝ 1 f →
    (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ v : EuclideanSpace ℝ (Fin n),
      inner ℝ x v = 0 → fderiv ℝ f x v = 0 → v = 0) →
    ∃ y ∉ f '' sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Bornology.IsBounded
        (connectedComponentIn (f '' sphere (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ y) := by
  sorry

end OMA.S_mo_495807
