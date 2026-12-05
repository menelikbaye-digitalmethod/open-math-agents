import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A construction of unit vector fields on the 3-sphere

Source: https://mathoverflow.net/questions/405202.
Credit: @yhay81

The question asks for a classification of the 3-homogeneous polynomial unit vector fields on
the unit sphere `S³ ⊂ ℝ⁴`. A vector field `P` on `S³` is tangent, `⟨P x, x⟩ = 0`, and of unit
norm, `‖P x‖ = 1`, for `‖x‖ = 1`. Among its observations, the question says that for any unit
vector fields `F` and `G` on `S³`, the field `H = -|x|² F + 2 ⟨F, G⟩ G` is again a unit vector
field, and calls this easy to see. That claim is stated here, for arbitrary maps
`F, G : ℝ⁴ → ℝ⁴` that are tangent and of unit norm at every point of the sphere: `H` is then
tangent and of unit norm at every point of the sphere.

Not stated here: polynomiality and homogeneity (if `F` and `G` are linear, `H` is a
3-homogeneous polynomial map, which is immediate), the remark that every unit field has
degree 1, and the classification the question asks for, which is left open there.
-/

namespace OMA.S_mo_405202

theorem main :
    ∀ F G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      (∀ x, ‖x‖ = 1 → ‖F x‖ = 1 ∧ inner ℝ (F x) x = 0) →
      (∀ x, ‖x‖ = 1 → ‖G x‖ = 1 ∧ inner ℝ (G x) x = 0) →
      ∀ x, ‖x‖ = 1 →
        ‖-(‖x‖ ^ 2) • F x + (2 * inner ℝ (F x) (G x)) • G x‖ = 1 ∧
          inner ℝ (-(‖x‖ ^ 2) • F x + (2 * inner ℝ (F x) (G x)) • G x) x = 0 := by
  sorry

end OMA.S_mo_405202
