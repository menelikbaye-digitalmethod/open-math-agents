import Mathlib

open scoped Gradient

namespace OMA.S_mo_332826

/-- Source: https://mathoverflow.net/questions/332826
With the Lie expression interpreted as the Lie bracket of the gradient vector
fields, a suitable constant choice g ≠ f satisfies both requested conditions for
every f, harmonic or not: its gradient and the bracket both vanish. This is
a degenerate solution; no nonconstant g is claimed. -/
theorem main : ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ,
    ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ,
      g ≠ f ∧ ∀ x, inner ℝ (∇ f x) (∇ g x) = 0 ∧
        VectorField.lieBracket ℝ (∇ f) (∇ g) x = 0 := by
  sorry

end OMA.S_mo_332826