import Mathlib

/-!
# A basis of the unit cube with coordinate weight below the dimension

Source: https://mathoverflow.net/questions/125096

The question asks when a convex polytope in the real unit cube has a basis in the
cube for which the sum of the absolute coordinates is bounded by some weight
strictly below the dimension.

For every dimension at least two the entire cube satisfies this bound. In dimension
one the full interval is an obstruction to a bound valid for every polytope.

Formalization notes:
* Vectors in real dimension `d` are functions `Fin d → ℝ`. Membership in the cube
  is a coordinatewise bound between zero and one.
* The same basis and weight work simultaneously for all points of the cube. This
  is equivalent to asking for the bound for every polytope in the cube, since the
  cube itself is a polytope and a bound for the cube restricts to every subset.
* The vectors of `b` are the basis elements from the question. The coefficients
  of a vector are `b.repr v i`.
-/

namespace OMA.S_mo_125096

theorem main : ∀ d : ℕ, 0 < d →
    (2 ≤ d ↔ ∃ (b : Module.Basis (Fin d) ℝ (Fin d → ℝ)) (w : ℝ),
      w < (d : ℝ) ∧ (∀ i j, 0 ≤ b i j ∧ b i j ≤ 1) ∧
      ∀ v : Fin d → ℝ, (∀ j, 0 ≤ v j ∧ v j ≤ 1) →
        ∑ i : Fin d, |b.repr v i| ≤ w) := by
  sorry

end OMA.S_mo_125096
