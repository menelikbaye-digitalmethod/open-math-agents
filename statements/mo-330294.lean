import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# An effective way for the minimization of $\left\|ABA^{-1}-C\right\|$

Source: https://mathoverflow.net/questions/330294.
Credit: @yhay81

The question asks for an algorithm minimizing `∑ ‖A Bᵢ A⁻¹ - Cᵢ‖` over (constrained) complex
`4 × 4` matrices `A`, and whether the minimizer is unique. A comment on the question asks whether
the minimum is attained at all: in the unrestricted problem (any invertible `A`), the matrix
`B = [[1, 1], [0, 1]]` cannot be conjugated to the identity exactly, but it can be conjugated
arbitrarily close to it.

That example is stated here, for `N = 1`, `B` as above and `C = 1` the `2 × 2` identity, over `ℂ`:
for every `ε > 0` some invertible `A` makes every entry of `A B A⁻¹ - 1` smaller than `ε` in
absolute value (so the infimum of `‖A B A⁻¹ - 1‖` is `0` for any matrix norm), and no invertible
`A` gives `A B A⁻¹ = 1` (so the infimum is not attained).

Not stated here: the algorithmic question, the constrained `4 × 4` problem of the question, and
the uniqueness question.
-/

namespace OMA.S_mo_330294

/-- The Jordan block `B = [[1, 1], [0, 1]]`. -/
def B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]

/-- `A B A⁻¹` comes arbitrarily close to the identity entrywise, but never equals it. -/
theorem main :
    (∀ ε : ℝ, 0 < ε → ∃ A : Matrix (Fin 2) (Fin 2) ℂ, IsUnit A.det ∧
        ∀ i j, ‖(A * B * A⁻¹ - 1) i j‖ < ε) ∧
      ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℂ, IsUnit A.det ∧ A * B * A⁻¹ = 1 := by
  sorry

end OMA.S_mo_330294
