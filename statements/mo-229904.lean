import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# odd length Chevalley relations (in rank two)

Source: https://mathoverflow.net/questions/229904
Credit: @yhay81

The question states that the unipotent radical `N` of a Borel subgroup of the complex group of
type `A₂` is presented by two one-parameter subgroups `x₁, x₂ : ℂ → N` with the relation
`x₁(a) x₂(b) x₁(c) = x₂(bc/(a+c)) x₁(a+b) x₂(ab/(a+c))`.

Here `N` is realized as usual as the upper unitriangular `3 × 3` complex matrices, with
`x₁(a) = 1 + a E₁₂` and `x₂(b) = 1 + b E₂₃`. Formalized: the relation as written fails
(already for `a = 1`, `b = 2`, `c = 5`, where the `(1,2)` entries are `a + c = 6` and
`a + b = 3`), while the relation with the middle factor `x₁(a + c)` holds for all `a, b, c`
with `a + c ≠ 0`. So the `a + b` in the question appears to be a misprint for `a + c`.

Not stated here: the `B₂` and `G₂` relations, and the claim that the relations present `N`.
-/

namespace OMA.S_mo_229904

/-- `x₁(a) = 1 + a E₁₂`. -/
def x₁ (a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![1, a, 0; 0, 1, 0; 0, 0, 1]

/-- `x₂(b) = 1 + b E₂₃`. -/
def x₂ (b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, b; 0, 0, 1]

/-- The `A₂` relation as written in the question fails, and its corrected form (middle factor
`x₁(a + c)`) holds. -/
theorem main :
    (¬ ∀ a b c : ℂ, a + c ≠ 0 →
        x₁ a * x₂ b * x₁ c = x₂ (b * c / (a + c)) * x₁ (a + b) * x₂ (a * b / (a + c))) ∧
      ∀ a b c : ℂ, a + c ≠ 0 →
        x₁ a * x₂ b * x₁ c = x₂ (b * c / (a + c)) * x₁ (a + c) * x₂ (a * b / (a + c)) := by
  sorry

end OMA.S_mo_229904
