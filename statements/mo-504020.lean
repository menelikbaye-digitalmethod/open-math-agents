import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Condition for dual of operator systems to be isomorphic

Source: https://mathoverflow.net/questions/504020.
Credit: @yhay81

The question asks whether an affine homeomorphism between the state spaces of the duals of two
unital separable operator systems forces the duals to be isometrically isomorphic. A comment on
the question recalls a well-known example of operator systems that are order isomorphic but not
isometric: `{a + b z + c z̄ : a, b, c ∈ ℂ} ⊂ C(𝕋)` and `{[[a, 2b], [2c, a]] : a, b, c ∈ ℂ} ⊂ M₂(ℂ)`.
It states that in both cases the element is positive if and only if `c = b̄` and `a ≥ 2|b|`.

Stated here: that positivity criterion, for both operator systems. Positivity in `ℂ` is the
order of `Mathlib` (`open ComplexOrder`; `0 ≤ w` means that `w` is real and nonnegative), so `((2 * |b| : ℝ) : ℂ) ≤ a`
says that `a` is real and `a ≥ 2|b|`.

* the function `z ↦ a + b z + c z̄` is positive on the unit circle (`0 ≤ a + b z + c z̄` for every
  `z` with `|z| = 1`) iff `c = b̄` and `a ≥ 2|b|`;
* the matrix `[[a, 2b], [2c, a]]` is positive semidefinite iff `c = b̄` and `a ≥ 2|b|`.

Not stated here: the actual question, and the remaining claims of the comments (that the natural
order isomorphism between the two operator systems is not isometric).
-/

namespace OMA.S_mo_504020

open ComplexOrder

/-- Both elements are positive iff `c = b̄` and `a ≥ 2|b|`. -/
theorem main :
    ∀ a b c : ℂ,
      ((∀ z : ℂ, ‖z‖ = 1 → 0 ≤ a + b * z + c * star z) ↔
          c = star b ∧ ((2 * ‖b‖ : ℝ) : ℂ) ≤ a) ∧
      ((!![a, 2 * b; 2 * c, a] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef ↔
          c = star b ∧ ((2 * ‖b‖ : ℝ) : ℂ) ≤ a) := by
  sorry

end OMA.S_mo_504020
