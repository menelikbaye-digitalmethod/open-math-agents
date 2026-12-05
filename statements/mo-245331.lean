import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Complex.Basic

/-!
# Bott-type projections in C*-algebras

Source: https://mathoverflow.net/questions/245331
Credit: @yhay81

The question opens with the claim: for a unital C*-algebra `A` and `a ∈ A`, if `aa* + 1` is
invertible, then

  `β(a) = (aa* + 1)⁻¹ [[aa*, a], [a*, 1]]`

is an idempotent in `M₂(A)`, and then asks what `β(a)` means for the `K`-theory of `A`.

The opening claim is false when `a` and `a*` do not commute. Stated here is a counterexample
in the C*-algebra `A = M₂(ℂ)` (with `a* = star a`, the conjugate transpose). The element
`(aa* + 1)⁻¹` multiplies each entry of the block matrix from the left, and `M₂(A)` is realised
as the block matrices `Matrix.fromBlocks` indexed by `Fin 2 ⊕ Fin 2`. The statement says that
it is not true that `β(a)² = β(a)` for every `a ∈ M₂(ℂ)` with `aa* + 1` invertible (for
`a = [[0, 1], [0, 0]]` one entry of `β(a)` is `1/2` and the same entry of `β(a)²` is `1/4`).

Not stated here: the `K`-theory question, and corrected versions of the formula.
-/

namespace OMA.S_mo_245331

theorem main :
    ¬ ∀ a : Matrix (Fin 2) (Fin 2) ℂ, IsUnit (a * star a + 1) →
      Matrix.fromBlocks ((a * star a + 1)⁻¹ * (a * star a)) ((a * star a + 1)⁻¹ * a)
          ((a * star a + 1)⁻¹ * star a) (a * star a + 1)⁻¹ *
        Matrix.fromBlocks ((a * star a + 1)⁻¹ * (a * star a)) ((a * star a + 1)⁻¹ * a)
          ((a * star a + 1)⁻¹ * star a) (a * star a + 1)⁻¹ =
      Matrix.fromBlocks ((a * star a + 1)⁻¹ * (a * star a)) ((a * star a + 1)⁻¹ * a)
          ((a * star a + 1)⁻¹ * star a) (a * star a + 1)⁻¹ := by
  sorry

end OMA.S_mo_245331
