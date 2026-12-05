import Mathlib

/-!
# Geometric interpretation for partial trace?

Source: https://mathoverflow.net/questions/200752
Credit: @marcusbuffett
-/

namespace OMA.S_mo_200752

open TensorProduct
open scoped TensorProduct BigOperators

/-- The partial trace is obtained by inserting the coevaluation of the traced space and contracting with evaluation. Its value is the sum of the diagonal blocks in any basis of that space. -/
theorem main : ∀ (K X Y U : Type) [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (f : X ⊗[K] U →ₗ[K] Y ⊗[K] U)
    (ι : Type) [Fintype ι] (b : Module.Basis ι K U) (x : X),
    (TensorProduct.rid K Y)
      (TensorProduct.map LinearMap.id (contractRight K U)
        (TensorProduct.assoc K Y U (Module.Dual K U)
          (TensorProduct.map f LinearMap.id
            ((TensorProduct.assoc K X U (Module.Dual K U)).symm
              (x ⊗ₜ[K] coevaluation K U 1))))) =
    ∑ i, (TensorProduct.rid K Y)
      (TensorProduct.map LinearMap.id (b.coord i) (f (x ⊗ₜ[K] b i))) := by sorry

end OMA.S_mo_200752
