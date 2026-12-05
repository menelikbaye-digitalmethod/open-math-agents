import Mathlib

/-!
# Comodule structure on finite dimensional Hopf algebra

Source: https://mathoverflow.net/questions/269372
Credit: @marcusbuffett

Use the right regular coaction on H, so that convolution by g occurs on the
right of f. The trivial coaction is a ↦ a ⊗ 1, or 1 ⊗ a when written with
the tensor factors interchanged.
-/

open TensorProduct WithConv

namespace OMA.S_mo_269372

/-- The tensor map for a morphism out of the right regular comodule. -/
def regularComponent (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    (f : Module.Dual k H) : H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ
    TensorProduct.map f LinearMap.id ∘ₗ Coalgebra.comul

/-- The dual coaction is the tensor corresponding to x ↦ ∑ f(x₁) x₂. -/
noncomputable def dualCoaction (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] (f : Module.Dual k H) : Module.Dual k H ⊗[k] H :=
  (dualTensorHomEquiv k H H).symm (regularComponent k H f)

theorem main : ∀ (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] (f : Module.Dual k H),
    (dualCoaction k H f = f ⊗ₜ[k] (1 : H) ↔
      ∀ x, regularComponent k H f x = f x • (1 : H)) ∧
    ((∀ x, regularComponent k H f x = f x • (1 : H)) ↔
      ∀ g : Module.Dual k H, toConv f * toConv g = g 1 • toConv f) := by
  sorry

end OMA.S_mo_269372
