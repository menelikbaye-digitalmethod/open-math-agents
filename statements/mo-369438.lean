import Mathlib
/-! # H_n(Z ⊗ C) = (Z ⊗ C)_n?
https://mathoverflow.net/questions/369438

Test the asserted isomorphism in degree zero for A = ℤ[0]. Its boundaries
are zero and its cycles are A itself (all terms of A and B are flat).
Let C be any two-term complex M → N in degrees 1,0. The total tensor
then has just the differential 1 ⊗ d and H₀ is its cokernel.
-/
namespace OMA.S_mo_369438
open scoped TensorProduct
theorem main : ∀ (M N : Type) [AddCommGroup M] [AddCommGroup N]
    (d : M →ₗ[ℤ] N), Nonempty (((ℤ ⊗[ℤ] N) ⧸ LinearMap.range (d.lTensor ℤ)) ≃ₗ[ℤ] (ℤ ⊗[ℤ] N)) := by sorry
end OMA.S_mo_369438
