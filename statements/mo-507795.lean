import Mathlib
/-! # Generalized antipode of bialgebras with respect to a given homomorphism
Source: https://mathoverflow.net/questions/507795

The proposed general existence of a convolution inverse for a bialgebra
homomorphism is false, as shown by the monoid bialgebra of `ℕ`.
-/
namespace OMA.S_mo_507795
abbrev A := MonoidAlgebra ℂ (Multiplicative ℕ)
 theorem main : ¬ ∃ S : A →ₗ[ℂ] A,
    (∀ a, LinearMap.mul' ℂ A (TensorProduct.map (BialgHom.id ℂ A).toLinearMap S (Coalgebra.comul a)) = algebraMap ℂ A (Coalgebra.counit a)) ∧
    (∀ a, LinearMap.mul' ℂ A (TensorProduct.map S (BialgHom.id ℂ A).toLinearMap (Coalgebra.comul a)) = algebraMap ℂ A (Coalgebra.counit a)) := by sorry
end OMA.S_mo_507795
