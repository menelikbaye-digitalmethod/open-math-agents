import Mathlib

/-! # Exactness for a sheaf sandwiched between line bundles
https://mathoverflow.net/questions/418300

Stalkwise formulation of the tensor-exactness question. Trivialize the four
line bundles at the point; the middle submodule becomes an ideal I. The
argument works over any stalk ring, without dimension or regularity bounds.
-/
namespace OMA.S_mo_418300
open TensorProduct
open scoped TensorProduct

theorem main : ∀ (R : Type) [CommRing R] (I : Ideal R)
    (_lower : R →ₗ[R] I), Function.Injective _lower →
    ∀ (Q : Type) [AddCommGroup Q] [Module R Q] (f : R →ₗ[R] R) (g : R →ₗ[R] Q),
    Function.Injective f → Function.Exact f g → Function.Surjective g →
    Function.Injective (f.rTensor I) ∧ Function.Exact (f.rTensor I) (g.rTensor I) ∧
    Function.Surjective (g.rTensor I) := by sorry
end OMA.S_mo_418300
