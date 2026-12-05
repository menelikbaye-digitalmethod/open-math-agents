import Mathlib

/-!
Source: https://mathoverflow.net/questions/80031
Credit: @joaonevess

The question proposes:
  (†) For all A-modules N, the set {M : α_(M,N) is an isomorphism}
  is closed under finite colimits, or equivalently, under cokernels.
It then asks:
  If A → B is flat, then † holds [...] What about the converse?

The posted answer discusses tensor evaluation and leaves the stated converse
undecided. The proof here uses † on the cokernel of A → A^l determined by a
single finite relation. Surjectivity of tensor evaluation on this cokernel
expresses the given relation as a combination of relations over A. This is
the equational criterion for flatness.

The ring homomorphism is expressed by the A-algebra structure on B. We use
the target Hom_A(M,N ⊗_A B) identified in the question by extension of
scalars. The canonical α sends f ⊗ b to the map m ↦ f(m) ⊗ b. Bijectivity
of this map expresses its being an isomorphism. For any A-linear
f : M₁ → M₂ the cokernel is M₂ modulo the range of f. The closure condition
says that whenever both sources M₁ and M₂ are in the class for a fixed N,
their cokernel of f is in the same class. The conclusion is module
flatness of B over A.
-/

namespace OMA.S_mo_80031

open scoped TensorProduct

universe u v

def alpha (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    (M N : Type u) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] :
    ((M →ₗ[A] N) ⊗[A] B) →ₗ[A] (M →ₗ[A] (N ⊗[A] B)) :=
  TensorProduct.rTensorHomToHomRTensor (RingHom.id A) M N B

def CokernelCriterion (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∀ (N M₁ M₂ : Type u) [AddCommGroup N] [Module A N]
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂] (f : M₁ →ₗ[A] M₂),
    Function.Bijective (alpha A B M₁ N) →
    Function.Bijective (alpha A B M₂ N) →
    Function.Bijective (alpha A B (M₂ ⧸ LinearMap.range f) N)

theorem main : ∀ (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B],
    CokernelCriterion A B → Module.Flat A B := by
  sorry

end OMA.S_mo_80031
