import Mathlib

/-!
# Simultaneous kernel on a finite tensor product

Peter Gothen, André Oliveira, and Rodrigo Pereira, *Zero velocity
Lagrangians in the Hitchin system*, Lemma 6.5.
https://arxiv.org/abs/2609.38548

Apply each endomorphism to its own tensor factor and the identity to the
other factors. The joint kernel of these coordinate maps is the image of
the tensor product of the individual kernels under their natural inclusion.
The finite direct sum target is represented by a finite product.
-/

namespace OMA.S_arxiv_2609_38548

open scoped TensorProduct

noncomputable def coordinate {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (A : ∀ i, V i →ₗ[ℂ] V i) (i : ι) :
    (⨂[ℂ] j, V j) →ₗ[ℂ] (⨂[ℂ] j, V j) := by
  classical
  exact PiTensorProduct.map (Function.update (fun j => LinearMap.id) i (A i))

theorem main : ∀ {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (A : ∀ i, V i →ₗ[ℂ] V i),
    LinearMap.ker (LinearMap.pi (coordinate A)) =
      LinearMap.range (PiTensorProduct.mapIncl (fun i => LinearMap.ker (A i))) := by
  sorry

end OMA.S_arxiv_2609_38548
