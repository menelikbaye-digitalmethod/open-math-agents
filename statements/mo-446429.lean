import Mathlib

/-!
# A contractible subcomplex satisfying the stated extension condition

Source: https://mathoverflow.net/questions/446429

The answer is yes. In fact, for arbitrary abstract complexes, if the
subcomplex is proper, every vertex of it is an apex for the whole complex.
Thus the whole complex is either the original subcomplex or an actual cone.
For geometric realizations the result is also stated as literal
contractibility. No finiteness hypothesis is imposed on the complex.
-/
namespace OMA.S_mo_446429

open Geometry

theorem main :
    (∀ (V : Type) [DecidableEq V] (K A : PreAbstractSimplicialComplex V),
      A ≤ K →
      (∀ s ∈ K, s ∉ A → ∀ v : V, ({v} : Finset V) ∈ A → insert v s ∈ K) →
      K = A ∨ ∀ v : V, ({v} : Finset V) ∈ A → ∀ s ∈ K, insert v s ∈ K) ∧
    (∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [ContinuousAdd E] [ContinuousSMul ℝ E] [DecidableEq E]
      (K A : SimplicialComplex ℝ E),
      A.faces ⊆ K.faces →
      (∀ s ∈ K.faces, s ∉ A.faces → ∀ v ∈ A.vertices, insert v s ∈ K.faces) →
      ContractibleSpace A.space → ContractibleSpace K.space) := by
  sorry

end OMA.S_mo_446429
