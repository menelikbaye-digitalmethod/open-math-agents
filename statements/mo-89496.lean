import Mathlib

/-!
# Basis-independent positive spectral subspaces

Source: https://mathoverflow.net/questions/89496

For a bounded self-adjoint operator with a Hilbert basis of eigenvectors, the closed span
of the positive basis vectors is recovered using only the kernels of T − λI for λ > 0.
The literal algebraic span of the selected basis vectors can depend on the basis. This
already occurs for the identity operator on real ℓ², where every basis vector is positive.
-/

open scoped lp

namespace OMA.S_mo_89496

noncomputable def positiveSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) : Submodule ℝ E :=
  (⨆ a : {a : ℝ // 0 < a}, LinearMap.ker
    (T.toLinearMap - (a : ℝ) • LinearMap.id)).topologicalClosure

theorem main :
    (∀ (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (T : E →L[ℝ] E) (b : HilbertBasis ι ℝ E) (a : ι → ℝ),
      IsSelfAdjoint T → (∀ i, T (b i) = a i • b i) →
      (Submodule.span ℝ (b '' {i | 0 < a i})).topologicalClosure = positiveSpace T) ∧
    (∃ (ι κ : Type) (b : HilbertBasis ι ℝ ℓ²(ℕ, ℝ)) (b' : HilbertBasis κ ℝ ℓ²(ℕ, ℝ)),
      Submodule.span ℝ (Set.range b) ≠ Submodule.span ℝ (Set.range b')) := by
  sorry

end OMA.S_mo_89496
