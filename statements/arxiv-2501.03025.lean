import Mathlib

/-!
# Inner-product preserving normalizations are inverse adjoints

Adam Brown, Kanstantsin Pashkovich, and Levent Tunçel,
*Normalizations of factorizations over convex cones and their effects on
extension complexity*, Lemma 1.
https://arxiv.org/abs/2501.03025

Suppose two spanning subsets of a regular cone and its dual are mapped
bijectively to new subsets, preserving every cross inner product. The
two bijections extend to linear automorphisms of the ambient Euclidean
space, and the second automorphism is the adjoint of the first inverse.
-/

namespace OMA.S_arxiv_2501_03025

open scoped InnerProductSpace

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (C : ProperCone ℝ E),
    (∀ x : E, x ∈ C → -x ∈ C → x = 0) →
    (interior (C : Set E)).Nonempty →
    ∀ (A B A' B' : Set E), A ⊆ C → A' ⊆ C →
    B ⊆ (PointedCone.dual (innerₗ E) (C : Set E) : Set E) →
    B' ⊆ (PointedCone.dual (innerₗ E) (C : Set E) : Set E) →
    Submodule.span ℝ A = ⊤ → Submodule.span ℝ B = ⊤ →
    ∀ (g : A ≃ A') (q : B ≃ B'),
    (∀ (a : A) (b : B), ⟪(a : E), (b : E)⟫_ℝ = ⟪(g a : E), (q b : E)⟫_ℝ) →
    ∃ G Q : E ≃ₗ[ℝ] E, (∀ a : A, G a = g a) ∧ (∀ b : B, Q b = q b) ∧
      Q.toLinearMap = G.symm.toLinearMap.adjoint := by
  sorry

end OMA.S_arxiv_2501_03025
