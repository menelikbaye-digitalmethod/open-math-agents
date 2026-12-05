import Mathlib

/-!
# Finite descent of an algebra with marked elements

Zinovy Reichstein, *Hilbert's 13th Problem for Algebraic Groups*, Lemma 2.1.
https://arxiv.org/abs/2204.13202

A finite-dimensional algebra over an extension field descends to a
finitely generated intermediate field. Its model can be taken inside
the original algebra, containing any prescribed finite set, and the
natural map after scalar extension is an algebra isomorphism.
-/

namespace OMA.S_arxiv_2204_13202

open scoped TensorProduct

theorem main : ∀ (k K A : Type*) [Field k] [Field K] [Algebra k K]
    [Ring A] [Algebra K A] [FiniteDimensional K A] (S : Finset A),
    ∃ K₀ : IntermediateField k K, K₀.FG ∧
      ∃ A₀ : Subalgebra K₀ A, (↑S : Set A) ⊆ A₀ ∧
        ∃ e : (K ⊗[K₀] A₀) ≃ₐ[K] A, ∀ (x : K) (a : A₀), e (x ⊗ₜ a) = x • (a : A) := by
  sorry

end OMA.S_arxiv_2204_13202
