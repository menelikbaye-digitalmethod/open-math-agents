import Mathlib

namespace OMA.S_arxiv_2402_16974

/-- Proposition 2.6.5 of Rankeya Datta, Karl Schwede, and Kevin Tucker,
*Finite generation of split-F-regular monoid algebras*, arXiv:2402.16974.
The image of a convex cone under quotient by the linear span of an extremal
subcone is strongly convex, encoded by `Salient`. -/
theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (C F : ConvexCone ℝ V), (0 : V) ∈ C → (F : Set V).Nonempty → F ≤ C →
      (∀ x ∈ C, ∀ y ∈ C, x + y ∈ F → x ∈ F ∧ y ∈ F) →
      (C.map (Submodule.span ℝ (F : Set V)).mkQ).Salient := by
  sorry

end OMA.S_arxiv_2402_16974
