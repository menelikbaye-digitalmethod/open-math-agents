import Mathlib

/-!
# Locally direct product subsets of a topological Cartesian product

arXiv 1908.05624 (A remark on locally direct product subsets in a topological Cartesian
space) considers topological spaces `X`, `Y` and a path-connected closed set `C ⊆ X × Y`
that is locally a direct product: for every `(a, b) ∈ X × Y` there are an open set `U ⊆ X`,
an open set `V ⊆ Y`, and subsets `I ⊆ U`, `J ⊆ V` with `(a, b) ∈ U × V` and
`C ∩ (U × V) = I × J`. The paper proves that such a set is globally a direct product:
`C = A × B` for some `A ⊆ X` and `B ⊆ Y`. This file states that theorem.
-/

namespace OMA.S_arxiv_1908_05624

universe u v

/-- `C` is locally a direct product: every point of `X × Y` has an open box `U × V` around it
on which `C` agrees with a product `I × J` of subsets `I ⊆ U` and `J ⊆ V`. -/
def IsLocallyDirectProduct {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (C : Set (X × Y)) : Prop :=
  ∀ p : X × Y, ∃ U : Set X, ∃ V : Set Y, ∃ I : Set X, ∃ J : Set Y,
    IsOpen U ∧ IsOpen V ∧ I ⊆ U ∧ J ⊆ V ∧ p ∈ U ×ˢ V ∧ C ∩ U ×ˢ V = I ×ˢ J

/-- A path-connected closed set that is locally a direct product is globally a direct
product (arXiv 1908.05624). -/
theorem main : ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    (C : Set (X × Y)), IsClosed C → IsPathConnected C → IsLocallyDirectProduct C →
    ∃ A : Set X, ∃ B : Set Y, C = A ×ˢ B := by sorry

end OMA.S_arxiv_1908_05624
