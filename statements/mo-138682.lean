import Mathlib

/-!
# Colimits of complete join semilattices

Source: https://mathoverflow.net/questions/138682
Credit: @marcusbuffett

Use subsets of the disjoint union of the stages. A subset is closed if
it treats an arbitrary join as belonging exactly when all its summands
belong, and treats an element and its transition image identically.
Joins in the colimit are closures of unions.
-/

open Set

namespace OMA.S_mo_138682

def Compatible {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) (S : Set (Sigma X)) : Prop :=
  (∀ (i : I) (u : Set (X i)), (⟨i, sSup u⟩ : Sigma X) ∈ S ↔
      ∀ x ∈ u, (⟨i, x⟩ : Sigma X) ∈ S) ∧
  ∀ i j (h : i ≤ j) (x : X i), (⟨j, f i j h x⟩ : Sigma X) ∈ S ↔
    (⟨i, x⟩ : Sigma X) ∈ S

def hull {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) (A : Set (Sigma X)) : Set (Sigma X) :=
  ⋂₀ {S | A ⊆ S ∧ Compatible f S}

abbrev ClosedSets {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) :=
  {S : Set (Sigma X) // Compatible f S}

theorem main :
    ∀ (I : Type) [Preorder I] (X : I → Type) [∀ i, CompleteLattice (X i)]
      (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)),
      ∃ (J : Set (ClosedSets f) → ClosedSets f) (e : ∀ i, X i → ClosedSets f),
        (∀ S, (J S).val = hull f (⋃₀ (Subtype.val '' S))) ∧
        (∀ (A : Set (ClosedSets f)) (S : ClosedSets f), (J A).val ⊆ S.val ↔ ∀ T : ClosedSets f, T ∈ A → T.val ⊆ S.val) ∧
        (∀ i x, (e i x).val = hull f {⟨i, x⟩}) ∧
        (∀ i u, e i (sSup u) = J (e i '' u)) ∧
        (∀ i j (h : i ≤ j) x, e j (f i j h x) = e i x) ∧
        ∀ (Y : Type) [CompleteLattice Y] (g : ∀ i, sSupHom (X i) Y),
          (∀ i j (h : i ≤ j) x, g j (f i j h x) = g i x) →
          ∃! G : ClosedSets f → Y,
            (∀ S, G (J S) = sSup (G '' S)) ∧ ∀ i x, G (e i x) = g i x := by
  sorry

end OMA.S_mo_138682
