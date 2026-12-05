import Mathlib

namespace OMA.S_mo_480340

private abbrev GraphClass := (n : ℕ) → SimpleGraph (Fin n) → Prop

/-- The surjection identifies precisely the endpoints of one edge. Edges
between distinct quotient vertices are inherited from the original graph. -/
private def isEdgeContraction {n m : ℕ} (G : SimpleGraph (Fin n))
    (G' : SimpleGraph (Fin m)) : Prop :=
  ∃ a b : Fin n, G.Adj a b ∧ ∃ q : Fin n → Fin m, Function.Surjective q ∧
    (∀ x y, q x = q y ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
    (∀ u v, G'.Adj u v ↔ u ≠ v ∧ ∃ x y, q x = u ∧ q y = v ∧ G.Adj x y)

private def closedUnderContractions (C : GraphClass) : Prop :=
  ∀ n m G G', C n G → @isEdgeContraction n m G G' → C m G'

private def realizesAllFiniteGroups (C : GraphClass) : Prop :=
  ∀ (H : Type) [Group H] [Finite H], ∃ n G, C n G ∧
    ∃ φ : H →* Equiv.Perm (Fin n), Function.Injective φ ∧
      ∀ σ : Equiv.Perm (Fin n), (∃ h : H, φ h = σ) ↔
        ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y

/-- A bound on asymptotic dimension, expressed by covers of uniformly
bounded diameter and bounded multiplicity on balls of each radius.
Extended graph distance allows disconnected graphs. -/
private def hasAsymptoticDimensionAtMost (C : GraphClass) (d : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → ∃ D : ℕ, ∀ n G, C n G →
    ∃ cover : Finset (Set (Fin n)),
      (∀ x, ∃ U ∈ cover, x ∈ U) ∧
      (∀ U ∈ cover, ∀ x ∈ U, ∀ y ∈ U, G.edist x y ≤ (D : ℕ∞)) ∧
      (∀ x, {U | U ∈ cover ∧ ∃ y ∈ U, G.edist x y ≤ (r : ℕ∞)}.ncard ≤ d + 1)

/-- MathOverflow 480340 (https://mathoverflow.net/questions/480340/).
A contraction-closed class that realizes every finite group as a graph
automorphism group has infinite asymptotic dimension. This also implies
the stated conclusion about its Assouad–Nagata dimension. -/
theorem main :
    ∀ C : GraphClass, closedUnderContractions C → realizesAllFiniteGroups C →
      ∀ d : ℕ, ¬ hasAsymptoticDimensionAtMost C d := by
  sorry

end OMA.S_mo_480340
