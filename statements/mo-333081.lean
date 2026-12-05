import Mathlib

/-!
# Generalized graph-minor theorem?

Source: https://mathoverflow.net/questions/333081

The question explicitly conjectures that GM fails for countably infinite
collections of countable graphs and holds for collections of size ℵ₁.
-/

namespace OMA.S_mo_333081

universe u

/-- A minor model assigns each vertex of `H` a connected branch set in `G`.
Distinct branch sets are disjoint, and each edge of `H` is realized by an edge of `G`. -/
def IsMinor {V W : Type u} (H : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∃ B : V → Set W,
    (∀ v, (G.induce (B v)).Connected) ∧
    Pairwise (fun v w => Disjoint (B v) (B w)) ∧
    ∀ ⦃v w⦄, H.Adj v w → ∃ x ∈ B v, ∃ y ∈ B w, G.Adj x y

/-- An indexed collection of `κ` distinct graph isomorphism classes, each with
fewer than `vertexBound` vertices, contains two distinct members comparable by minors. -/
def GM (κ vertexBound : Cardinal.{u}) : Prop :=
  ∀ (I : Type u) (V : I → Type u) (G : ∀ i, SimpleGraph (V i)),
    Cardinal.mk I = κ →
    (∀ i, Cardinal.mk (V i) < vertexBound) →
    Pairwise (fun i j => ¬ Nonempty (G i ≃g G j)) →
    ∃ i j, i ≠ j ∧ IsMinor (G i) (G j)

theorem main :
    ¬ GM.{u} Cardinal.aleph0 (Cardinal.aleph 1) ∧
      GM.{u} (Cardinal.aleph 1) (Cardinal.aleph 1) := by
  sorry

end OMA.S_mo_333081
