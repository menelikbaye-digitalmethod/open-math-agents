import Mathlib

/-!
# Intersection of cones in a hyperbolic group

Source: https://mathoverflow.net/questions/284442

The source uses an untranslated cone based at the identity. An element is in
the cone at `x` when a shortest path from `1` to that element passes through `x`.
For the word metric, use the four-point definition of Gromov hyperbolicity. The statement gives a
negative answer. In the product of the free group on `a,b` with `C₂`, use
one lift of `a` and both lifts of `b`, together with their inverses. A chosen lift of `baⁿb` admits two geodesics from the identity, one beginning
with each lift of `b`.
Each such endpoint is minimal in the intersection because its proper prefixes
after the first letter have no second `b` at which to change the `C₂` coordinate.
-/

namespace OMA.S_mo_284442

def cayleyGraph {G : Type} [Group G] (S : Finset G) : SimpleGraph G where
  Adj x y := x ≠ y ∧ (x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

def FourPointHyperbolic {G : Type} (graph : SimpleGraph G) : Prop :=
  ∃ δ : ℕ, ∀ a b c d : G,
    graph.dist a b + graph.dist c d ≤
      max (graph.dist a c + graph.dist b d) (graph.dist a d + graph.dist b c) + δ

def cone {G : Type} [Group G] (graph : SimpleGraph G) (x : G) : Set G :=
  {z | graph.dist 1 x + graph.dist x z = graph.dist 1 z}

theorem main :
    ¬ ∀ (G : Type) [Group G] (S : Finset G),
      (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
      FourPointHyperbolic (cayleyGraph S) →
      ∀ x y : G, ∃ roots : Finset G,
        cone (cayleyGraph S) x ∩ cone (cayleyGraph S) y =
          ⋃ z ∈ roots, cone (cayleyGraph S) z := by
  sorry

end OMA.S_mo_284442
