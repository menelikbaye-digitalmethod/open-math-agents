import Mathlib

/-!
Source: https://mathoverflow.net/questions/233187
Credit: @joaonevess

The question asks: Does the category $BiGraph$ have products and coproducts?
The specified open sets satisfy $t \in U$ and $(p,t) \in ad$ implies $p \in U$.

A graph has a vertex type, its designated set of places, and an incidence from a place
to a transition. Transitions are the complement of the places. Incidence records each
undirected edge once, from its place to its transition. Opens have the stipulated
place-border property. A map is a function whose inverse images preserve opens,
with no requirement to preserve the vertex designations. Products and coproducts
are expressed by the binary universal properties with continuous maps.

The posted answer proposes the graph product and disjoint union. The product
claim is false for the specified maps: the universal property for two single edges
would force three distinct vertices with successive incidences, which is impossible.
The disjoint union does satisfy the coproduct property.
-/

namespace OMA.S_mo_233187

structure BiGraph where
  V : Type
  place : Set V
  edge : V → V → Prop
  edge_parts : ∀ {p t}, edge p t → p ∈ place ∧ t ∉ place

def IsOpen (G : BiGraph) (U : Set G.V) : Prop :=
  ∀ ⦃p t⦄, t ∈ U → G.edge p t → p ∈ U

def IsMap (G H : BiGraph) (f : G.V → H.V) : Prop :=
  ∀ U, IsOpen H U → IsOpen G (f ⁻¹' U)

def HasProduct (G H : BiGraph) : Prop :=
  ∃ (P : BiGraph) (p : P.V → G.V) (q : P.V → H.V),
    IsMap P G p ∧ IsMap P H q ∧
      ∀ (Z : BiGraph) (f : Z.V → G.V) (g : Z.V → H.V),
        IsMap Z G f → IsMap Z H g →
          ∃! h : Z.V → P.V, IsMap Z P h ∧ ∀ z, p (h z) = f z ∧ q (h z) = g z

def HasCoproduct (G H : BiGraph) : Prop :=
  ∃ (P : BiGraph) (i : G.V → P.V) (j : H.V → P.V),
    IsMap G P i ∧ IsMap H P j ∧
      ∀ (Z : BiGraph) (f : G.V → Z.V) (g : H.V → Z.V),
        IsMap G Z f → IsMap H Z g →
          ∃! h : P.V → Z.V, IsMap P Z h ∧
            (∀ x, h (i x) = f x) ∧ (∀ y, h (j y) = g y)

theorem main : (∀ G H, HasProduct G H) ∧ (∀ G H, HasCoproduct G H) := by
  sorry

end OMA.S_mo_233187
