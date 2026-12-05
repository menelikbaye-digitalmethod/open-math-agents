import Mathlib

/-!
# Parity criterion for gauge equivalence of edge signatures

Simonetta Abenda and Petr G. Grinevich, *Geometric nature of relations on
plabic graphs and totally non-negative Grassmannians*, Lemma 6.1.
https://arxiv.org/abs/2111.05782

Every edge lies on a directed walk from a boundary source to a boundary
sink. Two signatures differ by a vertex gauge vanishing at the boundary
exactly when they have the same parity on boundary walks and closed
cycles. The walk formulation encodes the simple path and cycle tests
together, since loops can be removed from a walk and counted separately.
The proof uses only the boundary reachability condition of a PBDTP graph.
-/

namespace OMA.S_arxiv_2111_05782

def pathParity {V : Type} [Quiver V] (ε : ∀ {u v : V}, Quiver.Hom u v → ZMod 2)
    {u : V} : ∀ {v : V}, Quiver.Path u v → ZMod 2
  | _, .nil => 0
  | _, .cons p e => pathParity ε p + ε e

theorem main : ∀ (V : Type) [Quiver V] (source sink : V → Prop)
    (ε₁ ε₂ : ∀ {u v : V}, Quiver.Hom u v → ZMod 2),
    (∀ (u v : V), Quiver.Hom u v → ∃ s t, source s ∧ sink t ∧
      Nonempty (Quiver.Path s u) ∧ Nonempty (Quiver.Path v t)) →
    ((∃ η : V → ZMod 2, (∀ v, source v ∨ sink v → η v = 0) ∧
      ∀ (u v : V) (e : Quiver.Hom u v), ε₂ e = ε₁ e + η u + η v) ↔
    (∀ s t, source s → sink t → ∀ p : Quiver.Path s t, pathParity ε₁ p = pathParity ε₂ p) ∧
    (∀ v, ∀ p : Quiver.Path v v, pathParity ε₁ p = pathParity ε₂ p)) := by
  sorry

end OMA.S_arxiv_2111_05782
