import Mathlib

/-! Source: https://mathoverflow.net/questions/236613 -/

open SimpleGraph

namespace OMA.S_mo_236613

def Covers {V : Type} {G : SimpleGraph V} (h : ℕ) (L : List G.Subgraph) : Prop :=
  (∀ H ∈ L, H.coe.IsTree ∧ ∃ r : H.verts, ∀ v : H.verts, H.coe.edist r v ≤ h) ∧
  (∀ v : V, ∃ H ∈ L, v ∈ H.verts) ∧
  (∀ v w : V, G.Adj v w → ∃ H ∈ L, H.Adj v w)

def edgeCover {V : Type} (G : SimpleGraph V) (vs : List V)
    (es : List {p : V × V // G.Adj p.1 p.2}) : List G.Subgraph :=
  vs.map G.singletonSubgraph ++ es.map (fun e => G.subgraphOfAdj e.property)

/-- With the number of covering trees unconstrained, one scan of a vertex
and edge list suffices. At depth zero a cover exists exactly for edgeless graphs. -/
theorem main : ∀ (V : Type) (G : SimpleGraph V) (vs : List V)
    (es : List {p : V × V // G.Adj p.1 p.2}),
    (∀ v : V, v ∈ vs) →
    (∀ v w : V, ∀ h : G.Adj v w, ⟨(v, w), h⟩ ∈ es ∨ ⟨(w, v), h.symm⟩ ∈ es) →
    Covers 1 (edgeCover G vs es) ∧
    (edgeCover G vs es).length = vs.length + es.length ∧
    ((∃ L : List G.Subgraph, Covers 0 L) ↔ G = ⊥) := by sorry

end OMA.S_mo_236613
