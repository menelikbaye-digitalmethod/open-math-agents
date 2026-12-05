import Mathlib

/-! # Polynomial Graph Isomorphism from Star System Reconstruction?
https://mathoverflow.net/questions/335002

The proposed inference is tested at the level of its reconstruction premise:
can a star system of a triangle-free graph determine its graph among all
roots, without the promise that a competing root is triangle-free? The
statement below is that uniqueness premise, not the open assertion that
Graph Isomorphism is in P.
-/
namespace OMA.S_mo_335002

def stars {V : Type} [Fintype V] (G : SimpleGraph V) : Multiset (Set V) :=
  Finset.univ.val.map fun v => insert v (G.neighborSet v)

theorem main :
    ∀ (V : Type) [Fintype V] (G H : SimpleGraph V),
      (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) →
      stars G = stars H → Nonempty (G ≃g H) := by sorry

end OMA.S_mo_335002
