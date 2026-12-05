import Mathlib

/-!
# Flag complex of the clique and induced-subgraph cover

Ruth Charney, Alexandre Martin, and Rose Morris-Wright,
*Acylindrical hyperbolicity for Artin groups with a visual splitting*, Lemma 3.14.
https://arxiv.org/abs/2404.11393

The vertex set of the induced subgraph is 2-convex if it contains the middle
vertex of every geodesic of length two between its vertices. The faces of
the cover are the cliques of the original graph and the finite vertex sets
contained in the induced subgraph. The resulting complex is flag.
-/

namespace OMA.S_arxiv_2404_11393

def TwoConvex {V : Type*} (G : SimpleGraph V) (Ω : Set V) : Prop :=
  ∀ ⦃x y z⦄, x ∈ Ω → z ∈ Ω → x ≠ z → G.Adj x y → G.Adj y z → ¬ G.Adj x z → y ∈ Ω

def coverFaces {V : Type*} (G : SimpleGraph V) (Ω : Set V) :
    Set (Finset V) :=
  {T | T.Nonempty ∧ ((↑T : Set V) ⊆ Ω ∨ G.IsClique (↑T : Set V))}

theorem main :
    ∀ {V : Type*} (G : SimpleGraph V) (Ω : Set V), TwoConvex G Ω →
    ∀ T : Finset V, T.Nonempty →
      (↑T : Set V).Pairwise (fun x y ↦ G.Adj x y ∨ (x ∈ Ω ∧ y ∈ Ω)) →
      T ∈ coverFaces G Ω := by
  sorry

end OMA.S_arxiv_2404_11393
