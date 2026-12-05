import Mathlib

/-!
# MathOverflow 112058: Relation between two different definitions of deficiency of a graph

Source: https://mathoverflow.net/questions/112058
Credit: @YevhenDiachenko0

Two notions from Lovasz and Plummer, Matching Theory. For a bipartite graph `G` with bipartition
`(A, B)`, the `A`-deficiency is `def(G) = max over X ⊆ A of |X| - |Γ(X)|`, where `Γ(X)` is the set of
vertices adjacent to at least one vertex of `X`. For any graph, `def'(G) = max over X ⊆ V(G) of
odd(G - X) - |X|`, where `odd(G - X)` is the number of connected components of `G - X` with an odd
number of vertices. The question singles out the relation `def'(G) = |B| - |A| + 2 def(G)` for
bipartite `G` and asks for a proof of it from the definitions; `main` is that relation.

Conventions: `G` is a simple graph on a finite vertex type `V`; a bipartition is a pair of disjoint
sets `A`, `B` with `A ∪ B = V` such that every edge joins `A` and `B` (Mathlib `IsBipartiteWith`
plus the covering condition); `G - X` is the induced graph on the complement of `X`; both maxima
are taken in the integers and expressed with `IsGreatest`; `X` ranges over all subsets (empty and
full sets included).
-/

namespace OMA.S_mo_112058

/-- `Γ(X)`: the set of vertices adjacent to at least one vertex of `X`. -/
def Gam {V : Type*} (G : SimpleGraph V) (X : Set V) : Set V := {v | ∃ x ∈ X, G.Adj x v}

/-- The values `def(X) = |X| - |Γ(X)|` for `X ⊆ A`. -/
def defVals {V : Type*} (G : SimpleGraph V) (A : Set V) : Set ℤ :=
  {z | ∃ X : Set V, X ⊆ A ∧ z = (X.ncard : ℤ) - ((Gam G X).ncard : ℤ)}

/-- The values `def'(X) = odd(G - X) - |X|` for `X ⊆ V(G)`, where `odd(G - X)` is the number of
connected components of `G - X` with an odd number of vertices. -/
def defVals' {V : Type*} (G : SimpleGraph V) : Set ℤ :=
  {z | ∃ X : Set V, z = (((G.induce Xᶜ).oddComponents).ncard : ℤ) - (X.ncard : ℤ)}

theorem main : ∀ (V : Type*) [Finite V] (G : SimpleGraph V) (A B : Set V),
    G.IsBipartiteWith A B → A ∪ B = Set.univ →
    ∀ d d' : ℤ, IsGreatest (defVals G A) d → IsGreatest (defVals' G) d' →
      d' = (B.ncard : ℤ) - (A.ncard : ℤ) + 2 * d := by
  sorry

end OMA.S_mo_112058
