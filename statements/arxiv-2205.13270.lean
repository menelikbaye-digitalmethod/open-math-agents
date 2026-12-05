import Mathlib

/-!
# Graphs with a homomorphism to an odd wheel

Source: https://arxiv.org/abs/2205.13270, Observation 3 (Michał Dębski, Zbigniew Lonc,
Karolina Okrasa, Marta Piecyk and Paweł Rzążewski, "Computing homomorphisms in hereditary graph
classes: the peculiar case of the 5-wheel and graphs with no long claws")

For an odd integer k ≥ 5 the k-wheel W_k is the k-cycle C_k together with one further vertex,
called 0 in the paper, adjacent to every vertex of the cycle. Let φ be a homomorphism from a
graph G to W_k and let X be the set of vertices of G that φ sends to 0. Then

1. G is 4-colourable,
2. G is K_4-free,
3. X is an independent set,
4. G - X has a homomorphism to C_k, and in particular it is 3-colourable and triangle-free.

Modelling notes. The cycle C_k is Mathlib's `SimpleGraph.cycleGraph k` on `Fin k` (i and j are
adjacent when they differ by one modulo k). The wheel lives on `Option (Fin k)`, the universal
vertex 0 of the paper being `none`. The graph G - X is the subgraph of G induced on the vertices
not sent to `none`. K_4-free and triangle-free are `CliqueFree 4` and `CliqueFree 3`. The vertex
type of G is arbitrary (the graphs of the paper are finite). This is the paper's Observation 3
as stated; the algorithmic results and open problems of the paper are not what is formalized.
-/

namespace OMA.S_arxiv_2205_13270

/-- The k-wheel: the cycle `SimpleGraph.cycleGraph k` on the vertices `some i`, plus the
universal vertex `none`, adjacent to every `some i` (and not to itself). -/
def wheel (k : ℕ) : SimpleGraph (Option (Fin k)) where
  Adj x y := match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some a, some b => (SimpleGraph.cycleGraph k).Adj a b
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h
    · trivial
    · trivial
    · exact (SimpleGraph.cycleGraph k).adj_symm h⟩
  loopless := ⟨by
    intro x h
    cases x
    · exact h
    · exact (SimpleGraph.cycleGraph k).loopless.irrefl _ h⟩

theorem main : ∀ k : ℕ, 5 ≤ k → Odd k → ∀ (V : Type*) (G : SimpleGraph V) (φ : G →g wheel k),
    G.Colorable 4 ∧ G.CliqueFree 4 ∧ G.IsIndepSet {v | φ v = none} ∧
      Nonempty (G.induce {v | φ v ≠ none} →g SimpleGraph.cycleGraph k) ∧
      (G.induce {v | φ v ≠ none}).Colorable 3 ∧
      (G.induce {v | φ v ≠ none}).CliqueFree 3 := by
  sorry

end OMA.S_arxiv_2205_13270
