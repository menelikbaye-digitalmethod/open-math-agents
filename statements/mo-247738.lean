import Mathlib

/-!
# Doubly edge-contraction critical graphs

Source: https://mathoverflow.net/questions/247738

Credit: @max-otc

Claim: there is a finite simple connected non-complete graph with at least 2 edges such that contracting any 1 or any 2 (distinct) edges gives a graph with chromatic number strictly smaller than that of G.
Conventions: graphs are finite, on `Fin n`. Contracting an edge set S identifies vertices joined by S (the quotient by the generated equivalence), removes loops and merges parallel edges. This agrees with contracting the edges one after another.
Not stated here: the finiteness of G is assumed (the source does not say it explicitly).
-/

namespace OMA.S_mo_247738

/-- Contraction of the edge set `S` in `G`: vertices are identified along edges of `S`,
two distinct classes are adjacent iff some representatives are adjacent in `G`. -/
def contract {V : Type} (G : SimpleGraph V) (S : Set (Sym2 V)) :
    SimpleGraph (Quot (fun a b : V => s(a, b) ∈ S)) :=
  SimpleGraph.fromRel (fun x y =>
    ∃ a b : V, Quot.mk (fun a b : V => s(a, b) ∈ S) a = x ∧
      Quot.mk (fun a b : V => s(a, b) ∈ S) b = y ∧ G.Adj a b)

theorem main : ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected ∧ G ≠ ⊤ ∧ 2 ≤ G.edgeSet.ncard ∧
    ∀ S : Finset (Sym2 (Fin n)), (↑S : Set (Sym2 (Fin n))) ⊆ G.edgeSet →
      1 ≤ S.card → S.card ≤ 2 →
      (contract G (↑S : Set (Sym2 (Fin n)))).chromaticNumber < G.chromaticNumber := by
  sorry

end OMA.S_mo_247738
