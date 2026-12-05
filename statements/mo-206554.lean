import Mathlib

/-!
# Perfect matchings of regular 3-partite 3-uniform hypergraphs

Source: https://mathoverflow.net/questions/206554
Credit: @marcusbuffett

Question (MathOverflow 206554, 2015). What, if any, are the known conditions for the existence of
a perfect matching in an `r`-regular, `r`-uniform, `r`-partite hypergraph? The asker is
specifically interested in the case `r = 3`. For `r = 2` (regular bipartite graphs) regularity
alone always gives a perfect matching (König), so the first thing to settle is whether
regularity alone suffices for `r = 3`.

`main` states that it does not: there is a `3`-regular, `3`-uniform, `3`-partite hypergraph (with
no repeated edges) that has no perfect matching.

Conventions:
* The three parts are `X = Y = Z = Fin n` (in a `3`-regular `3`-partite `3`-uniform hypergraph the
  three parts have the same size, namely the number of edges divided by `3`).
* An edge is a triple `(x, y, z) ∈ X × Y × Z`, and the hypergraph is its edge set
  `E : Finset (Fin n × Fin n × Fin n)`.
* `3`-regular: every vertex of each part lies in exactly `3` edges.
* A perfect matching is a set of edges `M ⊆ E` such that every vertex of each part lies in
  exactly one edge of `M`.
-/

namespace OMA.S_mo_206554

/-- Every vertex of each of the three parts lies in exactly `d` edges of `E`. -/
def IsDegRegular (n d : ℕ) (E : Finset (Fin n × Fin n × Fin n)) : Prop :=
  (∀ x : Fin n, (E.filter (fun e => e.1 = x)).card = d) ∧
  (∀ y : Fin n, (E.filter (fun e => e.2.1 = y)).card = d) ∧
  (∀ z : Fin n, (E.filter (fun e => e.2.2 = z)).card = d)

/-- `E` has a perfect matching: a set of edges `M ⊆ E` covering every vertex exactly once. -/
def HasPerfectMatching (n : ℕ) (E : Finset (Fin n × Fin n × Fin n)) : Prop :=
  ∃ M : Finset (Fin n × Fin n × Fin n), M ⊆ E ∧ IsDegRegular n 1 M

/-- Regularity alone does not force a perfect matching for `r = 3`: some `3`-regular `3`-partite
`3`-uniform hypergraph without repeated edges has no perfect matching. -/
theorem main : ∃ n : ℕ, ∃ E : Finset (Fin n × Fin n × Fin n),
    IsDegRegular n 3 E ∧ ¬ HasPerfectMatching n E := by
  sorry

end OMA.S_mo_206554
