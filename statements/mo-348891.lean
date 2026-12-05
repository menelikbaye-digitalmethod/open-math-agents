import Mathlib

/-!
# Distance queries to reconstruct an unknown graph

Source: https://mathoverflow.net/questions/348891
Credit: @harryxo

Question 1 asks whether reconstructing a connected simple graph on n labeled vertices
can require all n distance rows, even when queries are adaptive. The source comments
give an upper bound of n − 1 and use the complete graph with a single edge removed to
show sharpness.

Formalization notes:
* The vertex labels are `Fin n`. Each query supplies one row of `SimpleGraph.dist`.
  The diagonal entries can be included because they are always zero.
* A transcript records the set of distinct queried vertices and their distance rows.
  Agreement on every queried row means the graphs give the same answers throughout
  that transcript, even if each new vertex is chosen from earlier answers.
* The first conjunct gives uniqueness from any set of at least n − 1 rows. The second
  says that for n ≥ 3, any transcript of at most n − 2 rows on the complete graph
  also fits a different connected graph.
* A disproof would refute one of these two claims about the worst-case query bound.
-/

namespace OMA.S_mo_348891

/-- The two graphs give the same distance row for each queried vertex. -/
def AgreeOnRows {n : ℕ} (G H : SimpleGraph (Fin n)) (queried : Finset (Fin n)) : Prop :=
  ∀ u ∈ queried, ∀ v, G.dist u v = H.dist u v

theorem main :
    (∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (queried : Finset (Fin n)),
      G.Connected → H.Connected → n - 1 ≤ queried.card →
      AgreeOnRows G H queried → G = H) ∧
    (∀ (n : ℕ) (queried : Finset (Fin n)), 3 ≤ n → queried.card ≤ n - 2 →
      ∃ H : SimpleGraph (Fin n), H.Connected ∧ H ≠ ⊤ ∧ AgreeOnRows ⊤ H queried) := by
  sorry

end OMA.S_mo_348891
