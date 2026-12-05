import Mathlib

namespace OMA.S_mo_95849

open scoped Classical

/-- Ordered positive-integer compositions of `n` into `r` parts. -/
noncomputable def posCompositions (n r : ℕ) : Finset (Fin r → ℕ) :=
  ((Finset.univ : Finset (Fin r → Fin (n + 1))).image fun a j => (a j : ℕ)).filter
    fun a => (∀ j, 0 < a j) ∧ (∑ j, a j = n)

/-- The finite family `G(n, m)` of simple graphs on `Fin n` with exactly `m` edges. -/
noncomputable def gnm (n m : ℕ) : Finset (SimpleGraph (Fin n)) :=
  Finset.univ.filter fun G : SimpleGraph (Fin n) => G.edgeFinset.card = m

/-- The uniform probability that a graph in `G(n, m)` has `c` connected components. -/
noncomputable def componentCountProb (n m c : ℕ) : ℚ :=
  (((gnm n m).filter fun G => Fintype.card G.ConnectedComponent = c).card : ℚ) /
    ((gnm n m).card : ℚ)

/-- Exact finite-sum formula for the probability that a uniformly chosen graph in
`G(n, m)` has exactly `c` connected components. -/
noncomputable def exactComponentFormula (n m c : ℕ) : ℚ :=
  ((1 : ℚ) / (((n.choose 2).choose m : ℕ) : ℚ)) *
    ∑ r ∈ Finset.Icc c n,
      ((((-1 : ℚ) ^ (r - c)) * ((Nat.stirlingFirst r c : ℕ) : ℚ)) / (r.factorial : ℚ)) *
        ∑ a ∈ posCompositions n r,
          ((n.factorial : ℚ) / ∏ j : Fin r, ((a j).factorial : ℚ)) *
            (((∑ j : Fin r, (a j).choose 2).choose m : ℕ) : ℚ)

/-- `k` is the minimum number of edges whose deletion turns `G` into a forest. -/
def IsMinCycleDeletion {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  (∃ E : Finset (Sym2 (Fin n)),
    E ⊆ G.edgeFinset ∧ (G.deleteEdges (E : Set (Sym2 (Fin n)))).IsAcyclic ∧ E.card = k) ∧
  (∀ E : Finset (Sym2 (Fin n)),
    E ⊆ G.edgeFinset → (G.deleteEdges (E : Set (Sym2 (Fin n)))).IsAcyclic → k ≤ E.card)

/-- Exact distribution of the number of connected components in `G(n, m)` for `m < n`,
together with the equivalence to deleting `k = m + c - n` edges to form a forest. -/
theorem main :
    (∀ n m c : ℕ, m < n → componentCountProb n m c = exactComponentFormula n m c) ∧
    (∀ (n m c k : ℕ) (G : SimpleGraph (Fin n)),
      G ∈ gnm n m → m + c = n + k →
      (Fintype.card G.ConnectedComponent = c ↔ IsMinCycleDeletion G k)) := by
  sorry

end OMA.S_mo_95849
