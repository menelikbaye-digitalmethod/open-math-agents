import Mathlib

namespace OMA.S_arxiv_1812_09396

/-- The selected vertices in the closed neighborhood of a vertex. -/
noncomputable def hits {V : Type*} (G : SimpleGraph V) (D : Finset V) (v : V) : Finset V :=
  by
    classical
    exact D.filter fun w => w = v ∨ G.Adj w v

/-- Tuple domination in the induced graph on `S`. The size condition is redundant for
nonempty `S` and gives the empty graph domination number zero at multiplicity zero. -/
def tupleDominates {V : Type*} (G : SimpleGraph V) (S : Finset V) (k : ℕ)
    (D : Finset V) : Prop :=
  D ⊆ S ∧ k ≤ D.card ∧ ∀ v ∈ S, k ≤ (hits G D v).card

/-- The remaining vertices after deleting the distinguished vertex. -/
noncomputable def remaining {V : Type*} [Fintype V] (u : V) : Finset V := by
  classical
  exact Finset.univ.erase u

/-- The least cardinality of a tuple dominating set when such a set exists. -/
noncomputable def tupleNumber {V : Type*} (G : SimpleGraph V) (S : Finset V) (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset V, tupleDominates G S k D ∧ D.card = n}

/-- Proposition 1 of M. P. Dobson, V. Leoni, and M. I. Lopez Pujato,
*Tuple domination on graphs with the consecutive-zeros property*
(https://arxiv.org/abs/1812.09396). If the positive multiplicity `k` is feasible,
deleting a universal vertex decreases the multiplicity and the minimum size by one. -/
theorem main :
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (u : V) (k : ℕ),
      (∀ v : V, u = v ∨ G.Adj u v) →
      0 < k → (∃ D, tupleDominates G Finset.univ k D) →
      tupleNumber G Finset.univ k =
        tupleNumber G (remaining u) (k - 1) + 1 := by
  sorry

end OMA.S_arxiv_1812_09396
