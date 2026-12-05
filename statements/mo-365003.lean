import Mathlib

/-!
# Do sparse graphs contain a single regular pair?

Source: https://mathoverflow.net/questions/365003

We take the biclique parameter to be an integer at least two. The lower bound
inside the regularity condition is on the edges between the smaller subsets.
The size threshold expresses the requested growth of the pair size with the
order of the host graph.
-/

namespace OMA.S_mo_365003

/-- Number of edges crossing from `A` to `B` when the two parts are disjoint. -/
noncomputable def crossEdges {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) : ℕ :=
  {e : Fin n × Fin n | e.1 ∈ A ∧ e.2 ∈ B ∧ G.Adj e.1 e.2}.ncard

theorem main : ∀ t : ℕ, 2 ≤ t → ∀ ε c : ℝ, 0 < ε ∧ ε < 1 → 0 < c →
    ∃ C : ℝ, 0 < C ∧
      ∀ K : ℕ, 0 < K →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
          c * (n : ℝ) ^ (2 - 1 / (t : ℝ)) ≤ (G.edgeSet.ncard : ℝ) →
          ∃ (k : ℕ) (A B : Finset (Fin n)), K ≤ k ∧ Disjoint A B ∧
            A.card = k ∧ B.card = k ∧
            C * (k : ℝ) ^ (2 - 1 / (t : ℝ)) ≤ (crossEdges G A B : ℝ) ∧
            ∀ A' B' : Finset (Fin n), A' ⊆ A → B' ⊆ B →
              ε * (k : ℝ) ≤ (A'.card : ℝ) → ε * (k : ℝ) ≤ (B'.card : ℝ) →
              C * (k : ℝ) ^ (2 - 1 / (t : ℝ)) ≤ (crossEdges G A' B' : ℝ) := by
  sorry

end OMA.S_mo_365003
