import Mathlib

namespace OMA.S_mo_448118

private def HasTreewidthAtMost {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Finset (Fin n)),
    T.IsTree ∧
    (∀ t, (bag t).card ≤ k + 1) ∧
    (∀ v, ∃ t, v ∈ bag t) ∧
    (∀ u v, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
    (∀ v, (T.induce {t | v ∈ bag t}).Connected)

private noncomputable def neighborhoodGraph {n : ℕ} (G : SimpleGraph (Fin n))
    (r : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ G.Reachable u v ∧ G.dist u v ≤ r
  symm.symm := by
    intro u v h
    exact ⟨h.1.symm, h.2.1.symm, by simpa [SimpleGraph.dist_comm] using h.2.2⟩
  loopless.irrefl := by
    intro v h
    exact h.1 rfl

private def maximalCliques {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Finset (Fin n)) :=
  {s | G.IsClique (s : Set (Fin n)) ∧
    ∀ t : Finset (Fin n), s ⊆ t → G.IsClique (t : Set (Fin n)) → t = s}

/-- MathOverflow 448118 (https://mathoverflow.net/questions/448118/).
At fixed treewidth bound, the number of maximal cliques in a
shortest-path neighborhood graph is polynomial in the number of
vertices, uniformly over the neighborhood radius. Integer radii
suffice since shortest-path distances are integral. -/
theorem main :
    ∀ k : ℕ, ∃ C d : ℕ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), HasTreewidthAtMost G k →
        ∀ r : ℕ, (maximalCliques (neighborhoodGraph G r)).ncard ≤ C * (n + 1) ^ d := by
  sorry

end OMA.S_mo_448118
