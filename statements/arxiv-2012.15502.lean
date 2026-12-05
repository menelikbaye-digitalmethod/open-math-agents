import Mathlib

namespace OMA.S_arxiv_2012_15502

private noncomputable def boundarySize {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  {e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard

private def cheegerAbove {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℝ) : Prop :=
  ∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
    c * (S.card : ℝ) < (boundarySize G S : ℝ)

/-- Conjecture 1.1 of Benjamini, Fraczyk, and Kun (https://arxiv.org/abs/2012.15502).
Finite bounded-degree expanders have spanning subgraphs that retain
positive edge expansion and whose diameter is bounded by a constant
times their girth. The girth bound is stated for every cycle, so it is
automatic for forests. -/
theorem main :
    ∀ (ε : ℝ), 0 < ε → ∀ D : ℕ, ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∀ v, (G.neighborSet v).ncard ≤ D) → cheegerAbove G ε →
        ∃ H : SimpleGraph (Fin n), H ≤ G ∧ cheegerAbove H κ ∧
          ∀ (v : Fin n) (w : H.Walk v v), w.IsCycle →
            (H.diam : ℝ) < K * (w.length : ℝ) := by
  sorry

end OMA.S_arxiv_2012_15502
