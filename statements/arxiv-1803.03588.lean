import Mathlib

/-!
# Towards Erdos-Hajnal for graphs with no 5-hole

Source: https://arxiv.org/abs/1803.03588
Credit: @max-otc

Claim (main theorem of the paper): there is c > 0 such that for all sufficiently large n, every graph G on n vertices with no induced C5 has max(α(G), ω(G)) ≥ 2^(c * sqrt(log n * log log n)).
Conventions: graphs are on Fin n; the Ω is read as: exists c > 0 and N such that the bound holds for all n ≥ N. G is C5-free when there is no induced embedding of cycleGraph 5 into G. max(α, ω) ≥ t is stated as the existence of a clique or independent set of size at least t. Real.log is the natural log.
Not stated here: the background Erdos-Hajnal conjecture for C5 (still open) is not stated.
-/

namespace OMA.S_arxiv_1803_03588

/-- Main theorem: C5-free graphs have a clique or independent set of size at least 2^(c sqrt(log n log log n)). -/
theorem main :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
      IsEmpty (SimpleGraph.cycleGraph 5 ↪g G) →
      ∃ s : Finset (Fin n), (G.IsClique (s : Set (Fin n)) ∨ G.IsIndepSet (s : Set (Fin n))) ∧
        (2 : ℝ) ^ (c * Real.sqrt (Real.log n * Real.log (Real.log n))) ≤ (s.card : ℝ) := by
  sorry

end OMA.S_arxiv_1803_03588
