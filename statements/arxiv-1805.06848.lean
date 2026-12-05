import Mathlib

/-!
# The edge-statistics conjecture

Source: https://arxiv.org/abs/1805.06848
Credit: @jarrettbranch

How many induced subgraphs of order `k` with exactly `ℓ` edges can an `n`-vertex graph have? For
`ℓ ∈ {0, C(k,2)}` the answer is `C(n,k)`. *We conjecture that for every `n`, `k` and
`0 < ℓ < C(k,2)` this number is at most `(1/e + o_k(1)) C(n,k)`.*

Conventions:
* Graphs are simple graphs on `Fin n`; the number of edges induced on `S` counts pairs `a < b` in
  `S` with `G.Adj a b`. `e` is `Real.exp 1`.
* `o_k(1)` is uniform in `n` and `ℓ`: `main` states that for every `ε > 0` there is `K` such that
  for all `k ≥ K`, `0 < ℓ < C(k,2)`, `n` and `G`, the number of `k`-sets inducing exactly `ℓ` edges
  is at most `(1/e + ε) C(n,k)`.
-/

namespace OMA.S_arxiv_1805_06848

/-- The number of edges of `G` induced on `S`. -/
def inducedEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2).card

/-- The edge-statistics conjecture. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ℓ n : ℕ, K ≤ k → 0 < ℓ → ℓ < k.choose 2 →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    ((((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S => inducedEdges G S = ℓ).card
      : ℝ) ≤ (1 / Real.exp 1 + ε) * n.choose k := by
  sorry

end OMA.S_arxiv_1805_06848
