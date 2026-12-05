import Mathlib

/-!
# Smallest dominating set

Source: https://mathoverflow.net/questions/460921
Credit: Sudharsan Rajendiran

For a finite simple graph `G`, a set `S` of vertices is dominating if every vertex lies in `S`
or is adjacent to a vertex of `S`. Let `d(n,k)` be the least `s` such that every `n`-vertex graph
with minimum degree `k` has a dominating set of size at most `s`. Random `k`-regular graphs give
`d(n,k) ≥ (ln k - O(ln ln k)) n/(k+1)`, while the known upper bound is `(ln k + 1 - o(1)) n/(k+1)`.
The asker writes that they would assume the lower bound is the truth, and asks whether
`d(n,k) ≤ (ln k - 10^10) n/(k+1) + O(1)` for large `k`.

We state this inequality in the direction the asker expects (yes). Conventions: graphs are on
`Fin n` with minimum degree exactly `k` (Mathlib `SimpleGraph.minDegree`); ln is the natural
logarithm `Real.log`; the `O(1)` term is read as a constant `C` that may depend on `k` but not on `n`
(the weakest reading).
-/

namespace OMA.S_mo_460921

/-- `S` is a dominating set of `G`: every vertex is in `S` or adjacent to a vertex of `S`. -/
def IsDominating {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

theorem main :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.minDegree = k →
        ∃ S : Finset (Fin n), IsDominating G S ∧
          (S.card : ℝ) ≤ (Real.log k - (10 : ℝ) ^ 10) * n / (k + 1) + C := by
  sorry

end OMA.S_mo_460921
