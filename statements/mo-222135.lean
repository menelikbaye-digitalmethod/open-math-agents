import Mathlib

/-!
# extremal bipartite graph

Source: https://mathoverflow.net/questions/222135
Credit: @marcusbuffett

Question (MathOverflow 222135, 2015). Let `G = (L ∪ R, E)` be a bipartite graph with
`n = |L|`, `m = |R|` and a parameter `k ∈ ℕ` with `n > m > k`. What is the minimal possible
number of edges of such a graph such that every subset `X ⊆ L` of size `k` has
`|N_G(X)| ≥ k`? The asker suspects that if `n < (k + 1) m`, the answer is `m + (n - m) k`
(the graph in which `m` vertices of `L` are matched to `R` and every other vertex of `L` is
joined to `k` vertices of `R` attains this), and asks for a counterexample.

`main` states this suspected answer.

Conventions:
* `L = Fin n`, `R = Fin m`, and a bipartite graph is its edge set `E ⊆ L × R`.
* `N_G(X)` is the set of vertices of `R` adjacent to some vertex of `X`.
* `k` is a positive integer (for `k = 0` the condition is empty).
* `minEdges n m k` is the least number of edges of a graph with the property; the complete
  bipartite graph has it, so the set of such edge counts is nonempty.
-/

namespace OMA.S_mo_222135

/-- Every `k`-subset of `L = Fin n` has at least `k` neighbours in `R = Fin m`. -/
def KNbhd (n m k : ℕ) (E : Finset (Fin n × Fin m)) : Prop :=
  ∀ X : Finset (Fin n), X.card = k →
    k ≤ (Finset.univ.filter (fun r : Fin m => ∃ x ∈ X, (x, r) ∈ E)).card

/-- The minimal number of edges of a bipartite graph with the `k`-neighbourhood property. -/
noncomputable def minEdges (n m k : ℕ) : ℕ :=
  sInf {e : ℕ | ∃ E : Finset (Fin n × Fin m), KNbhd n m k E ∧ E.card = e}

/-- The suspected answer: for `0 < k < m < n < (k + 1) m`, the minimum is `m + (n - m) k`. -/
theorem main : ∀ n m k : ℕ, 0 < k → k < m → m < n → n < (k + 1) * m →
    minEdges n m k = m + (n - m) * k := by
  sorry

end OMA.S_mo_222135
