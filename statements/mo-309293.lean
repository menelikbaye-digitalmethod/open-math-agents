import Mathlib

/-!
# Blocking long paths in bounded-degree DAGs with few deleted vertices

Source: https://mathoverflow.net/questions/309293
Credit: @MBMMurad

For a DAG G = (V, E) and W ⊆ V, let l(W) be the maximum number of vertices of a directed path
using only vertices of V \ W (the asker's clarification: |γ| counts vertices, all of which avoid
W). The asker wants to show: for every ε > 0 and k > 0 there is a constant L such that every DAG
with in- and out-degrees at most k has a W ⊆ V with |W|/|V| < ε and l(W) < L. We state this claim.
Comments in the thread refer to a proposed counterexample posted on Math StackExchange.

Conventions: a finite nonempty DAG is given on `Fin n` with every edge going forward in the index
order (every finite DAG has such a labeling); edges are a `Finset` of ordered pairs. In- and
out-degree are bounded separately by k. Paths are nonempty lists of distinct vertices with
consecutive vertices joined by edges.
-/

namespace OMA.S_mo_309293

/-- Every edge goes forward in the labeling (a topological order). -/
def Forward {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ u v : Fin n, (u, v) ∈ E → u < v

/-- In-degree and out-degree of every vertex are at most `k`. -/
def DegreeBound {n : ℕ} (E : Finset (Fin n × Fin n)) (k : ℕ) : Prop :=
  ∀ v : Fin n, (E.filter fun e => e.1 = v).card ≤ k ∧ (E.filter fun e => e.2 = v).card ≤ k

/-- `p` is a nonempty directed path with distinct vertices, all outside `W`. -/
def IsPath {n : ℕ} (E : Finset (Fin n × Fin n)) (W : Finset (Fin n)) (p : List (Fin n)) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ (∀ v : Fin n, v ∈ p → v ∉ W) ∧
    ∀ u v : Fin n, (u, v) ∈ p.zip (p.drop 1) → (u, v) ∈ E

/-- For each ε > 0 and k > 0 one constant L works for all bounded-degree DAGs. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 0 < k →
    ∃ L : ℕ, ∀ n : ℕ, 0 < n → ∀ E : Finset (Fin n × Fin n),
      Forward E → DegreeBound E k →
        ∃ W : Finset (Fin n), (W.card : ℝ) / (n : ℝ) < ε ∧
          ∀ p : List (Fin n), IsPath E W p → p.length < L := by
  sorry

end OMA.S_mo_309293
