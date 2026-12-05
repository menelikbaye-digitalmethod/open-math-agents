import Mathlib

/-!
# Validity of the odd anti-hole inequality for stable sets

Source: https://mathoverflow.net/questions/127229
Credit: @zarnab222-dev

An odd anti-hole of a graph G is an induced subgraph H whose complement is a cycle of odd length
at least 5. The question states: Identifying any stable set with its characteristic
0/1-vector, all such vectors x satisfy the anti hole inequality x(H) <= 2 for each antihole H,
and then asks about the complexity of separating these inequalities. This file states the
validity of the inequality. The anti-hole is given by an injective labelling c of its k >= 5
vertices (k odd) by Fin k such that two distinct labelled vertices are adjacent in G exactly
when their labels are not neighbours on the cycle 0, 1, ..., k-1, 0. For a stable set S (a
finite set of pairwise non-adjacent vertices), x(H) is the number of anti-hole vertices in S,
and the claim is that it is at most 2. The separation question is not addressed.
-/

namespace OMA.S_mo_127229

/-- `i` and `j` are neighbours on the cycle `0, 1, ..., k-1, 0`. -/
def CycAdj (k : ℕ) (i j : Fin k) : Prop :=
  (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i ∨ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = k) ∨
    ((j : ℕ) = 0 ∧ (i : ℕ) + 1 = k)

theorem main : ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (c : Fin k → V),
    5 ≤ k → Odd k → Function.Injective c →
    (∀ i j : Fin k, i ≠ j → (G.Adj (c i) (c j) ↔ ¬ CycAdj k i j)) →
    ∀ S : Finset V, (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) →
      (Finset.univ.filter fun i : Fin k => c i ∈ S).card ≤ 2 := by
  sorry

end OMA.S_mo_127229
