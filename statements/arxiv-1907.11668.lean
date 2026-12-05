import Mathlib

/-!
# Partition of a subset into k directed cycles with partial degrees

Source: https://arxiv.org/abs/1907.11668
(Partition of a Subset into Two Directed Cycles with Partial Degrees)
Credit: @faddat

From the abstract. Let D = (V, A) be a directed graph of order n >= 6. Let W be a subset
of V with |W| >= 6. Suppose that every vertex of W has degree at least (3n - 3)/2 in D.
Then for any integer partition |W| = n_1 + n_2 with n_1 >= 3 and n_2 >= 3, D contains two
disjoint directed cycles C_1 and C_2 such that |V(C_1) cap W| = n_1 and
|V(C_2) cap W| = n_2. We conjecture that for any integer partition
|W| = n_1 + n_2 + ... + n_k with k >= 3 and n_i >= 3 (1 <= i <= k), D contains k disjoint
directed cycles C_1, C_2, ..., C_k such that |V(C_i) cap W| = n_i for all 1 <= i <= k.

Conventions. A directed graph has no loops and no parallel arcs, but may contain both
arcs (u, v) and (v, u). The degree of a vertex is its in-degree plus its out-degree.
Disjoint means vertex-disjoint. Since k >= 3 and every n_i >= 3, the hypotheses force
|W| >= 9 and n >= 9, so n >= 6 and |W| >= 6 hold automatically.
-/

namespace OMA.S_arxiv_1907_11668

/-- The degree (in-degree plus out-degree) of `v` in the digraph `D`. -/
noncomputable def deg {n : ℕ} (D : Fin n → Fin n → Prop) (v : Fin n) : ℕ :=
  Set.ncard {w : Fin n | D v w} + Set.ncard {w : Fin n | D w v}

/-- The list `c` of vertices is a directed cycle of `D`: its vertices are distinct, there
are at least two of them, consecutive vertices are joined by arcs, and the last is joined
to the first. -/
def IsDirectedCycle {n : ℕ} (D : Fin n → Fin n → Prop) (c : List (Fin n)) : Prop :=
  c.Nodup ∧ 2 ≤ c.length ∧ List.Chain' D c ∧
    ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, D a b

/-- The conjecture. -/
theorem main : ∀ (n : ℕ) (D : Fin n → Fin n → Prop) (W : Finset (Fin n)),
    (∀ v, ¬ D v v) → (∀ w ∈ W, 3 * n - 3 ≤ 2 * deg D w) →
    ∀ parts : List ℕ, 3 ≤ parts.length → (∀ p ∈ parts, 3 ≤ p) → parts.sum = W.card →
    ∃ cycles : List (List (Fin n)),
      List.Forall₂ (fun c p => IsDirectedCycle D c ∧ (c.toFinset ∩ W).card = p) cycles parts ∧
      cycles.Pairwise List.Disjoint := by
  sorry

end OMA.S_arxiv_1907_11668
