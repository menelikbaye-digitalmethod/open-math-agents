import Mathlib

/-!
# The linear Turán number of the crown

Source: https://arxiv.org/abs/2107.14713
Credit: @jarrettbranch

A linear `3`-graph is a set of `3`-element subsets (edges) of a vertex set, any two distinct edges
meeting in at most one vertex. The linear Turán number `ex(n, F)` is the maximum number of edges in
a linear `3`-graph on `n` vertices containing no copy of `F`. The crown `C` consists of three
pairwise disjoint edges (jewels) and a fourth edge (base) meeting all of them. Known:
`6 ⌊(n-3)/4⌋ ≤ ex(n, C) ≤ 2n`. *We conjecture that `ex(n, C) ∼ 3n/2`.*

Conventions:
* A `3`-graph on `Fin n` is a `Finset` of `Finset (Fin n)`s. It contains a crown if it has edges
  `e₁, e₂, e₃` (pairwise disjoint) and `b` meeting each of them (such a `b` is automatically
  distinct from the jewels).
* `ex n` is the largest number of edges of a crown-free linear `3`-graph on `Fin n`.
* `main` states `ex(n, C)/n → 3/2`.
-/

namespace OMA.S_arxiv_2107_14713

open Filter Topology

/-- `E` is a linear `3`-graph. -/
def IsLinear3 {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ E, e.card = 3) ∧ ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1

/-- `E` contains a crown. -/
def HasCrown {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  ∃ e₁ ∈ E, ∃ e₂ ∈ E, ∃ e₃ ∈ E, ∃ b ∈ E, Disjoint e₁ e₂ ∧ Disjoint e₁ e₃ ∧ Disjoint e₂ e₃ ∧
    (e₁ ∩ b).Nonempty ∧ (e₂ ∩ b).Nonempty ∧ (e₃ ∩ b).Nonempty

/-- The linear Turán number of the crown. -/
noncomputable def ex (n : ℕ) : ℕ :=
  sSup {m | ∃ E : Finset (Finset (Fin n)), IsLinear3 E ∧ ¬ HasCrown E ∧ E.card = m}

/-- The conjecture of arXiv:2107.14713. -/
theorem main : Tendsto (fun n : ℕ => (ex n : ℝ) / n) atTop (𝓝 (3 / 2)) := by
  sorry

end OMA.S_arxiv_2107_14713
