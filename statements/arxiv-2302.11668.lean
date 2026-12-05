import Mathlib

/-!
# Graphs with minimum fractional domatic number

Source: https://arxiv.org/abs/2302.11668
Credit: @max-otc

Conjecture: for every finite graph, if the fractional domatic number is greater than 2, then it is at least 7/3.
Conventions: the fractional domatic number is the supremum of total weights of nonnegative weightings of dominating sets in which every vertex has total weight at most 1 on the dominating sets containing it. Graphs are finite simple graphs. The supremum is over a bounded nonempty set (weight 0 is feasible).
Not stated here: the characterization of graphs with fractional domatic number 2 (proved in the paper).
-/

namespace OMA.S_arxiv_2302_11668

/-- `S` is a dominating set of `G`: every vertex is in `S` or adjacent to a vertex of `S`. -/
def IsDominating {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- The fractional domatic number: supremum of total weights of fractional domatic packings,
i.e. nonnegative weights on dominating sets so that each vertex is covered with total weight at most 1. -/
noncomputable def fdn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  sSup {t : ℝ | ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧ (∀ S, ¬ IsDominating G S → w S = 0) ∧
    (∀ v, ∑ S : Finset V, (if v ∈ S then w S else 0) ≤ 1) ∧ t = ∑ S : Finset V, w S}

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    2 < fdn G → (7 : ℝ) / 3 ≤ fdn G := by
  sorry

end OMA.S_arxiv_2302_11668
