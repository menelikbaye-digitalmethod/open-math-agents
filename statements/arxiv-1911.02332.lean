import Mathlib

/-!
# Induced linear forests in graphs of minimum degree at least 2

Source: https://arxiv.org/abs/1911.02332
Credit: @max-otc

Conjecture: for every finite simple graph G with minimum degree at least 2,
LIF(G) ≥ ∑ over vertices v of 2/(deg v + 1), where LIF(G) is the maximum order of an induced linear forest.
Conventions: graphs are finite simple graphs on Fin n. An induced linear forest is a vertex set S whose induced subgraph is acyclic and in which every vertex has at most 2 neighbours inside S (a disjoint union of paths). The empty graph (n = 0) is included and the claim is trivial there.
-/

namespace OMA.S_arxiv_1911_02332

/-- `S` induces a linear forest in `G`: acyclic induced subgraph with maximum degree at most 2. -/
def IsIndLinForest {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).IsAcyclic ∧
    ∀ v ∈ S, {w | w ∈ S ∧ G.Adj v w}.ncard ≤ 2

/-- LIF(G): the maximum order of an induced linear forest of `G`. -/
noncomputable def LIF {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ S : Finset V, IsIndLinForest G S ∧ S.card = k}

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v, 2 ≤ G.degree v) →
    ∑ v, (2 : ℝ) / ((G.degree v : ℝ) + 1) ≤ (LIF G : ℝ) := by
  sorry

end OMA.S_arxiv_1911_02332
