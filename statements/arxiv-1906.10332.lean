import Mathlib

/-!
# Every graph is local antimagic total

Source: https://arxiv.org/abs/1906.10332, main theorem (Gee-Choon Lau).

A graph G = (V, E) of order p and size q is local antimagic total if there is a
bijection f : V ∪ E → {1, 2, …, p + q} such that adjacent vertices u and v get
different weights, where the weight of u is w(u) = f(u) + Σ_{e ∋ u} f(e), the sum
running over the edges incident to u. The paper proves that every graph is local
antimagic total.

Here the labels are elements of Fin (p + q), read as 1, …, p + q by adding one.
-/

namespace OMA.S_arxiv_1906_10332

/-- The induced vertex weight of `u` under a total labelling `f`: the label of `u`
plus the labels of the edges incident to `u`, all labels shifted to start at one. -/
def weight {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {N : ℕ} (f : V ⊕ G.edgeSet ≃ Fin N) (u : V) : ℕ :=
  ((f (Sum.inl u) : ℕ) + 1) +
    ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet => u ∈ (e : Sym2 V)),
      ((f (Sum.inr e) : ℕ) + 1)

/-- A graph is local antimagic total if some bijection from vertices and edges onto
the labels `1, …, p + q` gives adjacent vertices different weights. -/
def IsLocalAntimagicTotal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : Prop :=
  ∃ f : V ⊕ G.edgeSet ≃ Fin (Fintype.card V + Fintype.card G.edgeSet),
    ∀ u v : V, G.Adj u v → weight G f u ≠ weight G f v

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet], IsLocalAntimagicTotal G := by
  sorry

end OMA.S_arxiv_1906_10332
