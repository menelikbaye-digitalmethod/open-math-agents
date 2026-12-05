import Mathlib

/-!
# Roman {2}-domination is preserved componentwise by disjoint unions

Source: https://arxiv.org/abs/2608.06044

Lara Fernández and Valeria Leoni, *On {2}-Roman Graph Recognition of
Partner Limited Graphs*, Theorem 2.2 (v1). With labels bounded by two,
a zero-labelled vertex receives total neighbour weight at least two
exactly when it has a neighbour labelled two or two distinct neighbours
labelled one. The threshold-one version gives ordinary domination.
-/

namespace OMA.S_arxiv_2608_06044

open SimpleGraph

noncomputable def valid {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (f : V → ℕ) : Prop := by
  classical
  exact (∀ v, f v ≤ k) ∧
    ∀ v, f v = 0 → k ≤ ∑ u : V, if G.Adj v u then f u else 0

noncomputable def minimumWeight {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {n | ∃ f : V → ℕ, valid G k f ∧ n = ∑ v, f v}

def Roman {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  minimumWeight G 2 = 2 * minimumWeight G 1

theorem main : ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    Roman (G ⊕g H) ↔ Roman G ∧ Roman H := by sorry

end OMA.S_arxiv_2608_06044
