import OMAStatements.S_arxiv_1809_05975
import Mathlib

/-!
# Reduction of Hadwiger's conjecture (arXiv 1809.05975 statement)

A graph in which every nonempty vertex set `W` has a vertex with at most `t - 2` neighbours
inside `W` (a `(t - 2)`-degenerate graph) is `(t - 1)`-colourable by the greedy argument: remove
such a vertex, colour the rest, and give the vertex a colour missing from its at most `t - 2`
neighbours. `H1` is this case of the conjecture (the degeneracy condition is written as
`card + 2 ≤ t`, so that for `t = 1` it forces the vertex set to be empty).

`H2` is the remaining case: graphs with no `K_t` minor that contain a nonempty vertex set `W`
in which every vertex has at least `t - 1` neighbours (a `(t - 1)`-core). This is where
Hadwiger's conjecture lives (minimum-degree arguments are the starting point of all known
partial results); it is open for `t ≥ 7`.
-/

namespace OMA.R_arxiv_1809_05975_R1

/-- `(t - 2)`-degenerate graphs with no `K_t` minor are `(t - 1)`-colourable. -/
def H1 : Prop :=
  ∀ (t : ℕ), 0 < t → ∀ (V : Type) [Finite V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G t →
    (∀ W : Finset V, W.Nonempty → ∃ v ∈ W, (W.filter (fun u => G.Adj v u)).card + 2 ≤ t) →
    G.Colorable (t - 1)

/-- The open case: graphs with no `K_t` minor containing a `(t - 1)`-core. -/
def H2 : Prop :=
  ∀ (t : ℕ), 0 < t → ∀ (V : Type) [Finite V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G t →
    (∃ W : Finset V, W.Nonempty ∧ ∀ v ∈ W, t < (W.filter (fun u => G.Adj v u)).card + 2) →
    G.Colorable (t - 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1809_05975.main := by
  intro h1 h2 t ht V _ G hG
  classical
  by_cases h : ∀ W : Finset V, W.Nonempty → ∃ v ∈ W, (W.filter (fun u => G.Adj v u)).card + 2 ≤ t
  · exact h1 t ht V G hG h
  · simp only [not_forall, not_exists, not_and, not_le, exists_prop] at h
    exact h2 t ht V G hG h

end OMA.R_arxiv_1809_05975_R1
