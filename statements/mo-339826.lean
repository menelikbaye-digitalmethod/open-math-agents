import Mathlib.Combinatorics.SimpleGraph.Coloring

/-!
# Edge orientation of finite triangle-free graphs

Source: https://mathoverflow.net/questions/339826
Credit: @yhay81

For a finite triangle-free graph the question asks for conditions under which the edges can be
oriented so that there is no odd cycle `x₀, x₁, …, x_{2p}, x₀` in which, for each
`0 ≤ i ≤ p - 1`, both edges `[x_{2i}, x_{2i+1}]` and `[x_{2i+1}, x_{2i+2}]` are oriented towards
`x_{2i+1}` (the last edge `[x_{2p}, x₀]` is unconstrained). It says that if the graph is
3-colourable, one can easily find such an orientation.

Stated here: that claim, for every simple graph with a proper 3-colouring (finiteness and
triangle-freeness are not needed). An orientation is a relation `O` with `O u v` only for
edges `uv`, and exactly one of `O u v`, `O v u` for each edge. The forbidden configurations are
taken to be closed walks `x 0, …, x (2p), x 0` with the stated orientations (vertices may
repeat), which only makes the statement stronger.

Not stated here: the question's request for more general conditions, and the commenters'
examples of graphs with no such orientation.
-/

namespace OMA.S_mo_339826

/-- `O` orients every edge of `G` in exactly one direction, and only edges. -/
def IsOrientation {V : Type} (G : SimpleGraph V) (O : V → V → Prop) : Prop :=
  (∀ u v, O u v → G.Adj u v) ∧ ∀ u v, G.Adj u v → (O u v ↔ ¬ O v u)

/-- A closed walk `x 0, x 1, …, x (2p), x 0` in which the edges `x (2i) x (2i+1)` and
`x (2i+2) x (2i+1)` point towards `x (2i+1)` for every `i < p`. -/
def HasBadCycle {V : Type} (G : SimpleGraph V) (O : V → V → Prop) : Prop :=
  ∃ (p : ℕ) (x : ℕ → V), (∀ i < 2 * p, G.Adj (x i) (x (i + 1))) ∧ G.Adj (x (2 * p)) (x 0) ∧
    ∀ i < p, O (x (2 * i)) (x (2 * i + 1)) ∧ O (x (2 * i + 2)) (x (2 * i + 1))

/-- A 3-colourable graph has an orientation without bad odd cycles. -/
theorem main :
    ∀ (V : Type) (G : SimpleGraph V), Nonempty (G.Coloring (Fin 3)) →
      ∃ O : V → V → Prop, IsOrientation G O ∧ ¬ HasBadCycle G O := by
  sorry

end OMA.S_mo_339826
