import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic

/-!
# PageRank Markov-chain reductions

Source: https://mathoverflow.net/questions/394189/pagerank-markov-chain-reductions
Credit: @max-x-x

The post asks whether deleting a vertex and adding its predecessor-to-successor edges always
allows a PageRank model with the old stationary distribution renormalized on the remaining
vertices. The model still requires a stochastic weight row supported on the graph at every
vertex, and permits the follow probability to be zero. Jochen Glück observed the zero-follow
construction in the comments. The final conjunct treats the original graph convention, which
allows loops, with a two-vertex obstruction even when the remaining mass is positive. The
source's later comment also raises a local running-time question.
-/

open scoped BigOperators Matrix

namespace OMA.S_mo_394189

universe u

def Probability {V : Type u} [Fintype V] (p : V → ℝ) : Prop :=
  (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1

structure PageRankData {V : Type u} [Fintype V] [DecidableEq V] (E : V → V → Prop) where
  restart : V → ℝ
  follow : V → ℝ
  weights : Matrix V V ℝ
  restart_probability : Probability restart
  follow_range : ∀ i, follow i ∈ Set.Icc (0 : ℝ) 1
  stochastic_weights : weights ∈ Matrix.rowStochastic ℝ V
  supported : ∀ i j, ¬ E i j → weights i j = 0

def PageRankData.transition {V : Type u} [Fintype V] [DecidableEq V] {E : V → V → Prop}
    (D : PageRankData E) : Matrix V V ℝ :=
  fun i j ↦ D.follow i * D.weights i j + (1 - D.follow i) * D.restart j

def Stationary {V : Type u} [Fintype V] (M : Matrix V V ℝ) (p : V → ℝ) : Prop :=
  Probability p ∧ p ᵥ* M = p

abbrev Retained {V : Type u} (v : V) := {w : V // w ≠ v}

def reducedEdges {V : Type u} (E : V → V → Prop) (v : V) (i j : Retained v) : Prop :=
  E i.1 j.1 ∨ (E i.1 v ∧ E v j.1)

def ReductionExists {V : Type u} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (v : V) (p : V → ℝ) : Prop :=
  ∃ D : PageRankData (reducedEdges E v), ∃ q : Retained v → ℝ,
    Stationary D.transition q ∧ ∃ c : ℝ, 0 < c ∧ ∀ i, q i = c * p i.1

def twoVertexObstruction : Prop :=
  ∃ (E : Fin 2 → Fin 2 → Prop) (D : PageRankData E) (p : Fin 2 → ℝ) (v : Fin 2),
    Stationary D.transition p ∧ (0 < ∑ i : Retained v, p i.1) ∧ ¬ ReductionExists E v p

/-- Exact criteria for deleting a vertex under the specified PageRank model. -/
theorem main :
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (E : V → V → Prop)
      (D : PageRankData E) (p : V → ℝ), Stationary D.transition p → ∀ v : V,
      ReductionExists E v p ↔ (0 < ∑ i : Retained v, p i.1) ∧
        (∀ i : Retained v, ∃ j : Retained v, reducedEdges E v i j)) ∧
    twoVertexObstruction := by
  sorry

end OMA.S_mo_394189
