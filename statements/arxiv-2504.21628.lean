import Mathlib

/-!
# Pancyclicity under a Bang-Jensen–Gutin–Li type condition: Conjecture 1

Source: Zan-Bo Zhang, Wenhao Wu, Weihua He, https://arxiv.org/abs/2504.21628, *Cycles of lengths 3 and
n-1 in digraphs under a Bang-Jensen-Gutin-Li type condition*, Conjecture 1 (the conjecture of the abstract:
"We conjecture that this condition implies the existence of cycle of every length").

Conjecture 1 (verbatim): "Let D be a digraph with order n ≥ 3. Suppose that for any u ∈ V(D) belonging to
a nonadjacent dominated pair or a nonadjacent dominating pair, d(u) ≥ n, then D is pancyclic, unless
D ∈ D_L or D ∈ D_B." Here D_L is "the class of non-pancyclic LSD's defined in Theorem 1.3" and D_B is
"the class of balanced complete bipartite digraphs with at least 4 vertices".

Definitions, following the paper:
* Digraphs are finite, without loops and multiple arcs; `D.Adj u v` is the arc `u → v`.
* `x, y` are adjacent if `x → y` or `y → x`. A nonadjacent dominated (resp. dominating) pair is a pair of
  distinct nonadjacent vertices with a common in-neighbour (resp. out-neighbour).
* `d(u)` is the number of arcs between `u` and the rest of `D`: out-degree plus in-degree.
* `D` is pancyclic if it has a (directed) cycle of every length `k` with `3 ≤ k ≤ n`.
* An LSD (locally semicomplete digraph) is one in which the in-neighbourhood and the out-neighbourhood of
  every vertex induce semicomplete digraphs (every two distinct vertices adjacent).

Formalization notes:
* `D_L` is taken as "non-pancyclic locally semicomplete digraphs" (the paper's wording); the round
  decomposition of Theorem 1.3 only describes which LSDs these are, so this class contains the paper's.
* `D_B` is enlarged to: `n ≥ 4` and the vertex set splits into two halves of equal size with no arc inside
  either half. Every balanced complete bipartite digraph (under any reading of "complete") is of this form.
  Both enlargements only add exceptions, i.e. they weaken the conjecture.
* As in the printed conjecture, `D` is not assumed to be strongly connected.

Status: as written (for digraphs that need not be strong) the conjecture is FALSE. Counterexample on
`n = 5` vertices: arcs in both directions between `{a₁, a₂}` and `{b₁, b₂}` (a complete biorientation of
`K_{2,2}`) plus an arc from each of these four vertices to a sink `s`. The only nonadjacent pairs are
`{a₁, a₂}` and `{b₁, b₂}`, all four have `d = 5 = n`, there is no 3-cycle, `D` is not locally semicomplete
(the in-neighbourhood of `s` contains the nonadjacent pair `a₁, a₂`), and `n` is odd. The intended version
for strong digraphs (the setting of the paper's Theorems 1.4 and 1.5; a pancyclic digraph is strong) remains
open; an exhaustive computer search (all digraphs up to isomorphism) found no strong counterexample
with `n ≤ 7` vertices.
-/

namespace OMA.S_arxiv_2504_21628

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `u` and `v` are adjacent: there is an arc between them in some direction. -/
def Adjacent (D : Digraph V) (u v : V) : Prop := D.Adj u v ∨ D.Adj v u

/-- `d(u)`: out-degree plus in-degree. -/
def deg (D : Digraph V) [DecidableRel D.Adj] (u : V) : ℕ :=
  (univ.filter (fun v => D.Adj u v)).card + (univ.filter (fun v => D.Adj v u)).card

/-- `u` belongs to a nonadjacent dominated pair or a nonadjacent dominating pair. -/
def InNonadjacentPair (D : Digraph V) (u : V) : Prop :=
  ∃ v, v ≠ u ∧ ¬ Adjacent D u v ∧ ∃ w, (D.Adj w u ∧ D.Adj w v) ∨ (D.Adj u w ∧ D.Adj v w)

/-- `D` has a directed cycle of length `k`: distinct vertices `f 0 → f 1 → ⋯ → f (k-1) → f 0`. -/
def HasCycleOfLength (D : Digraph V) (k : ℕ) : Prop :=
  ∃ f : Fin k → V, Function.Injective f ∧ ∀ i : Fin k, D.Adj (f i) (f (finRotate k i))

/-- `D` has a cycle of every length from `3` to `n`. -/
def Pancyclic (D : Digraph V) : Prop :=
  ∀ k, 3 ≤ k → k ≤ Fintype.card V → HasCycleOfLength D k

/-- Locally semicomplete: any two distinct out-neighbours, and any two distinct in-neighbours, of a vertex
are adjacent. -/
def LocallySemicomplete (D : Digraph V) : Prop :=
  ∀ v a b, a ≠ b → ((D.Adj v a ∧ D.Adj v b) ∨ (D.Adj a v ∧ D.Adj b v)) → Adjacent D a b

/-- The exceptional class `D_L` (non-pancyclic locally semicomplete digraphs). -/
def InDL (D : Digraph V) : Prop := LocallySemicomplete D ∧ ¬ Pancyclic D

/-- Contains the exceptional class `D_B`: at least 4 vertices, split into two equal halves with no arc inside
either half. -/
def InDB (D : Digraph V) : Prop :=
  4 ≤ Fintype.card V ∧ ∃ S : Finset V, 2 * S.card = Fintype.card V ∧
    ∀ u v, D.Adj u v → (u ∈ S ↔ v ∉ S)

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    3 ≤ Fintype.card V → (∀ v, ¬ D.Adj v v) →
    (∀ u, InNonadjacentPair D u → Fintype.card V ≤ deg D u) →
    Pancyclic D ∨ InDL D ∨ InDB D := by
  sorry

end OMA.S_arxiv_2504_21628
