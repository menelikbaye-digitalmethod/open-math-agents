import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Real.Basic

/-!
# Largest radius at which all closed graph balls have weighted-tree metrics

Source: https://mathoverflow.net/questions/417254
Credit: @davidNbreslauer

For a finite connected unweighted simple graph with girth g, every closed
ball of integer radius r, with its distances inherited from the whole graph,
is realizable as a positively weighted tree on exactly the ball's vertices
if and only if 4r ≤ g. For an acyclic graph every radius works. Thus a
graph containing a cycle has largest admissible integer radius floor(g/4).
The equilateral-three-point example in the source specifies that no extra
vertices may be introduced in the tree.
-/

namespace OMA.S_mo_417254

open SimpleGraph

/-- Sum of arbitrary real edge weights along a walk. -/
def realEdgeCost {S : Type*} {T : SimpleGraph S} (w : S → S → ℝ) :
    {x y : S} → T.Walk x y → ℝ
  | _,_,.nil => 0
  | x,_,.cons (v := y) _ p => w x y + realEdgeCost w p

/-- A weighted tree realizing the prescribed distances. Edge weights are arbitrary
positive symmetric real numbers. There are no additional vertices. -/
def RealWeightedTree {S : Type*} (D : S → S → ℕ) : Prop :=
  ∃ (T : SimpleGraph S) (w : S → S → ℝ), T.IsTree ∧
    (∀ a b, T.Adj a b → 0 < w a b ∧ w a b = w b a) ∧
    ∀ {x y : S} (p : T.Walk x y), p.IsPath → realEdgeCost w p = (D x y : ℝ)

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → ∀ r : ℕ,
    (∀ c : Fin n, RealWeightedTree (fun a b : {x : Fin n // G.dist c x ≤ r} =>
      G.dist a.val b.val)) ↔ G.IsAcyclic ∨ r ≤ G.girth / 4 := by
  sorry

end OMA.S_mo_417254
