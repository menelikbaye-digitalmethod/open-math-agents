import Mathlib

/-!
# Distance-preserving graph contraction to a given set of vertices

Source: https://mathoverflow.net/questions/309299
Credit: @marcusbuffett
-/

namespace OMA.S_mo_309299

open scoped BigOperators

open Set
open scoped ENNReal

/-- Cost of a walk when its interior vertices are listed in order.
An edge of weight infinity is absent, and parallel edges are represented by
their least weight. -/
def walkCost {V : Type*} (w : V → V → ℝ≥0∞) (x y : V) : List V → ℝ≥0∞
  | [] => w x y
  | z :: rest => w x z + walkCost w z y rest

/-- Shortest-path distance in the original weighted graph. -/
noncomputable def shortest {V : Type*} (w : V → V → ℝ≥0∞) (x y : V) : ℝ≥0∞ :=
  ⨅ p : List V, walkCost w x y p

/-- The terminal graph has one edge per pair of terminals, weighted by the
original shortest-path distance. Compute these weights by running a
shortest-path algorithm from each terminal. -/
noncomputable def terminalWeights {V : Type*} (w : V → V → ℝ≥0∞) (S : Set V) :
    S → S → ℝ≥0∞ :=
  fun x y => shortest w x y

/-- The terminal graph preserves all distances and has finite edge weights
when the original weighted graph is connected. -/
theorem main : ∀ {V : Type*} [Finite V] (w : V → V → ℝ≥0∞) (S : Set V),
    (∀ x, w x x = 0) → (∀ x y, w x y = w y x) →
    (∀ x y, ∃ p, walkCost w x y p < ⊤) →
    ∀ x y : S, terminalWeights w S x y < ⊤ ∧
      shortest (terminalWeights w S) x y = shortest w x y := by
  sorry

end OMA.S_mo_309299
