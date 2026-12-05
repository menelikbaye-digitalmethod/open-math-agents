import Mathlib

/-! Source: https://mathoverflow.net/questions/76825 -/

namespace OMA.S_mo_76825

open SimpleGraph

/-- Updated distance obtained from the old distance table and one shortcut. -/
def shortcutDistance {V : Type*} (d : V → V → ℕ) (uv : V × V) (x y : V) : ℕ :=
  min (d x y) (min (d x uv.1 + 1 + d uv.2 y) (d x uv.2 + 1 + d uv.1 y))

/-- Add a shortcut after the candidates have been scored from the current table. -/
def addShortcut {V : Type*} (G : SimpleGraph V) (uv : V × V) : SimpleGraph V :=
  G ⊔ edge uv.1 uv.2

/-- For any number of shortcuts, updating the distance table uses no new shortest-path
computations. To choose a shortcut greedily, minimize the sum of the updated distances
over the candidates, then reuse the chosen table for the next step. -/
theorem main :
  ∀ {V : Type} (G : SimpleGraph V), G.Connected → ∀ shortcuts : List (V × V),
    (∀ uv ∈ shortcuts, uv.1 ≠ uv.2) →
    (shortcuts.foldl addShortcut G).dist = shortcuts.foldl shortcutDistance G.dist := by sorry

end OMA.S_mo_76825
