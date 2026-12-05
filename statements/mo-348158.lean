import Mathlib

/-!
# Finite induced subgraphs of the n-dimensional rook graph

Source: https://mathoverflow.net/questions/348158
Credit: @marcusbuffett

Test edge colorings with n colors. For each color i, delete the edges of color i
and compute the components. A pair must be separated by exactly one deletion
if adjacent, and by at least two if distinct and nonadjacent.
-/

namespace OMA.S_mo_348158

abbrev EdgeColoring {V : Type} (G : SimpleGraph V) (n : ℕ) :=
  ∀ ⦃u v : V⦄, G.Adj u v → Fin n

def deleteColor {V : Type} {G : SimpleGraph V} {n : ℕ}
    (color : EdgeColoring G n) (i : Fin n) : Setoid V :=
  Relation.EqvGen.setoid (fun u v => ∃ h : G.Adj u v, color h ≠ i)

theorem main :
    ∀ (n : ℕ) (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
      ((∃ f : V ↪ (Fin n → ℕ), ∀ u v, G.Adj u v ↔ ∃! i, f u i ≠ f v i) ↔
      (∃ color : EdgeColoring G n,
        (∀ u v (h : G.Adj u v), color h.symm = color h) ∧
        (∀ u v, (∀ i, (deleteColor color i).r u v) → u = v) ∧
        (∀ u v, G.Adj u v ↔ ∃! i, ¬ (deleteColor color i).r u v))) := by sorry

end OMA.S_mo_348158
