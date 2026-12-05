import Mathlib
/-! # Efficiently determining surface intersections along a line segment
Source: https://mathoverflow.net/questions/441403

Bounding-volume hierarchy broad-phase algorithm: given enclosing boxes computed
in preprocessing, traverse only overlapping nodes, then apply the existing exact
surface intersection routine to the returned candidates. The theorem says this
preserves ALL intersection points, for arbitrary surfaces. No worst-case speedup
is claimed. Real comparisons are interpreted in the real-arithmetic model.
-/
namespace OMA.S_mo_441403
abbrev Pt := Fin 3 → ℝ
structure Box where
  lo : Pt
  hi : Pt
inductive Tree (α : Type) where
  | leaf (s : α)
  | node (b : Box) (left right : Tree α)
def ids {α} : Tree α → List α
  | .leaf s => [s]
  | .node _ l r => ids l ++ ids r
def Valid {α} (surf : α → Set Pt) : Tree α → Prop
  | .leaf _ => True
  | .node b l r => (∀ s ∈ ids l ++ ids r, ∀ p ∈ surf s, ∀ i, b.lo i ≤ p i ∧ p i ≤ b.hi i) ∧ Valid surf l ∧ Valid surf r
def along (a z p : Pt) : Prop := ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i, p i = (1-t)*a i + t*z i
def overlaps (a z : Pt) (b : Box) : Prop := ∀ i, min (a i) (z i) ≤ b.hi i ∧ b.lo i ≤ max (a i) (z i)
noncomputable instance (a z : Pt) (b : Box) : Decidable (overlaps a z b) := by unfold overlaps; infer_instance
noncomputable def visit {α} (a z : Pt) : Tree α → List α
  | .leaf s => [s]
  | .node b l r => if overlaps a z b then visit a z l ++ visit a z r else []
theorem main : ∀ {α : Type} (surf : α → Set Pt) (a z : Pt) (tree : Tree α), Valid surf tree → ∀ p, (∃ s ∈ visit a z tree, p ∈ surf s ∧ along a z p) ↔ (∃ s ∈ ids tree, p ∈ surf s ∧ along a z p) := by sorry
end OMA.S_mo_441403
