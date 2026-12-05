import Mathlib
/-! # Aztec Diamond analogue for square-octagon graph
https://mathoverflow.net/questions/110169
-/
namespace OMA.S_mo_110169
abbrev Pt := ℤ × ℤ
def level (p : Pt) : ℤ := p.2 % 2 - p.1 % 2
def dist₁ (p c : Pt) : ℤ := |p.1-c.1| + |p.2-c.2|
/-- Vertices of the tiling are triangles in the dual: each unit cell is split along its diagonal of level-zero corners. -/
structure TileVertex where
  origin : Pt
  half : Bool

def corners (v : TileVertex) : Set Pt :=
  let x := v.origin.1
  let y := v.origin.2
  if x % 2 = y % 2 then
    {(x,y),(x+1,y+1), if v.half then (x+1,y) else (x,y+1)}
  else
    {(x+1,y),(x,y+1), if v.half then (x,y) else (x+1,y+1)}
/-- The union of the perimeters of the selected faces, in dual coordinates. -/
def edge (s : Set Pt) (v w : TileVertex) : Prop :=
  v ≠ w ∧ ∃ p ∈ corners v ∩ corners w, p ∈ s ∧ ∃ q ∈ corners v ∩ corners w, q ≠ p

def coneFaces (n : ℤ) (c : Pt) : Set Pt := {p | level p < n - dist₁ p c}
/-- A full diamond with a parity-selected outer layer. -/
def shape (n : ℤ) (c : Pt) : Set Pt := {p | dist₁ p c ≤ n-2 ∨ (dist₁ p c = n-1 ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 0)}

theorem main : ∀ (n : ℤ) (c : Pt), (n+c.1+c.2)%2 = 0 → level c < n →
  coneFaces n c = shape n c ∧ edge (coneFaces n c) = edge (shape n c) := by sorry
end OMA.S_mo_110169
