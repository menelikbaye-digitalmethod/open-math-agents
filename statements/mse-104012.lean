import Mathlib

/-!
# A cube-net packing within twelve squares of a 12 by 12 rectangle

Source: https://math.stackexchange.com/questions/104012
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

There are twenty-two disjoint cube nets inside the board. A tile lists
its squares in a connected order and gives the frame of each square
when folded. Neighboring squares are related by the required
quarter-turn, and the six outward normals are distinct. The packing
covers 132 squares and has no protrusions.
-/

namespace OMA.S_mse_104012

abbrev Cell := ℤ × ℤ
abbrev Axis := ℤ × ℤ × ℤ
abbrev Frame := Axis × Axis × Axis
abbrev Face := Cell × Frame
abbrev Tile := List Face

def negAxis (a : Axis) : Axis := (-a.1,-a.2.1,-a.2.2)

def baseFrame : Frame := ((1,0,0),(0,1,0),(0,0,1))

def turn (u v : Cell) (f : Frame) : Option Frame :=
  let d := (v.1-u.1, v.2-u.2)
  let (a,b,c) := f
  if d = (1,0) then some (negAxis c,b,a)
  else if d = (-1,0) then some (c,b,negAxis a)
  else if d = (0,1) then some (a,negAxis c,b)
  else if d = (0,-1) then some (a,c,negAxis b)
  else none

def connected (seen : List Face) : List Face → Bool
  | [] => true
  | f::fs => (seen.any fun g => (turn g.1 f.1 g.2).isSome) && connected (f::seen) fs

def foldable (tile : Tile) : Prop :=
  tile.length = 6 ∧
  tile.head?.map Prod.snd = some baseFrame ∧
  connected (tile.take 1) (tile.drop 1) = true ∧
  (tile.map fun f => f.2.2.2).Nodup ∧
  (tile.all fun f => tile.all fun g =>
    match turn f.1 g.1 f.2 with
    | none => true
    | some fr => decide (fr = g.2)) = true

def cells (tiles : List Tile) : List Cell := tiles.flatMap (List.map Prod.fst)

theorem main : ∃ tiles : List Tile,
    tiles.length = 22 ∧ (∀ tile ∈ tiles, foldable tile) ∧
    (cells tiles).Nodup ∧ (cells tiles).length = 132 ∧
    ∀ c ∈ cells tiles, 0 ≤ c.1 ∧ c.1 < 12 ∧ 0 ≤ c.2 ∧ c.2 < 12 := by
  sorry

end OMA.S_mse_104012