import Mathlib

/-!
# A257401: The leading constant in the cube diameter

Source: https://oeis.org/A257401
Slice moves are as in Demaine et al. (https://arxiv.org/abs/1106.5736),
with either quarter-turn and a half-turn each costing one move.
-/

namespace OMA.S_oeis_a257401

open Function

/-- A face specifies an axis and its positive or negative side. -/
abbrev Face := Fin 3 × Bool

/-- A sticker position specifies its cubie's coordinates and its facing.
Nonexterior positions have no sticker. -/
abbrev StickerPosition (n : ℕ) := (Fin 3 → Fin n) × Face

abbrev Coloring (n : ℕ) := StickerPosition n → Option Face

def solvedColoring (n : ℕ) : Coloring n := fun (pos, face) =>
  let exterior := if face.2 then (pos face.1).val + 1 = n else (pos face.1).val = 0
  if exterior then some face else none

/-- A state is solved when each face is uniform and the six colors differ. -/
def IsSolved {n : ℕ} (state : Coloring n) : Prop :=
  ∃ colors : Equiv.Perm Face, ∀ s, state s = (solvedColoring n s).map colors

/-- Rotate one slice by 90 degrees, acting on both the cubie location and
the orientation of its stickers. -/
def quarterTurn {n : ℕ} (axis : Fin 3) (layer : Fin n)
    (s : StickerPosition n) : StickerPosition n :=
  if s.1 axis = layer then
    let u := axis + 1
    let v := axis + 2
    let position := fun i =>
      if i = u then (s.1 v).rev else if i = v then s.1 u else s.1 i
    let face :=
      if s.2.1 = u then (v, s.2.2) else if s.2.1 = v then (u, !s.2.2) else s.2
    (position, face)
  else s

structure Move (n : ℕ) where
  axis : Fin 3
  layer : Fin n
  turns : Fin 3

def applyMove {n : ℕ} (state : Coloring n) (move : Move n) : Coloring n :=
  state ∘ (quarterTurn move.axis move.layer)^[move.turns.val + 1]

/-- Least number of moves to get from a reachable state to a solved one. -/
noncomputable def solveDistance {n : ℕ} (state : Coloring n) : ℕ :=
  sInf {d : ℕ | ∃ moves : List (Move n), moves.length = d ∧
    IsSolved (moves.foldl applyMove state)}

noncomputable def diameter (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ moves : List (Move n),
    solveDistance (moves.foldl applyMove (solvedColoring n)) = d}

theorem main :
    Filter.Tendsto (fun n : ℕ => (diameter n : ℝ) * Real.log n / (n : ℝ) ^ 2)
      Filter.atTop (nhds (Real.log ((Nat.factorial 24 : ℝ) / (Nat.factorial 4 : ℝ) ^ 6) / 4)) := by
  sorry

end OMA.S_oeis_a257401
