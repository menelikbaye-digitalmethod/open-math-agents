import Mathlib

/-!
# Finite snapshots of the two-state turmite

Source: https://math.stackexchange.com/questions/298217
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We check finite snapshots of the last two-state rule displayed in
the question. The grid starts unpainted, and the head starts at
the origin facing north in state zero. Each step writes the color,
turns, updates the state, and moves one cell in the new direction.
-/

namespace OMA.S_mse_298217

abbrev Cell := ℤ × ℤ

structure Board where
  position : Cell
  direction : Fin 4
  state : Bool
  painted : List Cell

def move (d : Fin 4) : Cell :=
  match d.val with
  | 0 => (0,1)
  | 1 => (1,0)
  | 2 => (0,-1)
  | _ => (-1,0)

def rule : Bool → Bool → Bool × Fin 4 × Bool
  | false, false => (false,0,true)
  | false, true => (false,2,false)
  | true, false => (true,2,false)
  | true, true => (true,1,true)

def step (x : Board) : Board :=
  let (ink,turn,s) := rule x.state (x.painted.contains x.position)
  let d := x.direction+turn
  let m := move d
  let cells := if ink then
    if x.painted.contains x.position then x.painted else x.position::x.painted
    else x.painted.erase x.position
  ⟨(x.position.1+m.1,x.position.2+m.2),d,s,cells⟩

def run : ℕ → Board
  | 0 => ⟨(0,0),0,false,[]⟩
  | n+1 => step (run n)

def snapshot (n : ℕ) : Cell × Fin 4 × Bool × ℕ :=
  let b := run n
  (b.position,b.direction,b.state,b.painted.length)

theorem main :
    snapshot 50 = ((1,-1),0,false,7) ∧
    snapshot 100 = ((0,0),1,true,9) ∧
    snapshot 200 = ((-1,1),0,false,13) := by
  sorry

end OMA.S_mse_298217