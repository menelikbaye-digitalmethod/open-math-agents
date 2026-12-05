import Mathlib

namespace OMA.S_oeis_a017101

abbrev Cell := ℤ × ℤ

inductive Dir | north | east | south | west
  deriving DecidableEq, Repr

def Dir.turn : Dir → Bool → Dir
  | .north, false => .east
  | .east, false => .south
  | .south, false => .west
  | .west, false => .north
  | .north, true => .west
  | .west, true => .south
  | .south, true => .east
  | .east, true => .north

def Dir.move : Dir → Cell → Cell
  | .north, (x,y) => (x,y-1)
  | .east, (x,y) => (x+1,y)
  | .south, (x,y) => (x,y+1)
  | .west, (x,y) => (x-1,y)

structure Ant where
  pos : Cell
  dir : Dir
  deriving DecidableEq, Repr

def Ant.advance (a : Ant) (left : Bool) : Ant :=
  let d := a.dir.turn left
  ⟨d.move a.pos, d⟩

structure World where
  black : Cell → Bool
  ants : Finset Ant

def step (w : World) : World := by
  classical
  let go := fun a : Ant => a.advance (w.black a.pos)
  let live := w.ants.filter fun a => ∀ b ∈ w.ants, (go b).pos = (go a).pos → b = a
  exact ⟨fun x => if ∃ a ∈ w.ants, a.pos = x then !(w.black x) else w.black x, live.image go⟩

def seedAnt {n : ℕ} (i : Fin n) (b : Bool) : Ant :=
  ⟨(3*(i.val:ℤ) + (if b then 1 else 0), if b then 2 else 0), .north⟩

def pack {n : ℕ} (a : Fin n → Bool → Ant) : Finset Ant :=
  Finset.univ.image fun k : Fin n × Bool => a k.1 k.2

def initial (n : ℕ) : World := ⟨fun _ => false, pack (seedAnt (n:=n))⟩
def T (n : ℕ) := 32*n + 12

def Statement : Prop := ∀ n : ℕ, 0 < n →
  step^[T n] (initial n) = initial n ∧
  ∀ p : ℕ, 0 < p → step^[p] (initial n) = initial n → T n ≤ p

theorem main : Statement := by sorry

end OMA.S_oeis_a017101
