import Mathlib

/-!
# Self-avoiding must-turn walks at a different scale

Joseph O'Rourke asks whether square-lattice walks that turn at every step can be
viewed as walks without the turn restriction at a different scale. Marco Golla's
comment pairs consecutive steps and rotates the lattice. The theorem gives the
extra condition that makes this correspondence exact for vertex self-avoidance.

Fix a horizontal first step (interchanging the coordinate axes handles the
vertical-first phase). A pair of signs specifies a horizontal step and then a
vertical step. In coordinates (u,v) on the rotated lattice the four sign pairs
are the four ordinary unit steps. Mark the square northeast of the departure
vertex for an east or north step, and southwest for a west or south step.
Squares are identified by their southwest corners. A lifted path is simple
exactly when both its coarse vertices and its marked squares are distinct.
With the terminal vertex omitted the same test handles simple closed paths,
since endpoints correspond under (u,v) ↦ (u+v,u−v). This gives the scale
description in the question for every even length, including every polygon.

Source: https://mathoverflow.net/questions/203225
-/
namespace OMA.S_mo_203225

abbrev Point := ℤ × ℤ
abbrev PairStep := Bool × Bool

inductive Dir where | east | north | west | south
  deriving DecidableEq

def collapse : PairStep → Dir
  | (true,true) => .east
  | (true,false) => .north
  | (false,false) => .west
  | (false,true) => .south

def sign (b : Bool) : ℤ := if b then 1 else -1

def liftPoint (p : Point) : Point := (p.1+p.2,p.1-p.2)

def advance (p : Point) : Dir → Point
  | .east => (p.1+1,p.2)
  | .north => (p.1,p.2+1)
  | .west => (p.1-1,p.2)
  | .south => (p.1,p.2-1)

def markedSquare (p : Point) : Dir → Point
  | .east | .north => p
  | .west | .south => (p.1-1,p.2-1)

def fineStep (p : Point) (s : PairStep) : Point := (p.1+sign s.1,p.2+sign s.2)

/-- Both vertices of every consecutive step pair, followed optionally by the endpoint. -/
def fineVisits (keepEnd : Bool) (p : Point) : List PairStep → List Point
  | [] => if keepEnd then [p] else []
  | s::ss => p :: (p.1+sign s.1,p.2) :: fineVisits keepEnd (fineStep p s) ss

def vertices (keepEnd : Bool) (p : Point) : List Dir → List Point
  | [] => if keepEnd then [p] else []
  | d::ds => p :: vertices keepEnd (advance p d) ds

def squares (p : Point) : List Dir → List Point
  | [] => []
  | d::ds => markedSquare p d :: squares (advance p d) ds

theorem main :
    Function.Bijective (List.map collapse) ∧
    ∀ (p : Point) (steps : List PairStep),
      steps.foldl fineStep (liftPoint p) = liftPoint ((steps.map collapse).foldl advance p) ∧
      ∀ keepEnd : Bool,
        (fineVisits keepEnd (liftPoint p) steps).Nodup ↔
          (vertices keepEnd p (steps.map collapse)).Nodup ∧
          (squares p (steps.map collapse)).Nodup := by
  sorry

end OMA.S_mo_203225
