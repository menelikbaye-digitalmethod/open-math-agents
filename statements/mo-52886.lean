import Mathlib.Data.Nat.Basic

/-!
# Square-symmetry classes of nearest- and next-nearest-neighbour walks

A walk on the integer square lattice is anchored, ordered, and has distinct vertices.
Axial steps and diagonal steps are counted separately. Square rotations and reflections
identify shapes, with no exchange of the initial and terminal monomers. This is the
convention fixed by the axial count (N+4)/8 quoted in the original question.
The bivariate counts below enumerate direction words and their distinct orbits.
Source: https://mathoverflow.net/questions/52886
Credit: @qingzhumengxiao
-/

namespace OMA.S_mo_52886

abbrev Point := Int × Int

/-- East, northeast, north, northwest, west, southwest, south, southeast. -/
def point (d : Fin 8) : Point :=
  match d.val with
  | 0 => (1,0)
  | 1 => (1,1)
  | 2 => (0,1)
  | 3 => (-1,1)
  | 4 => (-1,0)
  | 5 => (-1,-1)
  | 6 => (0,-1)
  | _ => (1,-1)

def plus (a b : Point) : Point := (a.1+b.1,a.2+b.2)

/-- The initial vertex followed by the successive integer-lattice positions. -/
def vertices : List (Fin 8) → List Point
  | [] => [(0,0)]
  | d :: rest => (0,0) :: (vertices rest).map (plus (point d))

def selfAvoid (w : List (Fin 8)) : Prop := (vertices w).Nodup

def actDir (g d : Fin 8) : Fin 8 :=
  ⟨(if g.val < 4 then 2*g.val+d.val else 2*(g.val-4)+8-d.val) % 8, by omega⟩

def actWord (g : Fin 8) (w : List (Fin 8)) : List (Fin 8) := w.map (actDir g)

def actPoint (g : Fin 8) (p : Point) : Point :=
  match g.val with
  | 0 => p
  | 1 => (-p.2,p.1)
  | 2 => (-p.1,-p.2)
  | 3 => (p.2,-p.1)
  | 4 => (p.1,-p.2)
  | 5 => (p.2,p.1)
  | 6 => (-p.1,p.2)
  | _ => (-p.2,-p.1)

abbrev Word := List (Fin 8)

def directions : List (Fin 8) := [0,1,2,3,4,5,6,7]

def allWords : Nat → List Word
  | 0 => [[]]
  | n+1 => directions.flatMap (fun d => (allWords n).map (d :: ·))

def diagonalCount (w : Word) : Nat := w.countP (fun d => d.val % 2 == 1)

def walks (a b : Nat) : List Word :=
  (allWords (a+b)).filter (fun w => decide (vertices w).Nodup && (diagonalCount w == b))

def sameShape (w v : Word) : Bool := directions.any (fun g => actWord g w == v)

def representative (ws : List Word) (w : Word) : Option Word := ws.find? (sameShape w)

def isRepresentative (ws : List Word) (w : Word) : Bool := representative ws w == some w

def rootedCount (a b : Nat) : Nat := (walks a b).length

def shapeCount (a b : Nat) : Nat := (walks a b).countP (isRepresentative (walks a b))

def correction (a b : Nat) : Nat :=
  if a+b = 0 then 7 else if a=0 ∨ b=0 then 4 else 0

theorem main : ∀ a b : Nat,
    shapeCount a b = (rootedCount a b + correction a b) / 8 := by
  sorry

end OMA.S_mo_52886

