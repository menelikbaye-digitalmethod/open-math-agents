import Mathlib

/-!
# A290648: Faces enclosing an area in the triangular lattice.

Source: https://oeis.org/A290648
Credit: @Aryan-Poonacha

Use the two triangles in each unit rhombus of the triangular lattice.
The enclosing layer consists of the outside faces touching a vertex of the
region. A face shared by several boundary segments counts once, as specified
in the author's August 2017 edit discussion. The zero-area initial term is 6.
The expression for A067628 is the Harary–Harborth minimum-perimeter formula
recorded in that entry.
-/

namespace OMA.S_oeis_a290648

abbrev Vertex := ℤ × ℤ
abbrev Face := ℤ × ℤ × Bool

def vertices (f : Face) : Finset Vertex :=
  let (x,y,down) := f
  {(x+1,y), (x,y+1), if down then (x+1,y+1) else (x,y)}

def incident (v : Vertex) : Finset Face :=
  let (x,y) := v
  {(x,y,false), (x-1,y,false), (x,y-1,false),
   (x-1,y-1,true), (x-1,y,true), (x,y-1,true)}

def enclosing (s : Finset Face) : Finset Face :=
  ((s.biUnion vertices).biUnion incident) \ s

-- A connected polyiamond admits an ordering in which each added triangle
-- shares an edge with a previous one. Here the construction reads from the end.
def connectedOrder : List Face → Bool
  | [] => true
  | f :: fs => connectedOrder fs && (fs.isEmpty ||
      fs.any (fun g => decide ((vertices f ∩ vertices g).card = 2)))

noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 6 else sInf {m | ∃ fs : List Face, fs.Nodup ∧
    fs.length = n ∧ connectedOrder fs = true ∧ (enclosing fs.toFinset).card = m}

def perimeter (n : ℕ) : ℕ :=
  let r := Nat.sqrt (6*n)
  let c := if r*r = 6*n then r else r+1
  if c%2 = n%2 then c else c+1

theorem main : ∀ n : ℕ, a n = 2 * perimeter n + 6 := by
  sorry

end OMA.S_oeis_a290648
