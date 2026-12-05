import Mathlib

namespace OMA.S_oeis_a087444

abbrev Pt := ℤ × ℤ
abbrev Dir := Fin 3

def sh (i : Dir) : Pt := if i=0 then (0,0) else if i=1 then (1,0) else (0,1)
def base : Pt := (1,1)
def downAt (u : Pt) (i : Dir) := u-sh i
def upFace (u : Pt) (i : Dir) := u+sh i
def downFace (v : Pt) (i : Dir) := v+base-sh i

/-- The free half of counterclockwise side i faces the honeycomb hexagon
between connectors i and i+1. The opposite index is i+2 modulo 3. -/
def far (i : Dir) : Dir := i+2
def near (i : Dir) : Dir := i+1

inductive Cell | up (p : Pt) | down (p : Pt) | face (f : Pt)
  deriving DecidableEq

/-- In the kagome picture the two selected triangle tips can meet at a
point. In the chiral picture the corresponding triangles share a unit
bond. Every triangle has three sides against hexagonal face cells. -/
def incidence (chiral : Bool) : Cell → Cell → Prop
  | .up u, .face f => ∃ i, upFace u i=f
  | .down v, .face f => ∃ i, downFace v i=f
  | .up u, .down v => chiral=true ∧ ∃ i, downAt u i=v
  | _,_ => False

def covered (U D : Finset Pt) : Cell → Prop
  | .up u => u ∈ U
  | .down v => v ∈ D
  | .face _ => False

def anchor : Cell → Pt
  | .up p | .down p | .face p => p

def emptyStep (chiral : Bool) (U D : Finset Pt) (a b : Cell) : Prop :=
  ¬ covered U D a ∧ ¬ covered U D b ∧ (incidence chiral a b ∨ incidence chiral b a)

def Exterior (chiral : Bool) (U D : Finset Pt) (c : Cell) : Prop :=
  ¬ covered U D c ∧ ∀ M : ℕ, ∃ t,
    Relation.ReflTransGen (emptyStep chiral U D) c t ∧
      (M : ℤ) < |(anchor t).1| + |(anchor t).2|

def full (U D : Finset Pt) (f : Pt) : Prop :=
  (∀ i : Dir, f-sh i ∈ U) ∧ ∀ i : Dir, f-base+sh i ∈ D

noncomputable def fullFaces (U D : Finset Pt) : Finset Pt := by
  classical
  exact (U.biUnion fun u => Finset.univ.image (upFace u)).filter (full U D)

noncomputable def hits {α : Type} [Fintype α] (p : α → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter p).card

/-- The kagome triangle has three unit sides abutting its three face cells. -/
noncomputable def kagome (U D : Finset Pt) : ℕ :=
  (∑ u ∈ U, hits fun i : Dir => Exterior false U D (.face (upFace u i))) +
  (∑ v ∈ D, hits fun i : Dir => Exterior false U D (.face (downFace v i)))

/-- A chiral triangle has side length two. Its first unit bond is shared
with the opposing triangle, and its second faces a hexagon. -/
noncomputable def upBonds (U D : Finset Pt) (u : Pt) (i : Dir) : ℕ := by
  classical
  exact (if Exterior true U D (.down (downAt u i)) then 1 else 0) +
    (if Exterior true U D (.face (upFace u (far i))) then 1 else 0)

noncomputable def downBonds (U D : Finset Pt) (v : Pt) (i : Dir) : ℕ := by
  classical
  exact (if Exterior true U D (.up (v+sh i)) then 1 else 0) +
    (if Exterior true U D (.face (downFace v (far i))) then 1 else 0)

/-- Long sides have two consecutive outside bonds, short sides have one. -/
noncomputable def chiralSides (length : ℕ) (U D : Finset Pt) : ℕ :=
  (∑ u ∈ U, hits fun i : Dir => upBonds U D u i=length) +
  (∑ v ∈ D, hits fun i : Dir => downBonds U D v i=length)

/-- Coordinates in the triangular lattice for the handed drawing. The basis
vectors are two unit vectors meeting at sixty degrees. -/
def lattice (p : Pt) : Pt := (-2*p.1+p.2, -p.1-3*p.2)
def sideVec (i : Dir) : Pt := if i=0 then (1,0) else if i=1 then (-1,1) else (0,-1)
def corner (i : Dir) : Pt := if i=0 then (0,0) else if i=1 then (2,0) else (0,2)
def upTip (u : Pt) (i : Dir) : Pt := lattice u + corner i
def downTip (v : Pt) (i : Dir) : Pt := lattice v + (1,0) - corner i

/-- Opposing triangles share their first unit bond. Distinct supporting
three-bond groups on one line have starts separated by at least seven units. -/
def BondGeometry : Prop :=
  (∀ u i, downTip (downAt u i) i = upTip u i + sideVec i) ∧
  (∀ u i, upTip u (near i) = upTip u i + (2:ℤ) • sideVec i) ∧
  (∀ v i, downTip v (near i) = downTip v i - (2:ℤ) • sideVec i) ∧
  (∀ (p q : Pt) (i : Dir) (z : ℤ), lattice p = lattice q + z • sideVec i → 7 ∣ z) ∧
  Function.Injective lattice

end OMA.S_oeis_a087444
namespace OMA.S_oeis_a087444

abbrev Region := ℤ → ℤ → Prop

/-- Reach all hexagon centers at distance at most r from the original up hexagon.
An up center (x,y) is adjacent to the down centers (x,y),(x−1,y),(x,y−1). -/
def ball : ℕ → Region × Region
  | 0 => (fun x y => x=0 ∧ y=0, fun _ _ => False)
  | r+1 =>
    let (u,v) := ball r
    (fun x y => u x y ∨ v x y ∨ v (x-1) y ∨ v x (y-1),
     fun x y => v x y ∨ u x y ∨ u (x+1) y ∨ u x (y+1))

/-- Use up coordinates for the color of the last shell. At odd radii the
central inversion swaps the two colors and sends (x,y) to (−x,−y). -/
noncomputable def centers (r : ℕ) (outer : Bool) : Finset Pt := by
  classical
  exact ((Finset.Icc (-(r:ℤ)-1) (r+1)) ×ˢ (Finset.Icc (-(r:ℤ)-1) (r+1))).filter fun p =>
    if r%2=0 then (if outer then (ball r).1 p.1 p.2 else (ball r).2 p.1 p.2)
    else (if outer then (ball r).2 (-p.1) (-p.2) else (ball r).1 (-p.1) (-p.2))

/-- One-based A087444 consists of the residues 1,4 in each successive block of nine. -/
def term (n : ℕ) : ℕ := 9*((n-1)/2) + (if (n-1)%2=0 then 1 else 4)

def Statement : Prop := BondGeometry ∧ ∀ r : ℕ,
  let U := centers r true; let D := centers r false
  kagome U D = 3*term (r+1) ∧
    chiralSides 2 U D + chiralSides 1 U D = 3*term (r+1) ∧
    chiralSides 2 U D = 9*(r/2)+3+3*(r%2) ∧
    chiralSides 1 U D = 18*(r/2)+6*(r%2)

theorem main : Statement := by sorry

end OMA.S_oeis_a087444
