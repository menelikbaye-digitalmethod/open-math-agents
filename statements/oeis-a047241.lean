import Mathlib

namespace OMA.S_oeis_a047241

abbrev Pt := ℤ × ℤ
abbrev Dir := Fin 3

def sh (i : Dir) : Pt := if i=0 then (0,0) else if i=1 then (1,0) else (0,1)
def base : Pt := (1,1)
def downAt (u : Pt) (i : Dir) := u-sh i
def upFace (u : Pt) (i : Dir) := u+sh i
def downFace (v : Pt) (i : Dir) := v+base-sh i

inductive Cell
  | up (p : Pt) | down (p : Pt) | square (u : Pt) (i : Dir) | dodec (f : Pt)
  deriving DecidableEq

/-- The sides in the 4.6.12 tiling, specified at the hexagon or square end. -/
def incidence : Cell → Cell → Prop
  | .up u, .dodec f => ∃ i, upFace u i = f
  | .down v, .dodec f => ∃ i, downFace v i = f
  | .square u _, .up v => u=v
  | .square u i, .down v => downAt u i=v
  | .square u i, .dodec f => ∃ j ≠ i, upFace u j=f
  | _, _ => False

def covered (U D : Finset Pt) : Cell → Prop
  | .up u => u ∈ U
  | .down v => v ∈ D
  | .square u i => u ∈ U ∨ downAt u i ∈ D
  | .dodec _ => False

def anchor : Cell → Pt
  | .up p | .down p | .square p _ | .dodec p => p

def emptyStep (U D : Finset Pt) (a b : Cell) : Prop :=
  ¬ covered U D a ∧ ¬ covered U D b ∧ (incidence a b ∨ incidence b a)

def Exterior (U D : Finset Pt) (c : Cell) : Prop :=
  ¬ covered U D c ∧ ∀ M : ℕ, ∃ t,
    Relation.ReflTransGen (emptyStep U D) c t ∧
      (M : ℤ) < |(anchor t).1| + |(anchor t).2|

def full (U D : Finset Pt) (f : Pt) : Prop :=
  (∀ i : Dir, f-sh i ∈ U) ∧ ∀ i : Dir, f-base+sh i ∈ D

noncomputable def fullFaces (U D : Finset Pt) : Finset Pt := by
  classical
  exact (U.biUnion fun u => Finset.univ.image (upFace u)).filter (full U D)

noncomputable def hits {α : Type} [Fintype α] (p : α → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter p).card

/-- Count outside-facing unit sides of every included hexagon and square.
All down centers in a normalized ball have their three up neighbors included. -/
noncomputable def outsideLength (U D : Finset Pt) : ℕ := by
  classical
  exact (∑ u ∈ U, hits fun i : Dir => Exterior U D (.dodec (upFace u i))) +
  (∑ v ∈ D, hits fun i : Dir => Exterior U D (.dodec (downFace v i))) +
  ∑ u ∈ U, ∑ i : Dir,
    ((hits fun j : Dir => j ≠ i ∧ Exterior U D (.dodec (upFace u j))) +
    (if Exterior U D (.down (downAt u i)) then 1 else 0))

end OMA.S_oeis_a047241
namespace OMA.S_oeis_a047241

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

/-- One-based A047241 consists of the residues 1,3 in each successive block of six. -/
def term (n : ℕ) : ℕ := 6*((n-1)/2) + (if (n-1)%2=0 then 1 else 3)

def Statement : Prop := ∀ r : ℕ,
  outsideLength (centers r true) (centers r false) = 12*term (r+1)

theorem main : Statement := by sorry

end OMA.S_oeis_a047241
