import Mathlib

namespace OMA.S_oeis_a087446

abbrev Pt := ℤ × ℤ
abbrev Dir := Fin 3

def sh (i : Dir) : Pt := if i=0 then (0,0) else if i=1 then (1,0) else (0,1)
def base : Pt := (1,1)
def downAt (u : Pt) (i : Dir) := u-sh i
def upFace (u : Pt) (i : Dir) := u+sh i
def downFace (v : Pt) (i : Dir) := v+base-sh i

inductive Cell
  | up (p : Pt) | down (p : Pt) | passage (u : Pt) (i : Dir) | dodec (f : Pt)
  deriving DecidableEq

/-- The 3.12.12 tiling has three dodecagons adjacent to every triangle. A passage represents the relative interior of the possible unit connector from up u to down (downAt u i). Its two incident dodecagons are indexed at its down end. -/
def incidence : Cell → Cell → Prop
  | .up u, .dodec f => ∃ i, upFace u i = f
  | .down v, .dodec f => ∃ i, downFace v i = f
  | .passage u _, .up v => u=v
  | .passage u i, .down v => downAt u i=v
  | .passage u i, .dodec f => ∃ j ≠ i, downFace (downAt u i) j=f
  | _, _ => False

def covered (U D : Finset Pt) : Cell → Prop
  | .up u => u ∈ U
  | .down v => v ∈ D
  | .passage u i => u ∈ U ∧ downAt u i ∈ D
  | .dodec _ => False

def anchor : Cell → Pt
  | .up p | .down p | .passage p _ | .dodec p => p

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

/-- Each included triangle contributes its sides facing the exterior. A connector
is drawn exactly when both ends are included. Its two sides are tested separately,
so a bridge with the exterior on both sides contributes two traversals. -/
noncomputable def outsideLength (U D : Finset Pt) : ℕ := by
  classical
  exact (∑ u ∈ U, hits fun i : Dir => Exterior U D (.dodec (upFace u i))) +
    (∑ v ∈ D, hits fun i : Dir => Exterior U D (.dodec (downFace v i))) +
    ∑ v ∈ D, ∑ i : Dir, if v+sh i ∈ U then
      hits (fun j : Dir => j ≠ i ∧ Exterior U D (.dodec (downFace v j))) else 0

end OMA.S_oeis_a087446

namespace OMA.S_oeis_a087446

abbrev Region := ℤ → ℤ → Prop

/-- Reach all triangle centers at distance at most r from the original up triangle.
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

/-- One-based A087446 consists of the residues 1 and 6 in each block of fifteen. -/
def term (n : ℕ) : ℕ := 15*((n-1)/2) + (if (n-1)%2=0 then 1 else 6)

def Statement : Prop :=
  (∀ r : ℕ, let U := centers r true; let D := centers r false
    outsideLength U D=3*term (r+1) ∧
    (∀ f, Exterior U D (.dodec f) ↔ ¬full U D f) ∧
    (fullFaces U D).card=3*(r/2)*(r/2+r%2-1)) ∧
  ∀ x y : ℤ, ∃ R : ℕ, ∀ r, R≤r → (ball r).1 x y ∧ (ball r).2 x y

theorem main : Statement := by sorry

end OMA.S_oeis_a087446
