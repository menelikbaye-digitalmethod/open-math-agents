import Mathlib

namespace OMA.S_oeis_a090381

abbrev Plane := ℝ × ℝ

def triangle (t : Plane) := 0<t.1 ∧ 0<t.2 ∧ t.1+t.2<Real.pi

noncomputable def fraction {n : ℕ} (i : Fin n) : ℝ := ((i.val:ℝ)+1)/((n:ℝ)+1)

noncomputable def cut {n : ℕ} (a : ℝ) (i : Fin n) : ℝ :=
  Real.log (Real.sin (fraction i*a)/Real.sin ((1-fraction i)*a))

/-- Signed open cells. In positive trilinears x,y,z, the three coordinate
functions are u=log(y/z), v=log(z/x), and -u-v=log(x/y). Each interior
point off the sector lines contributes its list of strict half-plane signs. -/
def realizes {E : Type*} : List (E → ℝ) → List Bool → E → Prop
  | [], [], _ => True
  | f::fs, b::bs, x => (if b then 0<f x else f x<0) ∧ realizes fs bs x
  | _, _, _ => False

noncomputable def walls (n : ℕ) (t : Plane) : List (Plane → ℝ) :=
  (List.ofFn fun i : Fin n => fun p : Plane => p.1-cut t.1 i) ++
  (List.ofFn fun j : Fin n => fun p : Plane => p.2-cut t.2 j) ++
  (List.ofFn fun k : Fin n => fun p : Plane => -p.1-p.2-cut (Real.pi-t.1-t.2) k)

/-- An interior point has positive ordinary barycentric weights (p₁,p₂,1−p₁−p₂).
Dividing them by the three side lengths yields trilinear distance coordinates.
The side lengths here use the sine law with common scale one. -/
def interior (p : Plane) := 0<p.1 ∧ 0<p.2 ∧ p.1+p.2<1

noncomputable def chart (t p : Plane) : Plane :=
  let x := p.1 / Real.sin t.1
  let y := p.2 / Real.sin t.2
  let z := (1-p.1-p.2) / Real.sin (Real.pi-t.1-t.2)
  (Real.log (y/z),Real.log (z/x))

/-- The triangle interior after removing the sector chords, in ordinary
barycentric coordinates with their usual planar topology. -/
abbrev cutInterior (n : ℕ) (t : Plane) := {p : Plane //
  interior p ∧ ∀ f ∈ walls n t, f (chart t p) ≠ 0}

noncomputable def regions (n : ℕ) (t : Plane) : ℕ :=
  Nat.card (ConnectedComponents (cutInterior n t))

def Statement : Prop := ∀ n : ℕ, IsGreatest {k : ℕ | ∃ t : Plane, triangle t ∧ k=regions n t}
    (3*n*(n+1)+(if Even n then 1 else 0))

theorem main : Statement := by sorry
end OMA.S_oeis_a090381
