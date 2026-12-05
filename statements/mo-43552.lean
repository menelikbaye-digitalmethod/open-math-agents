import Mathlib

namespace OMA.S_mo_43552

open Polynomial

structure Vec where
  x : ℝ
  y : ℝ
  z : ℝ

def dot (p d : Vec) := p.x*d.x + p.y*d.y + p.z*d.z

def atParam (p d : Vec) (t : ℝ) : Vec :=
  ⟨p.x+t*d.x, p.y+t*d.y, p.z+t*d.z⟩

noncomputable def onTorus (R r : ℝ) (q : Vec) : Prop :=
  (Real.sqrt (q.x^2 + q.y^2) - R)^2 + q.z^2 = r^2

noncomputable def mayHit (R r : ℝ) (p d : Vec) : Prop :=
  let a := dot d d
  let b := dot p d
  let disc := b^2 - a * (dot p p - (R+r)^2)
  0 ≤ disc ∧ |a*p.z - b*d.z| ≤ a*r + |d.z| * Real.sqrt disc

noncomputable def quartic (R r : ℝ) (p d : Vec) : ℝ[X] :=
  let a := dot d d
  let b := 2 * dot p d
  let c := dot p p + R^2 - r^2
  C (a^2)*X^4 + C (2*a*b)*X^3 +
    C (b^2+2*a*c-4*R^2*(d.x^2+d.y^2))*X^2 +
    C (2*b*c-8*R^2*(p.x*d.x+p.y*d.y))*X +
    C (c^2-4*R^2*(p.x^2+p.y^2))

noncomputable def hits (R r : ℝ) (p d : Vec) (ray : Bool) : Set ℝ := by
  classical
  exact if mayHit R r p d then
    {t | t ∈ (quartic R r p d).roots ∧ (ray = true → 0 ≤ t)} else ∅

theorem main : ∀ (R r : ℝ), 0 < r → r < R → ∀ (p d : Vec), 0 < dot d d →
    ∀ (ray : Bool), hits R r p d ray =
      {t | onTorus R r (atParam p d t) ∧ (ray = true → 0 ≤ t)} := by
  sorry

end OMA.S_mo_43552
