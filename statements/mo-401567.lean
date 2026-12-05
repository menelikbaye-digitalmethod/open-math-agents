import Mathlib

/-!
Title: Local expression of a quasi-projective variety under a finite morphism
Source: https://mathoverflow.net/questions/401567

We formalize the local one-generator assertion for the finite morphism
`(x,y) ↦ (x^2,y^2)` at the origin.  Its fiber algebra is
`ℂ[x,y]/(x^2,y^2)`, represented below in the basis `1,x,y,xy`.  The asserted
one-variable presentation would imply that every fiber element is a linear
combination of the first four powers of one element (higher powers reduce in
this four-dimensional fiber algebra).
-/
namespace OMA.S_mo_401567

structure Fiber where
  c : ℂ
  x : ℂ
  y : ℂ
  xy : ℂ

def addF (u v : Fiber) : Fiber :=
  ⟨u.c + v.c, u.x + v.x, u.y + v.y, u.xy + v.xy⟩

def smulF (a : ℂ) (u : Fiber) : Fiber :=
  ⟨a * u.c, a * u.x, a * u.y, a * u.xy⟩

def mulF (u v : Fiber) : Fiber :=
  ⟨u.c * v.c,
   u.c * v.x + u.x * v.c,
   u.c * v.y + u.y * v.c,
   u.c * v.xy + u.xy * v.c + u.x * v.y + u.y * v.x⟩

def oneF : Fiber := ⟨1, 0, 0, 0⟩

def xF : Fiber := ⟨0, 1, 0, 0⟩

def yF : Fiber := ⟨0, 0, 1, 0⟩

theorem main : ∃ z : Fiber, ∀ r : Fiber, ∃ a b c d : ℂ,
    r = addF (addF (addF (smulF a oneF) (smulF b z))
      (smulF c (mulF z z))) (smulF d (mulF (mulF z z) z)) := by
  sorry

end OMA.S_mo_401567
