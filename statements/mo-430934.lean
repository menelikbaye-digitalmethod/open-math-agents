import Mathlib

/-!
# A cubic vanishing on secants to the rational normal quartic

A rational normal quartic is mentioned in the question. Its homogeneous
coordinates are (s⁴,s³t,s²t²,st³,t⁴). The determinant of the 3-by-3
Hankel matrix made from the coordinates is a nonzero cubic that vanishes on
every linear combination of two such vectors, hence on every secant line.
We prove this containment and nontriviality, not the converse or the general
classification of varieties with cubic secant hypersurfaces.

Source: https://mathoverflow.net/questions/430934
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_430934

def hankel (x0 x1 x2 x3 x4 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![x0,x1,x2; x1,x2,x3; x2,x3,x4]

theorem main :
    (∀ a b s t u v : ℂ,
      (hankel (a*s^4+b*u^4) (a*s^3*t+b*u^3*v)
        (a*s^2*t^2+b*u^2*v^2) (a*s*t^3+b*u*v^3)
        (a*t^4+b*v^4)).det = 0) ∧
    (hankel 0 0 1 0 0).det = -1 := by sorry

end OMA.S_mo_430934