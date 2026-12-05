import Mathlib

/-! Restriction of the relative tangent sheaf to the special fiber.
https://mathoverflow.net/questions/306313

Use the projective conic XY=tZ² over the DVR of the complex affine line at
zero. Its generic fiber is smooth and its special fiber is two transverse
lines (seminormal); both are hypersurfaces (Gorenstein). At the crossing the
total local ring is the complex polynomial ring in x,y localized at the
origin, with t=xy. Record a tangent vector by its two coordinate values.
The special tangent equation is ya+xb=0 modulo xy. A lift with common
denominator s a unit at the origin must satisfy the relative equation
exactly; its coordinate numerators agree with sa,sb modulo xy after
clearing denominators. Surjectivity on this stalk is necessary for base
change to be an isomorphism. -/
namespace OMA.S_mo_306313
abbrev P := MvPolynomial (Fin 2) ℂ
noncomputable abbrev x : P := MvPolynomial.X 0
noncomputable abbrev y : P := MvPolynomial.X 1

theorem main : ∀ a b : P, x*y ∣ y*a+x*b → ∃ s A B : P,
    MvPolynomial.eval (fun _ => 0) s ≠ 0 ∧ y*A+x*B=0 ∧
    x*y ∣ A-s*a ∧ x*y ∣ B-s*b := by sorry
end OMA.S_mo_306313
