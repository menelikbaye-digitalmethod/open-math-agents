import Mathlib

namespace OMA.S_mo_423520

/-- Independent sign changes of `w,t,s` preserve all three explicit quadrics
in MathOverflow 423520 and are involutions. The final witness shows that the
`w` sign change moves a point with `x=1`. This exhibits finite symmetries of
the defining equations; projective descent, the minimal resolution, and the
existence of infinite-order automorphisms are not formalized.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (x y z w t s a b c : ℂ) (ha : a^2=1) (hb : b^2=1) (hc : c^2=1) (h1 : x^2+x*y+y^2=w^2) (h2 : x^2+3*x*z+z^2=t^2) (h3 : y^2+5*y*z+z^2=s^2),
    (x^2+x*y+y^2=(a*w)^2 ∧ x^2+3*x*z+z^2=(b*t)^2 ∧
      y^2+5*y*z+z^2=(c*s)^2) ∧
    a*(a*w)=w ∧ b*(b*t)=t ∧ c*(c*s)=s ∧
    ((1:ℂ)^2+1*0+0^2=1^2 ∧ (1:ℂ)^2+3*1*0+0^2=1^2 ∧
      (0:ℂ)^2+5*0*0+0^2=0^2 ∧ (-1:ℂ) ≠ 1) := by
  sorry

end OMA.S_mo_423520
