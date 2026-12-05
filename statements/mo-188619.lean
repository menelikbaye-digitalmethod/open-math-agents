import Mathlib

namespace OMA.S_mo_188619

/-- Stereographic projection from `(-1,0)`. The parameter at infinity
is represented by `none`. -/
def rationalStereographic : Option ℚ → ℚ × ℚ
  | none => (-1, 0)
  | some t => ((1 - t^2) / (1 + t^2), (2*t) / (1 + t^2))

noncomputable def complexPoint (p : ℚ × ℚ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

/-- The projective representatives `[1:t]` and `[0:1]` in Gaussian coordinates. -/
noncomputable def gaussianRepresentative : Option ℚ → ℂ
  | none => Complex.I
  | some t => 1 + (t : ℂ) * Complex.I

/-- Stereography and the Hilbert 90 map give the same parametrization.
Each point on the rational circle has one projective parameter. -/
theorem main :
    (∀ p : ℚ × ℚ, p.1^2 + p.2^2 = 1 ↔ ∃! t : Option ℚ, rationalStereographic t = p) ∧
    (∀ t : Option ℚ, gaussianRepresentative t ≠ 0 ∧
      complexPoint (rationalStereographic t) = gaussianRepresentative t / star (gaussianRepresentative t)) := by
  sorry

end OMA.S_mo_188619
