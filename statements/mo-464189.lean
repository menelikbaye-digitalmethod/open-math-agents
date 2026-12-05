import Mathlib

/-!
# Number of zeros of the zeta function along horizontal lines

Source: https://mathoverflow.net/questions/464189
Credit: @romechenko

The zeros considered here are nontrivial. With zeros counted with multiplicity,
strictly increasing positive ordinates require both uniqueness of the zero at
each ordinate and simplicity of that zero. Reflection in the critical line
explains why uniqueness alone is equivalent to the Riemann hypothesis.
-/

namespace OMA.S_mo_464189

/-- Nontrivial zeros at the given height in the upper half of the critical strip. -/
def ZerosAt (t : ℝ) :=
  { s : ℂ // 0 < s.re ∧ s.re < 1 ∧ s.im = t ∧ riemannZeta s = 0 }

/-- Does the list of positive ordinates, with each zero counted with its
multiplicity, have strictly positive consecutive gaps? -/
theorem main :
    ∀ t : ℝ, 0 < t →
      (∀ z w : ZerosAt t, z = w) ∧
      (∀ z : ZerosAt t, deriv riemannZeta z.val ≠ 0) := by
  sorry

end OMA.S_mo_464189
