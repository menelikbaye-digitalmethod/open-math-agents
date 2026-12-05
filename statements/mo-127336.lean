import Mathlib

/-!
# A question on the SYZ mirror symmetry

Source: https://mathoverflow.net/questions/127336

The claimed naturalness requires holomorphic compatibility of the coordinates
`x + i y` under smooth changes of the base coordinate, with the tangent
coordinate transforming by the derivative. The statement below is that
compatibility in dimension one. It is a local condition: a smooth real
coordinate of an arc of a compact circle can be postcomposed with a smooth
change of real coordinates.
-/

namespace OMA.S_mo_127336

/-- The transition in the proposed complex coordinates on a tangent bundle. -/
noncomputable def tangentChange (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  (f z.re : ℂ) + Complex.I * ((deriv f z.re * z.im : ℝ) : ℂ)

theorem main :
    ∀ (U V : Set ℝ) (_ : IsOpen U) (_ : IsOpen V) (f g : ℝ → ℝ),
      Set.MapsTo f U V → Set.MapsTo g V U →
      Set.LeftInvOn g f U → Set.LeftInvOn f g V →
      ContDiffOn ℝ ⊤ f U → ContDiffOn ℝ ⊤ g V →
      ∀ z : ℂ, z.re ∈ U → DifferentiableAt ℂ (tangentChange f) z := by
  sorry

end OMA.S_mo_127336
