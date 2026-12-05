import Mathlib

/-! # Darboux-like coordinates on a Kähler manifold
Source: https://mathoverflow.net/questions/230623

In complex dimension one, every positive smooth conformal metric on the
standard complex plane is Kähler: J is multiplication by I and the fundamental
2-form is automatically closed, since the real dimension is two.
-/

namespace OMA.S_mo_230623

structure ConformalKahlerPlane where
  coefficient : ℂ → ℝ
  smooth : ContDiff ℝ ⊤ coefficient
  positive : ∀ z, 0 < coefficient z

noncomputable def metric (K : ConformalKahlerPlane) (z u v : ℂ) : ℝ :=
  K.coefficient z * (starRingEnd ℂ u * v).re
noncomputable def omega (K : ConformalKahlerPlane) (z u v : ℂ) : ℝ :=
  K.coefficient z * (starRingEnd ℂ u * v).im

/-- There is a Kähler metric for which no holomorphic coordinates on any
neighborhood of the origin put the Kähler form into standard form. -/
theorem main : ∃ K : ConformalKahlerPlane,
  ¬ ∃ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U ∧ 0 ∈ U ∧
    DifferentiableOn ℂ f U ∧
    ∀ z ∈ U, ∀ u v : ℂ,
      omega K z u v = (starRingEnd ℂ (deriv f z * u) * (deriv f z * v)).im := by sorry

end OMA.S_mo_230623
