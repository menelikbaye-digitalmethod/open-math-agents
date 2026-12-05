import Mathlib

/-!
# Exponential integral, Abramowitz and Stegun 5.1.11

Source: https://mathoverflow.net/questions/67011
Credit: @joaonevess

Question: How to derive that equation (5.1.11 in Abramowitz and Stegun)
$E_1(z)=-\gamma-\ln z-\sum_{n=1}^{\infty}(-1)^n z^n/(n\,n!)$
$(|\arg z|<\pi)$, where $E_1(z):=\int_z^\infty e^{-t}/t$.

The only posted answer points to the incomplete gamma function for the
derivation. The proof uses the exponential series and the derivative of
the gamma function at one to identify the integration constant.

The domain is the slit plane, equivalently the nonzero complex numbers
whose principal argument has absolute value less than pi. The logarithm
is the principal complex logarithm and gamma is the Euler–Mascheroni
constant. The defining contour runs from $z$ to $1$ along a straight
segment in the slit plane and then along the positive real axis to
infinity. The segment is parameterized from $1$ to $z$ and subtracted
to give its stated orientation. The series index in Lean starts at zero,
so index $n$ corresponds to term number $n+1$ in the question, with
$(-z)^{n+1}=(-1)^{n+1}z^{n+1}$. There are no numerical data to check.
-/

namespace OMA.S_mo_67011

open MeasureTheory Set Filter Topology
open scoped Interval

noncomputable def segmentPoint (z : ℂ) (s : ℝ) : ℂ := 1 + (s : ℂ) * (z - 1)

noncomputable def exponentialIntegral (z : ℂ) : ℂ :=
  ((∫ t in Ioi (1 : ℝ), Real.exp (-t) / t) : ℝ) -
    ∫ s in (0 : ℝ)..1, (Complex.exp (-(segmentPoint z s)) / segmentPoint z s) * (z - 1)

noncomputable def seriesTerm (n : ℕ) (z : ℂ) : ℂ :=
  (-z) ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ))

noncomputable def series (z : ℂ) : ℂ :=
  ∑' n : ℕ, seriesTerm n z

theorem main : ∀ z : ℂ, z ∈ Complex.slitPlane →
    exponentialIntegral z = -(Real.eulerMascheroniConstant : ℂ) - Complex.log z - series z := by
  sorry

end OMA.S_mo_67011
