import Mathlib

/-!
# Inverse Mellin integral of three Gamma factors

Source: https://mathoverflow.net/questions/125281 (Remy)
Credit: @parton69

The real parameter in the post is `i`, and `a = 1 + i`. The imaginary unit is
`Complex.I`. The post calls the integral an inverse Mellin transform. We use
its fundamental strip `1 + i < l < 2 + i`, to the right of the two left Gamma
pole families and to the left of the double pole at `2 + i`. The line `s = l - 2π u I`, with `u` increasing,
traverses the contour downwards. The factor `ds/(2π I)` is `-du`.

The Schläfli kernel is the standard integral for `2 u^(a/2) K_a(2 sqrt u)`
for `u > 0`. Its use gives one real formula for every allowed order.
The continuity clause answers the question about passage to integer `i`.

Kernel reference: https://dlmf.nist.gov/10.32.E10
-/

namespace OMA.S_mo_125281

open MeasureTheory Set

noncomputable def frequency (u : ℝ) : ℂ := (2 * Real.pi * u : ℝ) * Complex.I

noncomputable def contourLine (l u : ℝ) : ℂ := (l : ℂ) - frequency u

/-- The integrand in the question, with real parameter `a = 1 + i`. -/
noncomputable def contourIntegrand (a b l u : ℝ) : ℂ :=
  let s := contourLine l u
  (b : ℂ) ^ (-s) * Complex.Gamma ((a : ℂ) + 1 - s) * Complex.Gamma s * Complex.Gamma (s - (a : ℂ)) /
    (((a : ℂ) + 1 - s) * Complex.Gamma ((a : ℂ) + 2 - s))

noncomputable def besselWeight (a u y : ℝ) : ℝ :=
  y ^ (a - 1) * Real.exp (-y - u / y)

/-- The integral representation of `2 u^(a/2) K_a(2 sqrt u)`. -/
noncomputable def besselKernel (a u : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), besselWeight a u y

/-- The positive-orientation value, expressed as a real integral. -/
noncomputable def besselValue (a b : ℝ) : ℝ :=
  b ^ (-(a + 1)) * ∫ u in Ioo (0 : ℝ) b, Real.log (b / u) * besselKernel a u

theorem main : ∀ (i b : ℝ), 0 ≤ i → 0 < b →
    (∀ l : ℝ, 1 + i < l → l < 2 + i →
      Integrable (contourIntegrand (1 + i) b l) ∧
      -(∫ u, contourIntegrand (1 + i) b l u) = -(besselValue (1 + i) b : ℂ)) ∧
    ContinuousAt (fun j => besselValue (1 + j) b) i := by
  sorry

end OMA.S_mo_125281
