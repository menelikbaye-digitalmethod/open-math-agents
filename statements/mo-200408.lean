import Mathlib

/-!
# Quadrature domains for arc length

Source: https://mathoverflow.net/questions/200408
Credit: @TannerHurst

The question (MathOverflow 200408, asked by BigM in 2015) asks whether an ellipse is a quadrature
domain for arc-length measure: are there points `z_1, ..., z_n` inside an ellipse `E` and nonzero
constants `c_1, ..., c_n` such that, for every polynomial `p`, the integral of `p` against arc
length `ds` over `E` equals `c_1 p(z_1) + ... + c_n p(z_n)`?

What is stated: the full answer for every ellipse, namely that such points and constants exist
exactly when the ellipse is a circle (equal semi-axes). So for an ellipse that is not a circle,
which is what the question is about, the answer is NO. A circle of radius `r` and centre `z₀` is
the classical example of a quadrature domain for arc length: one point suffices (`n = 1`,
`z_1 = z₀`, `c_1 = 2πr`), by the mean value property.

Why NO is expected (not part of the formal statement). Such an identity would extend from
polynomials to every function holomorphic near the closed ellipse (polynomials approximate them
uniformly there), in particular to `1 / (w - z)` for `w` outside, so the Cauchy transform of arc
length on the boundary would be the rational function `w ↦ Σ c_k / (w - z_k)`. For the centred
ellipse with semi-axes `a > b`, on the boundary `ds = sqrt(S'(z)) dz`, where
`S(z) = ((a² + b²) z - 2ab sqrt(z² - f²)) / f²` (with `f² = a² - b²`) is the Schwarz function,
`S(z) = conj z` on the boundary. Here `sqrt(S')` is holomorphic inside the ellipse off the focal
segment `[-f, f]`, and the two boundary values of `S'` on that segment are distinct complex
conjugates at every point other than the centre. Moving the contour onto the segment, the Cauchy
transform continues inside with a nonzero jump across the focal segment, which a rational function
cannot have. A numerical check with 110-digit arithmetic agrees: for `a = 2, b = 1` the Hankel
determinants of the moments `∫ z^j ds` (`0 ≤ j ≤ 24`) stay far from zero up to size 13, while for
a circle they vanish from size 2 on, as they must when one point suffices. The answers on the
MathOverflow page were not consulted for this file.

Conventions:
* An ellipse is given by its centre `z₀ : ℂ`, a unit complex number `u` giving the direction of
  its first axis, and its semi-axes `a, b > 0`; every ellipse in the plane has this form. Its
  boundary is traced once by `ellipsePath z₀ u a b t = z₀ + u (a cos t + i b sin t)` for
  `0 ≤ t ≤ 2π`, and its inside is the set of points `z₀ + u (x + i y)` with real `x, y` and
  `(x / a)² + (y / b)² < 1` (`IsInside`).
* The integral against arc length is over the boundary curve, where arc length lives (the question
  writes `∫_E` with `ds_z`): for the parametrization `γ` above it is `∫₀^{2π} p(γ t) ‖γ'(t)‖ dt`
  (`arcLengthIntegral`).
* As in the question: polynomials with complex coefficients, nonzero complex constants `c_k`, any
  number `n` of points, and the points need not be distinct. (`n = 0` is not excluded: it changes
  nothing, since `p = 1` gives the perimeter, which is positive.) This property of an ellipse is
  `IsArcLengthQuadratureDomain`.
-/

namespace OMA.S_mo_200408

open Complex

/-- The boundary of the ellipse with centre `z₀`, axis direction `u` (a unit complex number) and
semi-axes `a`, `b`, traced once as `t` runs over `[0, 2π]`: `z₀ + u (a cos t + i b sin t)`. -/
noncomputable def ellipsePath (z₀ u : ℂ) (a b : ℝ) (t : ℝ) : ℂ :=
  z₀ + u * (((a * Real.cos t : ℝ) : ℂ) + ((b * Real.sin t : ℝ) : ℂ) * I)

/-- `z` lies inside the ellipse: `z = z₀ + u (x + i y)` with `(x / a)² + (y / b)² < 1`. -/
def IsInside (z₀ u : ℂ) (a b : ℝ) (z : ℂ) : Prop :=
  ∃ x y : ℝ, z = z₀ + u * ((x : ℂ) + (y : ℂ) * I) ∧ (x / a) ^ 2 + (y / b) ^ 2 < 1

/-- The integral of `g` against arc length over the boundary of the ellipse,
`∫₀^{2π} g(γ t) ‖γ'(t)‖ dt` with `γ = ellipsePath z₀ u a b`. -/
noncomputable def arcLengthIntegral (z₀ u : ℂ) (a b : ℝ) (g : ℂ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..2 * Real.pi,
    g (ellipsePath z₀ u a b t) * ((‖deriv (ellipsePath z₀ u a b) t‖ : ℝ) : ℂ)

/-- The property asked about: there are points `z_1, ..., z_n` inside the ellipse and nonzero
constants `c_1, ..., c_n` such that the arc-length integral over its boundary of every complex
polynomial `p` is `c_1 p(z_1) + ... + c_n p(z_n)`. -/
def IsArcLengthQuadratureDomain (z₀ u : ℂ) (a b : ℝ) : Prop :=
  ∃ (n : ℕ) (z : Fin n → ℂ) (c : Fin n → ℂ),
    (∀ k, IsInside z₀ u a b (z k)) ∧ (∀ k, c k ≠ 0) ∧
    ∀ p : Polynomial ℂ,
      arcLengthIntegral z₀ u a b (fun w => p.eval w) = ∑ k, c k * p.eval (z k)

/-- An ellipse is a quadrature domain for arc length, in the sense of the question, exactly when
it is a circle. In particular no ellipse other than a circle is one: the answer is NO. -/
theorem main : ∀ (z₀ u : ℂ) (a b : ℝ), ‖u‖ = 1 → 0 < a → 0 < b →
    (IsArcLengthQuadratureDomain z₀ u a b ↔ a = b) := by
  sorry

end OMA.S_mo_200408
