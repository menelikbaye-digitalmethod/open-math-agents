import Mathlib

/-!
# Minkowski's Inequality for Integrals in Orlicz spaces

Source: https://mathoverflow.net/questions/116167
Credit: @xor2k

The question (MathOverflow 116167) reads:
  Suppose f:[0,infinity) to [0,infinity) is convex and increasing, f^{-1}:[0,infinity) to
  [0,infinity) is concave and increasing and int_{B(0,delta)} rho^delta(z) dz = 1.
  Is it true that
  f^{-1}( int_{B(0,h)} f( int_{B(0,delta)} |u(x,z)| rho^delta(z) dz ) dx )
    <= int_{B(0,delta)} f^{-1}( int_{B(0,h)} f(|u(x,z)|) dx ) rho^delta(z) dz ?
  When f(t)=t^p, then f^{-1}(t)=t^(1/p) and this is precisely Minkowski's Inequality for
  integrals, as the title suggests [...]. Does this theorem stretch to some class of
  N-functions f (Delta_2, etc.)?

What is stated: the displayed inequality, for all data satisfying the hypotheses of the
question, as `main`. The follow-up question (which class of N-functions) asks for a class
without a candidate and is not stated.

Reading choices:
* The dimension of the balls is not given; the statement is made on the real line, with
  B(0,h) = `Metric.ball 0 h` and B(0,delta) = `Metric.ball 0 delta` and Lebesgue measure.
* f^{-1} is a function `g` with g (f t) = t and f (g t) = t for all t >= 0; both map
  [0, infinity) to itself, f is convex and monotone there, g is concave and monotone there.
* rho^delta is written `ρ`: continuous, nonnegative, with integral 1 over B(0,delta).
* u is jointly measurable and bounded, so that every integral in the display exists.
-/

namespace OMA.S_mo_116167

open MeasureTheory Set

/-- The inequality of the question, on the real line, for all admissible `f`, `ρ`, `u`. -/
theorem main :
    ∀ (f g ρ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (h δ : ℝ), 0 < h → 0 < δ →
      (∀ t, 0 ≤ t → 0 ≤ f t) → MonotoneOn f (Ici 0) → ConvexOn ℝ (Ici 0) f →
      (∀ t, 0 ≤ t → 0 ≤ g t) → MonotoneOn g (Ici 0) → ConcaveOn ℝ (Ici 0) g →
      (∀ t, 0 ≤ t → g (f t) = t) → (∀ t, 0 ≤ t → f (g t) = t) →
      Continuous ρ → (∀ z, 0 ≤ ρ z) → ∫ z in Metric.ball (0 : ℝ) δ, ρ z = 1 →
      Measurable (Function.uncurry u) → (∃ C, ∀ x z, |u x z| ≤ C) →
      g (∫ x in Metric.ball (0 : ℝ) h, f (∫ z in Metric.ball (0 : ℝ) δ, |u x z| * ρ z)) ≤
        ∫ z in Metric.ball (0 : ℝ) δ, g (∫ x in Metric.ball (0 : ℝ) h, f |u x z|) * ρ z := by
  sorry

end OMA.S_mo_116167
