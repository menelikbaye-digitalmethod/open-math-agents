import Mathlib

/-!
# Real quadratic rational maps with real critical points have negative Schwarzian derivative

Source: https://arxiv.org/abs/1901.03458, Lemma 2.5 (Khashayar Filom, "Monotonicity of entropy
for real quadratic rational maps")

Lemma 2.5 of the paper says that the Schwarzian derivative
S f = f''' / f' - (3/2) (f'' / f')^2 of a real quadratic rational map f with real critical points
is negative. This auxiliary lemma is what is formalized here, not the paper's main theorems on
monotonicity of entropy.

Modelling notes.

* A real rational map of degree at most two is f(x) = (a x^2 + b x + c) / (d x^2 + e x + g) with
  real coefficients. It has degree exactly two when numerator and denominator have no common root
  on the Riemann sphere (the point at infinity included), that is, when their resultant
  (a g - c d)^2 - (a e - b d) (b g - c e) is nonzero.
* The critical points of f on the Riemann sphere are the zeros [x : y] of the binary quadratic
  form W(x, y) = (a e - b d) x^2 + 2 (a g - c d) x y + (b g - c e) y^2, the homogenised
  Wronskian P' Q - P Q'. A map of degree two has exactly two critical points, so the hypothesis
  that the critical points are real says that W vanishes at two distinct points [p : q], [r : s] of
  the real projective line. This allows a critical point at infinity (q = 0 or s = 0), as for the
  paper's normal form x^2 + c.
* The Schwarzian derivative is taken in the affine coordinate, with the derivatives given by
  `deriv`. The conclusion is asserted at every real x that is neither a pole of f nor a critical
  point of f, which are the points where the expression is meaningful.
-/

namespace OMA.S_arxiv_1901_03458

/-- The Schwarzian derivative `f''' / f' - (3/2) (f'' / f')^2` of a real function. -/
noncomputable def schwarzian (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv (deriv f)) x / deriv f x - 3 / 2 * (deriv (deriv f) x / deriv f x) ^ 2

/-- The rational map `x ↦ (a x^2 + b x + c) / (d x^2 + e x + g)`. -/
noncomputable def ratMap (a b c d e g : ℝ) (x : ℝ) : ℝ :=
  (a * x ^ 2 + b * x + c) / (d * x ^ 2 + e * x + g)

/-- The homogenised Wronskian of numerator and denominator of `ratMap a b c d e g`; its zeros
`[x : y]` on the projective line are the critical points of the map. -/
def critForm (a b c d e g : ℝ) (x y : ℝ) : ℝ :=
  (a * e - b * d) * x ^ 2 + 2 * (a * g - c * d) * x * y + (b * g - c * e) * y ^ 2

theorem main : ∀ a b c d e g : ℝ,
    (a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e) ≠ 0 →
    (∃ p q r s : ℝ, p * s - q * r ≠ 0 ∧
      critForm a b c d e g p q = 0 ∧ critForm a b c d e g r s = 0) →
    ∀ x : ℝ, d * x ^ 2 + e * x + g ≠ 0 → deriv (ratMap a b c d e g) x ≠ 0 →
      schwarzian (ratMap a b c d e g) x < 0 := by
  sorry

end OMA.S_arxiv_1901_03458
