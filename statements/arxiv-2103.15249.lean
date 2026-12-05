import Mathlib

/-!
# Two-sided bound on the second moment of (π/2 − θ)/(2π) under the spherical angle density

Source: https://arxiv.org/abs/2103.15249 (Suqi Liu, Miklós Z. Rácz, Phase transition in noisy
high-dimensional random geometric graphs, proof of Lemma 4.5 (label le:tau1/2_var), the display
labelled eq:eta_bounds)

> \frac{1}{4\pi^2}\cdot\frac{1}{d}
> \le \E\biggl[\biggl(\frac{\pi/2-\theta(\x_1,\x_2)}{2\pi}\biggr)^2\biggr]
> \le \frac{1}{16}\cdot\frac{1}{d}.

Here θ(x₁, x₂) is the angle between two independent uniform random points of the sphere
S^{d−1} ⊆ ℝ^d. By Proposition 4.2 of the paper this angle has density
h(θ) = sin^{d−2}(θ) / ζ on [0, π], with ζ = ∫₀^π sin^{d−2}(θ) dθ, and the paper evaluates the
expectation as ∫₀^π ((π/2 − θ)/(2π))² h(θ) dθ before bounding it.

What is stated: the inequality eq:eta_bounds in this integral form, for every dimension d ≥ 2:
1/(4π² d) ≤ (1/ζ) ∫₀^π ((π/2 − θ)/(2π))² sin^{d−2}(θ) dθ ≤ 1/(16 d). The identification of the
expectation with the integral (Proposition 4.2, about uniform points on the sphere) is not part
of the statement.

Conventions: `∫ θ in (0)..π, f θ` is the interval integral; the exponent d − 2 is natural number
subtraction, exact since d ≥ 2; d ≥ 2 is the range in which S^{d−1} has a nondegenerate angle
density.
-/

namespace OMA.S_arxiv_2103_15249

open Real

theorem main :
    ∀ d : ℕ, 2 ≤ d →
      1 / (4 * π ^ 2 * d) ≤
          (1 / ∫ θ in (0)..π, sin θ ^ (d - 2)) *
            ∫ θ in (0)..π, ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ (d - 2) ∧
        (1 / ∫ θ in (0)..π, sin θ ^ (d - 2)) *
            ∫ θ in (0)..π, ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ (d - 2) ≤
          1 / (16 * d) := by
  sorry

end OMA.S_arxiv_2103_15249
