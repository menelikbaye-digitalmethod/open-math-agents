import Mathlib

/-!
# An elementary integral with a principal logarithm

Source: https://arxiv.org/abs/1905.02045 (S. Bettin, S. Drappeau, Modularity and value
distribution of quantum invariants of hyperbolic knots, Lemma 2 (label lem:B-integral), second claim)

> Moreover, for all $\omega\in\C\minus(−\infty, 1]$, we have
> $$ \int_0^\infty \frac{dt}{\omega e^{2\pi t}−1} = \frac{−1}{2\pi}\log(1−\omega^{−1}) $$
> with $\log$ being the principal determination.

What is stated: exactly the second claim of Lemma 2, for every complex ω outside the real
half-line (−∞, 1]. The first claim of Lemma 2 (the integral of Im((−it)^ℓ / (e[v]e^{2πt} − 1))
in terms of periodic Bernoulli polynomials) is not stated here.

Conventions: ω ∈ ℂ ∖ (−∞, 1] is written as `∀ x : ℝ, x ≤ 1 → ω ≠ x`; e^{2πt} is
`Real.exp (2 * Real.pi * t)` coerced to ℂ; the integral over (0, ∞) is the Bochner integral over
`Set.Ioi 0` (for such ω the integrand is continuous and O(e^{−2πt}), so the integral converges
absolutely and this is the usual integral); the principal determination of log is `Complex.log`
(imaginary part in (−π, π]).
-/

namespace OMA.S_arxiv_1905_02045

theorem main : ∀ ω : ℂ, (∀ x : ℝ, x ≤ 1 → ω ≠ (x : ℂ)) →
    ∫ t in Set.Ioi (0 : ℝ), 1 / (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1) =
      -1 / (2 * (Real.pi : ℂ)) * Complex.log (1 - ω⁻¹) := by
  sorry

end OMA.S_arxiv_1905_02045
