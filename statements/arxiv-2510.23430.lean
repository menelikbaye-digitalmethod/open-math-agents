import Mathlib

/-!
# Taylor expansion of the factor (1 − x(z−1)) / (1 − y(z−1)) on the closed unit disk

Source: https://arxiv.org/abs/2510.23430 (Vadim Gorin, Sergei Korotkikh, On the Martin boundary for
discrete TASEP, Section 3.2 (Coherent systems M^Φ_n), first display of the proof of Proposition
topologicalprop)

> From now on we fix p ∈ [0,1). […]
> First note that for x ∈ [−1, p/(1−p)], y ≥ 0, y ≥ x and z ∈ 𝔻̄ we have
> (1−x(z−1))/(1−y(z−1)) = (1+x)/(1+y) + ∑_{n≥1} (y−x)y^{n−1}/(1+y)^{n+1} z^n,
> where all the coefficients (y−x)y^{n−1}/(1+y)^{n+1} are non-negative.

What is stated: exactly this claim: for p ∈ [0,1), real x, y with −1 ≤ x ≤ p/(1−p), y ≥ 0,
y ≥ x, and every complex z with |z| ≤ 1, the series ∑_{n≥1} (y−x)y^{n−1}/(1+y)^{n+1} z^n converges
to (1−x(z−1))/(1−y(z−1)) − (1+x)/(1+y), and all its coefficients are non-negative.

Conventions: 𝔻̄ = {z ∈ ℂ : ‖z‖ ≤ 1}. The sum over n ≥ 1 is reindexed by m = n − 1 ∈ ℕ, so the
m-th term is (y−x) y^m / (1+y)^(m+2) · z^(m+1); convergence of the series to the value is
`HasSum` in ℂ. The coefficients are real numbers, cast to ℂ. The denominator 1 − y(z−1) is
nonzero on 𝔻̄ (its real part is at least 1), so the division is the honest one.
-/

namespace OMA.S_arxiv_2510_23430

/-- The coefficient of z^(m+1): (y−x) y^m / (1+y)^(m+2), i.e. the paper's coefficient of z^n
for n = m + 1. -/
noncomputable def coeff (x y : ℝ) (m : ℕ) : ℝ := (y - x) * y ^ m / (1 + y) ^ (m + 2)

theorem main :
    ∀ p x y : ℝ, 0 ≤ p → p < 1 → -1 ≤ x → x ≤ p / (1 - p) → 0 ≤ y → x ≤ y →
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        HasSum (fun m : ℕ => (coeff x y m : ℂ) * z ^ (m + 1))
          ((1 - x * (z - 1)) / (1 - y * (z - 1)) - (1 + x) / (1 + y))) ∧
      (∀ m : ℕ, 0 ≤ coeff x y m) := by
  sorry

end OMA.S_arxiv_2510_23430
