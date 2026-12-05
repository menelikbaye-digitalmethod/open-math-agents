import Mathlib

/-!
# A question on M. Mignotte's Paper: Petho's Cubics

Source: https://mathoverflow.net/questions/66796
Credit: @zarnab222-dev

The source quotes the lemma used by Mignotte: let Lambda = u alpha + v beta + gamma with alpha, beta,
gamma nonzero reals, u, v integers, |u| <= A, and Q > 0. Suppose |theta1 - alpha/beta| < 1/(100 Q^2)
and |theta2 - gamma/beta| < 1/Q^2. Let p/q be a rational with 1 <= q <= Q and
|theta1 - p/q| < 1/q^2, and suppose q ||q theta2|| >= 1.01 A + 2; then |Lambda| >= |beta|/Q^2.
Stated here exactly so, with ||x|| the distance from x to the nearest integer, written
|x - round x|, p an integer and q a natural number.
-/

namespace OMA.S_mo_66796

theorem main : ∀ (α β γ θ₁ θ₂ A Q : ℝ) (u v p : ℤ) (q : ℕ),
    α ≠ 0 → β ≠ 0 → γ ≠ 0 → |(u : ℝ)| ≤ A → 0 < Q →
    |θ₁ - α / β| < 1 / (100 * Q ^ 2) → |θ₂ - γ / β| < 1 / Q ^ 2 →
    1 ≤ q → (q : ℝ) ≤ Q → |θ₁ - (p : ℝ) / q| < 1 / (q : ℝ) ^ 2 →
    (q : ℝ) * |(q : ℝ) * θ₂ - round ((q : ℝ) * θ₂)| ≥ 1.01 * A + 2 →
    |(u : ℝ) * α + (v : ℝ) * β + γ| ≥ |β| / Q ^ 2 := by
  sorry

end OMA.S_mo_66796
