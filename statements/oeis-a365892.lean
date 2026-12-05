import Mathlib

/-!
# OEIS A365892: a(n) is the index of the n-th term of A365876 that includes at least one equation with at least one integer solution.

Source: https://oeis.org/A365892
Credit: @YevhenDiachenko0

A365876(m) counts the quadratic equations u*x^2 + v*x + w = 0 with integer coefficients, u nonzero,
gcd(u, v, w) = 1, |u| + |v| + |w| = m, a nonempty real solution set, and sum of the two solutions
equal to their product (a double solution counts as two equal solutions). A365892 lists, in
increasing order with offset 1, the indices m for which at least one such equation has an integer
solution; `Admissible m` says exactly this, the two real solutions x1, x2 being given by the
factorization u*t^2 + v*t + w = u*(t - x1)*(t - x2). The entry says the formulas of its formula
section were conjectures checked for 2 <= n <= 300 (now marked as proved there). We state the closed
form a(n) = ((n + 1)^2 - (-1)^n*(n - 1))/2 for n >= 2 together with a(1) = 1. Conventions:
`Nat.nth` is 0-indexed, so a(n) = Nat.nth Admissible (n - 1); the closed form is computed in the
integers, where the division by 2 is exact.
-/

namespace OMA.S_oeis_a365892

/-- `Admissible m`: among the quadratic equations `u*x^2 + v*x + w = 0` counted by A365876(m)
(integer coefficients, `u ≠ 0`, `gcd(u, v, w) = 1`, `|u| + |v| + |w| = m`, real solutions
`x₁, x₂` counted with multiplicity whose sum equals their product) at least one has an
integer solution. -/
def Admissible (m : ℕ) : Prop :=
  ∃ u v w : ℤ, u ≠ 0 ∧ Int.gcd (Int.gcd u v) w = 1 ∧ |u| + |v| + |w| = (m : ℤ) ∧
    ∃ x₁ x₂ : ℝ, (∀ t : ℝ, (u : ℝ) * t ^ 2 + (v : ℝ) * t + (w : ℝ) = (u : ℝ) * (t - x₁) * (t - x₂)) ∧
      x₁ + x₂ = x₁ * x₂ ∧ ∃ z : ℤ, x₁ = (z : ℝ) ∨ x₂ = (z : ℝ)

/-- A365892 (offset 1): `a n` is the `n`-th positive integer `m` with `Admissible m`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth Admissible (n - 1)

theorem main : a 1 = 1 ∧
    ∀ n : ℕ, 2 ≤ n → (a n : ℤ) = (((n : ℤ) + 1) ^ 2 - (-1) ^ n * ((n : ℤ) - 1)) / 2 := by
  sorry

end OMA.S_oeis_a365892
