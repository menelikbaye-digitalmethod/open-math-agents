import Mathlib

/-!
# OEIS A347009: largest m with e^(-m) > e - Sum_{k=0..n} 1/k!

Source: https://oeis.org/A347009
Credit: Sudharsan Rajendiran

A347009(n) (offset 0) is the largest integer `m` such that `e^(-m) > e - Sum_{k=0..n} 1/k!`.
Jon E. Schoenfield conjectured (Aug 11 2021) that for `n ≥ 4`,
`a(n) = floor((n + 3/2) log n - n - zeta'(0) + (1/12)/n + 1/n^2)`, where `zeta'(0)` is the derivative
of the Riemann zeta function at `0`.

Conventions: with `r = e - Sum_{k=0..n} 1/k! > 0`, the condition `e^(-m) > r` is `m < -log r`, so the
largest such integer is `⌈-log r⌉ - 1`, which we take as the definition of `a n`. `e` is
`Real.exp 1`, `log` is `Real.log`, and `zeta'(0)` is the real part of `deriv riemannZeta 0` (the
derivative of Mathlib's complex Riemann zeta function at `0`, which is real).
-/

namespace OMA.S_oeis_a347009

/-- A347009(n): the largest integer `m` with `e^(-m) > e - Sum_{k=0..n} 1/k!`. -/
noncomputable def a (n : ℕ) : ℤ :=
  ⌈-Real.log (Real.exp 1 - ∑ k ∈ Finset.range (n + 1), 1 / (k.factorial : ℝ))⌉ - 1

theorem main : ∀ n : ℕ, 4 ≤ n →
    a n = ⌊((n : ℝ) + 3 / 2) * Real.log n - n - (deriv riemannZeta 0).re +
      1 / (12 * (n : ℝ)) + 1 / (n : ℝ) ^ 2⌋ := by
  sorry

end OMA.S_oeis_a347009
