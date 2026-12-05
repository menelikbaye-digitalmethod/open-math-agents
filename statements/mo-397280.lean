import Mathlib

/-! # Uniform radial bounds for the proposed chaotic map
For any sequence of angle lifts, the radial coordinate satisfies explicit
geometric upper and lower bounds approaching the interval [1/75,101/75].
In particular the interval is forward invariant and attracts every orbit in
its radial coordinate. This does not prove chaotic behavior.
Source: https://mathoverflow.net/questions/397280
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_397280

theorem main : ∀ (θ x : ℕ → ℝ),
  (∀ n, x (n+1) = x n / 4 + Real.sin (Real.pi * (θ n + x n / 2))^2 + 1/100) →
  ∀ n, (1/75 : ℝ) + (1/4 : ℝ)^n * (x 0 - 1/75) ≤ x n ∧
    x n ≤ (101/75 : ℝ) + (1/4 : ℝ)^n * (x 0 - 101/75) := by sorry

end OMA.S_mo_397280