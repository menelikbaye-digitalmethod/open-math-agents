import Mathlib

/-!
# Positivity in a Volterra equation with nonnegative forcing

If the kernel and the forcing values along a solution are nonnegative, the
integral term is nonnegative and x(t)≥x₀ for t≥0. In particular x remains
nonnegative when x₀≥0. The sign-changing forcing and asymptotic equilibrium
questions are not resolved.

Source: https://mathoverflow.net/questions/382398
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_382398

open scoped Interval

theorem main : ∀ (K : ℝ → ℝ → ℝ) (F x : ℝ → ℝ) (x₀ t : ℝ),
  0 ≤ t → (∀ s ∈ Set.Icc 0 t, 0 ≤ K t s) →
  (∀ s ∈ Set.Icc 0 t, 0 ≤ F (x s)) →
  x t = x₀ + ∫ s in (0:ℝ)..t, K t s * F (x s) → x₀ ≤ x t := by sorry

end OMA.S_mo_382398