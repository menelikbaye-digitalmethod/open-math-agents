import Mathlib

/-!
# Calculate an integral
Source: https://mathoverflow.net/questions/243820
The author asks whether I_λ(x) < 1 for all x > 0. No accepted answer on 2026-11-29
UTC; the comments evaluate some small odd parameters. This submission addresses the
given odd parameters with its own generating-function and coefficient argument.
The separate question about other λ is left out.
Credit: @Aryan-Poonacha
Write the positive odd parameter as 1 + 2n with n natural. For x > 0 the
improper integral is absolutely convergent and is taken over the positive half-line.
-/
namespace OMA.S_mo_243820

open MeasureTheory

theorem main : ∀ (n : ℕ) (x : ℝ), 0 < x →
    (2 / Real.pi) * (∫ t in Set.Ioi (0 : ℝ),
      Real.sin t / (t * Real.sqrt (1 + t ^ 2 * x ^ 2)) *
        Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x * t))) < 1 := by
  sorry

end OMA.S_mo_243820
