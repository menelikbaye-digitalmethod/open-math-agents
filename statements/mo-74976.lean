import Mathlib

/-!
# Acceleration via smoothing

Source: https://mathoverflow.net/questions/74976
Credit: @zarnab222-dev

The source sets f(t) = (sum over 1 <= n <= t of 1/n) - ln t for t >= 0 and F(t) = integral of
f(s) ds from 0 to t, and notes: F(t) = (sum over 1 <= n <= t of (t-n)/n) - t ln t + t.
Stated here exactly so for every real t >= 0, with the sum over n from 1 to the floor of t,
Real.log for ln (in Lean log 0 = 0, a single point that does not affect the integral), and the
integral taken as the interval integral over [0, t].
-/

namespace OMA.S_mo_74976

/-- f(t) = (sum over 1 <= n <= t of 1/n) - ln t. -/
noncomputable def f (t : ℝ) : ℝ := (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) / n) - Real.log t

/-- F(t) = integral of f over [0, t]. -/
noncomputable def F (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, f s

theorem main : ∀ t : ℝ, 0 ≤ t →
    F t = (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (t - n) / n) - t * Real.log t + t := by
  sorry

end OMA.S_mo_74976
