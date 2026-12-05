import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Analytic continuation of the logarithmic multiplicative partition series

[MO 123571, Q1](https://mathoverflow.net/questions/123571).
We formalize local continuation through a nonzero point of the imaginary axis,
the positive alternative to that axis being a natural boundary.
-/

namespace OMA.S_mo_123571

/-- The series for the analytic logarithm of the multiplicative partition Euler
product, initially obtained on `Re(s) > 1`. Away from positive real poles,
this same zeta series gives its branch on the right half-plane. -/
noncomputable def logPartition (s : ℂ) : ℂ :=
  ∑' n : ℕ, (riemannZeta ((n + 1 : ℂ) * s) - 1) / (n + 1 : ℂ)

/-- Local analytic continuation through some point of the imaginary axis
other than the origin. The radius restriction keeps the disk away from
every positive real pole `1/n`. -/
theorem main :
∃ z : ℂ, z.re = 0 ∧ z.im ≠ 0 ∧
      ∃ r : ℝ, 0 < r ∧ r < |z.im| ∧ ∃ F : ℂ → ℂ,
        AnalyticOnNhd ℂ F (Metric.ball z r) ∧
        ∀ s ∈ Metric.ball z r, 0 < s.re → F s = logPartition s := by
  sorry

end OMA.S_mo_123571
