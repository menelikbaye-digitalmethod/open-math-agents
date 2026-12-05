import Mathlib
/-! # Lebesgue vs Riemann numerically
Source: https://mathoverflow.net/questions/498811

An analytic oscillatory family gives an advantage for value binning when occupation
masses are available: one bin [0,1) is exact, whereas the N-point left time rule
has error 1/4 for every positive N. This is a quadrature comparison, not a claim
that computing occupation masses from arbitrary black-box samples is free.
-/
namespace OMA.S_mo_498811
open MeasureTheory Set
noncomputable def wave (N : ℕ) (t : ℝ) : ℝ :=
  1 / 2 + Real.cos ((2 * Real.pi * N) * t) / 4
noncomputable def occupation (N : ℕ) : Measure ℝ :=
  Measure.map (wave N) (volume.restrict (Ioc (0 : ℝ) 1))
noncomputable def valueRule (N : ℕ) : ℝ :=
  (1 / 2) * (occupation N (Ico 0 1)).toReal
noncomputable def timeRule (N : ℕ) : ℝ :=
  (∑ k ∈ Finset.range N, wave N ((k : ℝ) / N)) / N
theorem main : ∀ N : ℕ, 0 < N →
    Continuous (wave N) ∧
    (∀ t : ℝ, wave N t ∈ Ico (0 : ℝ) 1) ∧
    occupation N (Ico 0 1) = 1 ∧
    (∫ t in (0 : ℝ)..1, wave N t) = 1 / 2 ∧
    (∫ x, x ∂occupation N) = 1 / 2 ∧
    valueRule N = 1 / 2 ∧ timeRule N = 3 / 4 ∧
    |valueRule N - (∫ t in (0 : ℝ)..1, wave N t)| = 0 ∧
    |timeRule N - (∫ t in (0 : ℝ)..1, wave N t)| = 1 / 4 := by sorry
end OMA.S_mo_498811
