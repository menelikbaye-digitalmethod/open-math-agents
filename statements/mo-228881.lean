import Mathlib

namespace OMA.S_mo_228881

noncomputable def Φ (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

noncomputable def s (α t : ℝ) : ℝ :=
  Φ (t / α)

theorem main :
    (∀ t : ℝ, t ≠ 0 →
      Filter.Tendsto (fun α : ℝ => s α t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (if 0 < t then (1 : ℝ) else 0))) ∧
    (∀ (x : ℝ) {α : ℝ}, 0 < α →
      (∫ t : ℝ, s α (t - x) * Real.exp (-(t ^ 2) / 2))
        = Real.sqrt (2 * Real.pi) *
          Φ (-x / Real.sqrt (α ^ 2 + 1))) := by
  sorry

end OMA.S_mo_228881
