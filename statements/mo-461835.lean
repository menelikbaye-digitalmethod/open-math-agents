import Mathlib

namespace OMA.S_mo_461835

noncomputable def flow (a : ℝ) (p : ℝ × ℝ) : ℝ := Real.exp (a * p.1) * p.2

/-- Source: https://mathoverflow.net/questions/461835
For the autonomous linear ODE y' = a y, the explicit solution is smooth
jointly in time and initial value, takes the specified initial value, and
satisfies the ODE. The general C^{k,alpha} regularity question is not proved. -/
theorem main : ∀ (a : ℝ),
    ContDiff ℝ ⊤ (flow a) ∧
    (∀ y₀, flow a (0, y₀) = y₀) ∧
    (∀ t y₀, HasDerivAt (fun s => flow a (s, y₀)) (a * flow a (t, y₀)) t) := by
  sorry

end OMA.S_mo_461835
