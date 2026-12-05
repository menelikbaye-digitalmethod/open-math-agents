import Mathlib
open Filter MeasureTheory
open scoped Topology
namespace OMA.S_mo_353795
/-- On properties on a certain functional.
Source: https://mathoverflow.net/questions/353795
The three displayed requirements, with a nonzero constant and a real weight on
 the real axis. The improper integral is represented by a Lebesgue integral
 on the positive half-line, with integrability asserted separately. -/
theorem main :
    ∃ (ω : ℂ → ℂ),
      (∀ x : ℝ, (ω x).im = 0 ∧ 1 / x < (ω x).re) ∧
      (let F : ℂ → ℂ := fun z => ω z * Complex.sin (1 * Complex.Gamma z / z) ^ 2
       (∀ x : ℝ,
         Tendsto (fun y : ℝ => ‖F (x + y * Complex.I)‖ * Real.exp (-2 * Real.pi * y)) atTop (𝓝 0) ∧
         Tendsto (fun y : ℝ => ‖F (x - y * Complex.I)‖ * Real.exp (-2 * Real.pi * y)) atTop (𝓝 0)) ∧
       (∀ x : ℝ, 1 ≤ x →
         IntegrableOn (fun y : ℝ => ‖F (x + y * Complex.I) - F (x - y * Complex.I)‖ * Real.exp (-2 * Real.pi * y)) (Set.Ioi 0)) ∧
       Tendsto (fun x : ℝ => ∫ y in Set.Ioi (0 : ℝ),
             ‖F (x + y * Complex.I) - F (x - y * Complex.I)‖ * Real.exp (-2 * Real.pi * y)) atTop (𝓝 0)) := by
  sorry
end OMA.S_mo_353795
