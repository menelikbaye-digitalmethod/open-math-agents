import Mathlib

namespace OMA.S_mo_392738

/-- Do smooth cutoff functions analytically continue functions?
Source: https://mathoverflow.net/questions/392738
A smooth compactly supported scaled cutoff need not recover analytic continuation. -/
theorem main :
    ∃ (ψ : ℝ → ℝ) (G : ℝ → ℕ) (a : ℕ → ℂ) (U : Set ℂ) (f : ℂ → ℂ) (x : ℂ),
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      (∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1/2), ψ t = 1) ∧
      (∀ ε > 0, G ε = ⌊1 / ε⌋₊) ∧
      Filter.Tendsto G (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      IsOpen U ∧ IsConnected U ∧ (∀ z : ℂ, ‖z‖ < 1 → z ∈ U) ∧
      AnalyticOnNhd ℂ f U ∧
      (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => a n * z ^ n) (f z)) ∧
      x ∈ U ∧ 1 < ‖x‖ ∧
      ¬ Filter.Tendsto (fun ε : ℝ => ∑ n ∈ Finset.range (G ε + 1),
        (ψ (ε * (n : ℝ)) : ℂ) * a n * x ^ n)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x)) := by sorry

end OMA.S_mo_392738
