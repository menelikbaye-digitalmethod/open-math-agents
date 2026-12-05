import Mathlib
/-! # Worst-case error and Cramer-Rao Lower Bound - is there any mathematical relation between them?
https://mathoverflow.net/questions/111562

Non-determination even for identifiable unbiased scalar measurements: on the same parameter interval, with f the identity and error budget 2, regular laws on outcomes -1,0,1 give a continuum of distinct inverse Fisher informations at zero. -/
namespace OMA.S_mo_111562

def Θ := Set.Ioo (-(1/4):ℝ) (1/4)
def y (i : Fin 3) : ℝ := ![-1,0,1] i

theorem main : sSup ((fun t : ℝ => ‖t - 0‖) '' {t ∈ Θ | |t - 0| ≤ 2}) = 1/4 ∧
  ∀ a ∈ Set.Ioo (1/4:ℝ) 1, ∃ p : ℝ → Fin 3 → ℝ,
    (∀ θ ∈ Θ, (∀ i, 0 < p θ i ∧ |y i - θ| ≤ 2 ∧ DifferentiableAt ℝ (fun t => p t i) θ) ∧
      (∑ i, p θ i) = 1 ∧ (∑ i, y i * p θ i) = θ) ∧
    (∑ i, (deriv (fun t => p t i) 0)^2 / p 0 i)⁻¹ = a := by sorry
end OMA.S_mo_111562
