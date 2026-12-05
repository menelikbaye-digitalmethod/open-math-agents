import Mathlib
/-! # Uniqueness for measure valued ode
https://mathoverflow.net/questions/370790 -/
namespace OMA.S_mo_370790
open MeasureTheory Set
noncomputable def moment (μ : Measure ℕ) (p : ℕ) : ℝ := ∫ k, (k : ℝ)^p ∂μ
/-- No uniform TV estimate for either moment, even with unit-bounded mass and moments. TV is expressed via its setwise supremum on equal-mass measures. -/
theorem main : ∀ C : ℝ, 0 ≤ C → ∃ (μ ν : Measure ℕ) (d : ℝ),
  IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧ μ univ = ν univ ∧ μ univ ≤ 1 ∧
  (∀ ρ ∈ ({μ,ν} : Set (Measure ℕ)), 0 < moment ρ 1 ∧ moment ρ 1 ≤ 1 ∧ moment ρ 2 ≤ 1 ∧ Integrable (fun k : ℕ => (k : ℝ)^2) ρ) ∧
  (∀ s : Set ℕ, |μ.real s - ν.real s| ≤ d) ∧
  C*d < |moment μ 1 - moment ν 1| ∧ C*d < |moment μ 2 - moment ν 2| := by sorry
end OMA.S_mo_370790
