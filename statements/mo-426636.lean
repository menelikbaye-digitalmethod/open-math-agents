import Mathlib

/-!
# Limit of the sharp fractional Sobolev constants

Source: https://mathoverflow.net/questions/426636
Credit: @CBaquero

All integrals use Lebesgue measure on Euclidean space. The fractional energy
uses ordered pairs and includes the factor `1 - s` from the question.
-/

namespace OMA.S_mo_426636

open Filter MeasureTheory
open scoped Topology ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def critical (n : ℕ) (p s : ℝ) : ℝ :=
  n * p / (n - s * p)

/-- The `p`-th power of the critical Lebesgue norm. -/
noncomputable def normPower {n : ℕ} (p q : ℝ) (f : Space n → ℝ) : ℝ :=
  (∫ x, |f x| ^ q) ^ (p / q)

noncomputable def fractionalEnergy {n : ℕ} (p s : ℝ) (f : Space n → ℝ) : ℝ :=
  (1 - s) * ∫ x, ∫ y, |f x - f y| ^ p / ‖x - y‖ ^ ((n : ℝ) + s * p)

noncomputable def gradientEnergy {n : ℕ} (p : ℝ) (f : Space n → ℝ) : ℝ :=
  ∫ x, ‖fderiv ℝ f x‖ ^ p

/-- The least admissible constant on smooth compactly supported test functions. -/
noncomputable def sharp (n : ℕ) (p q : ℝ) (energy : (Space n → ℝ) → ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    normPower p q f ≤ C * energy f}

/-- The BBM coefficient for the unweighted double integral, equal to
`(1/p) ∫_{S^{n-1}} |ω₁|^p dω` with ordinary surface measure. -/
noncomputable def bbmFactor (n : ℕ) (p : ℝ) : ℝ :=
  2 * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma ((p + 1) / 2) /
    (p * Real.Gamma (((n : ℝ) + p) / 2))

theorem main : ∀ (n : ℕ) (p : ℝ), 1 < p → p < n →
    Tendsto (fun s : ℝ => sharp n p (critical n p s) (fractionalEnergy p s))
      (𝓝[<] (1 : ℝ)) (𝓝 (sharp n p (critical n p 1) (gradientEnergy p) / bbmFactor n p)) := by
  sorry

end OMA.S_mo_426636

