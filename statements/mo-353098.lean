import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter
open scoped Topology

namespace OMA.S_mo_353098

/-- Consecutive admissible degrees for the odd-degree secant slope. -/
def degree (k : ℕ) : ℕ := 2 * k + 3

/-- Away from 1, this is the geometric-sum polynomial of degree one less than `degree k`. -/
noncomputable def secant (k : ℕ) (x : ℝ) : ℝ := (x ^ degree k - 1) / (x - 1)

/-- The equation for the absolute value of the negative root. -/
noncomputable def rootEquation (k : ℕ) (u : ℝ) : ℝ :=
  u ^ (degree k - 1) * ((degree k : ℝ) + ((degree k : ℝ) - 1) * u)

/-- The negative derivative root admits a logarithmic first correction,
and its corresponding value on the power graph is asymptotic to `-1/(2*n)`. -/
theorem main :
    (∀ k (x : ℝ), x < 0 → (deriv (secant k) x = 0 ↔ rootEquation k (-x) = 1)) ∧
    ∃ u : ℕ → ℝ,
      (∀ k, 0 < u k ∧ u k < 1 ∧ rootEquation k (u k) = 1 ∧
        ∀ v, 0 < v → rootEquation k v = 1 → v = u k) ∧
      Tendsto (fun k => (degree k : ℝ) * (1 - u k) - Real.log (2 * (degree k : ℝ)))
        atTop (𝓝 0) ∧
      Tendsto (fun k => (degree k : ℝ) * (-u k) ^ degree k) atTop (𝓝 (-1 / 2)) := by
  sorry

end OMA.S_mo_353098
