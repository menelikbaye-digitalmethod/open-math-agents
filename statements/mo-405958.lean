import Mathlib

/-!
# An inequality for a "generalised random energy model"

Source: https://mathoverflow.net/questions/405958
Credit: @avatarneil

Each site has an independent standard Gaussian energy for every spin. For a fixed
array of energies, a configuration has weight proportional to the exponential of
its energy times the inverse temperature. The question compares the expected
Gibbs energies for two successive alphabet sizes, at the same inverse temperature.
-/

namespace OMA.S_mo_405958

open MeasureTheory ProbabilityTheory

/-- Energy of the configuration `j` in the disorder array `z`. -/
noncomputable def energy {n k : ℕ} (z : Fin n → Fin k → ℝ) (j : Fin n → Fin k) : ℝ :=
  ∑ i, z i (j i)

/-- Mean energy under the finite Gibbs distribution, averaged over Gaussian disorder. -/
noncomputable def expectedEnergy (n k : ℕ) (β : ℝ) : ℝ :=
  ∫ z : Fin n → Fin k → ℝ,
    (∑ j : Fin n → Fin k, energy z j * Real.exp (β * energy z j)) /
      (∑ j : Fin n → Fin k, Real.exp (β * energy z j))
    ∂Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin k => gaussianReal 0 1))

/-- Adding one available spin per site increases the disorder-averaged Gibbs energy weakly. -/
theorem main :
    ∀ n k : ℕ, 1 ≤ n → 2 ≤ k → ∀ β : ℝ, 0 ≤ β →
      expectedEnergy n k β ≤ expectedEnergy n (k + 1) β := by
  sorry

end OMA.S_mo_405958

