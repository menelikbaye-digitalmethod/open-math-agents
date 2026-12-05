import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

open scoped BigOperators ENNReal
open MeasureTheory

namespace OMA.S_mo_184542

/-- Entropy loss from the uniform law, measured in nats. -/
noncomputable def entropyDeficit {n : ℕ} (p : Fin (n + 1) → ℝ) : ℝ :=
  Real.log (n + 1 : ℝ) + ∑ i, p i * Real.log (p i)

/-- The purity excess over the uniform law, multiplied by the dimension. -/
noncomputable def purityDeficit {n : ℕ} (p : Fin (n + 1) → ℝ) : ℝ :=
  (n + 1 : ℝ) * (∑ i, (p i)^2) - 1

/-- The finite-temperature weight using the expectation of the energy as the classical energy. -/
noncomputable def gibbsWeight {Ω : Type*} (E : Ω → ℝ) (β : ℝ) (x : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * E x))

/-- Normalize the pure-state Gibbs weight relative to the given reference probability measure. -/
noncomputable def gibbsTilt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : Ω → ℝ) (β : ℝ) : Measure Ω :=
  μ.withDensity fun x => (∫⁻ y, gibbsWeight E β y ∂μ)⁻¹ * gibbsWeight E β x

/--
Entropy loss from the maximally mixed state is bounded by the scaled purity excess.
The finite-temperature expectation-energy tilt of a reference probability measure
with energy in [0,1] preserves an explicit entropy tail bound.
The ordinary Gibbs state with energies 0 and 1 has a strict entropy gap at positive
inverse temperature. These estimates apply to the literal tilted Haar ensemble
in MathOverflow 184542.
-/
theorem main :
    (∀ (n : ℕ) (p : Fin (n + 1) → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      0 ≤ entropyDeficit p ∧ entropyDeficit p ≤ purityDeficit p) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (p : Ω → Fin (n + 1) → ℝ) (E : Ω → ℝ) (β : ℝ),
      (∀ i, Measurable (fun x => p x i)) →
      (∀ x i, 0 ≤ p x i) → (∀ x, (∑ i, p x i) = 1) →
      Measurable E → (∀ x, 0 ≤ E x) → (∀ x, E x ≤ 1) → 0 ≤ β →
      gibbsTilt μ E β Set.univ = 1 ∧
      ∀ t : ℝ≥0∞,
        t * gibbsTilt μ E β {x | t ≤ ENNReal.ofReal (entropyDeficit (p x))} ≤
          ENNReal.ofReal (Real.exp β) *
            ∫⁻ x, ENNReal.ofReal (purityDeficit (p x)) ∂μ) ∧
    ∀ β : ℝ, 0 < β → Real.binEntropy (1 / (1 + Real.exp β)) < Real.log 2 := by
  sorry

end OMA.S_mo_184542
