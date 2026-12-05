import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_460853

universe u

abbrev Paths := C(unitInterval, ℝ)

local instance : MeasurableSpace Paths := borel Paths

def IsContinuousMartingale {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Paths) : Prop :=
  Measurable X ∧ ∃ F : Filtration unitInterval m,
    Martingale (fun t ω => X ω t) F P

/-- Squared quadratic Wasserstein distance, the infimum of the squared
transport cost over joint laws with the given marginals. -/
noncomputable def wassersteinSquared (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ π : {π : Measure (ℝ × ℝ) //
      π.map Prod.fst = μ ∧ π.map Prod.snd = ν},
    ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂π.val

/-- MathOverflow 460853. Realize the law of the original continuous
martingale and a process with the prescribed terminal law on one probability
space. The distance between paths is the uniform distance on the unit interval. -/
theorem main :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Paths),
      IsProbabilityMeasure P → IsContinuousMartingale P M →
      ∀ (ν : Measure ℝ) (ε : ℝ),
        IsProbabilityMeasure ν → 0 < ε → ε < 1 →
        let μ := P.map (fun ω => M ω 1)
        MemLp id 2 μ → MemLp id 2 ν →
        wassersteinSquared μ ν ≤ ENNReal.ofReal (ε ^ 2) →
        ∃ (Ω' : Type u) (m' : MeasurableSpace Ω'),
          letI : MeasurableSpace Ω' := m'
          ∃ (Q : Measure Ω') (X Y : Ω' → Paths),
            IsProbabilityMeasure Q ∧ IsContinuousMartingale Q X ∧
            IsContinuousMartingale Q Y ∧
            Q.map X = P.map M ∧ Q.map (fun ω => Y ω 1) = ν ∧
            (∫⁻ ω, ENNReal.ofReal (dist (X ω) (Y ω) ^ 2) ∂Q) ≤
              ENNReal.ofReal (8 * ε ^ 2) := by
  sorry

end OMA.S_mo_460853
