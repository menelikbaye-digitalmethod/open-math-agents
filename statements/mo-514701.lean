import Mathlib

/-!
# Product volume of the unit cube is incompatible with square summability

Source: https://mathoverflow.net/questions/514701

If the unit cube is intersected with ℓ², the proposed product-volume
rule would still assign total mass one and mass one half to each
cylinder cut at one half. These assignments cannot arise from a
countably additive measure. In particular, the proposed box volumes
cannot supply an infinite-dimensional Lebesgue integral on ℓ².
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_514701

abbrev UnitCube := {x : ℕ → ℝ // Summable (fun i => (x i) ^ 2) ∧
  ∀ i, x i ∈ Icc (0 : ℝ) 1}

theorem main : ¬ ∃ μ : Measure UnitCube, IsProbabilityMeasure μ ∧
    ∀ n : ℕ, μ {x | (1 / 2 : ℝ) ≤ x.val n} = (1 / 2 : ℝ≥0∞) := by
  sorry

end OMA.S_mo_514701
