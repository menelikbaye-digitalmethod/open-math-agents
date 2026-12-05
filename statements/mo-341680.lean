import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.S_mo_341680

def gap (a b : ℕ) : ℕ := max (a - b) (b - a)

/-- Sample from the top down, using inclusive integer upper bounds.
The output is the maximum absolute difference over the sampled pairs. -/
noncomputable def maxGapLaw : ℕ → ℕ → ℕ → PMF ℕ
  | 0, _, _ => PMF.pure 0
  | n + 1, a, b =>
    (PMF.uniformOfFintype (Fin (a + 1) × Fin (b + 1))).bind fun ij =>
      (maxGapLaw n ij.1 ij.2).map (max (gap ij.1 ij.2))

noncomputable def gapCDF (n a b t : ℕ) : ℝ≥0∞ :=
  (maxGapLaw n a b).toMeasure (Set.Iic t)

noncomputable def extendedLog (r : ℕ) : EReal :=
  if r = 0 then ⊥ else (Real.log r : EReal)

/-- The recursion gives the exact maximum-gap CDF. For a nonempty sequence
its logarithm is the maximum of the coordinate log gaps, with log 0 = −∞.
The extended expectation is −∞. -/
theorem main :
    ∀ n a b t : ℕ,
      gapCDF 0 a b t = 1 ∧
      gapCDF (n + 1) a b t =
        ∑ ij : Fin (a + 1) × Fin (b + 1),
          (((a + 1 : ℕ) : ℝ≥0∞) * ((b + 1 : ℕ) : ℝ≥0∞))⁻¹ *
            (if gap ij.1 ij.2 ≤ t then gapCDF n ij.1 ij.2 t else 0) ∧
      (∀ z : ℝ,
        (maxGapLaw (n + 1) a b).toMeasure {r | extendedLog r ≤ (z : EReal)} =
          gapCDF (n + 1) a b ⌊Real.exp z⌋₊) ∧
      (let μ := (maxGapLaw (n + 1) a b).toMeasure
       let pos := ∫⁻ r, (extendedLog r).toENNReal ∂μ
       let neg := ∫⁻ r, (-extendedLog r).toENNReal ∂μ
       pos < ⊤ ∧ ((pos : EReal) - (neg : EReal)) = ⊥) := by
  sorry

end OMA.S_mo_341680
