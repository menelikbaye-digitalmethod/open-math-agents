import Mathlib

namespace OMA.S_mo_421032

open MeasureTheory
open scoped ENNReal

noncomputable def zipfMass (s : ℝ) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then 0 else ENNReal.ofReal
    ((k : ℝ) ^ (-s) / ∑' j : ℕ, ((j : ℝ) + 1) ^ (-s))

theorem main : ∃ (s : ℝ) (f : ℝ → ℝ≥0∞), 1 < s ∧
    AEMeasurable f (volume.restrict (Set.Ici 0)) ∧
    (∫⁻ l in Set.Ici 0, f l) = 1 ∧
    ∀ k : ℕ, (∫⁻ l in Set.Ici 0,
      ENNReal.ofReal (Real.exp (-l) * l ^ k / k.factorial) * f l) = zipfMass s k := by
  sorry

end OMA.S_mo_421032
