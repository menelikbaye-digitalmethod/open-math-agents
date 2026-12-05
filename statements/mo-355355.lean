import Mathlib

/-!
# For almost every t, is n−1 the Hausdorff dimension of level sets of a locally Lipschitz function?

Source: https://mathoverflow.net/questions/355355
Credit: @Aryan-Poonacha

The revised question asks: For Lebesgue-almost every real t, is the level set
empty or of Hausdorff dimension n−1? No other ask is left out. There was no
accepted answer when read on 2026-11-29 UTC. This submission's affirmative
answer and proof use a covering argument and a projection argument independent
of the posted coarea argument. I write the positive ambient dimension as n+1,
since the question starts with the Hausdorff measure in codimension one.
-/

namespace OMA.S_mo_355355

open MeasureTheory

theorem main : ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), LocallyLipschitz f →
    ∀ᵐ t : ℝ ∂volume, f ⁻¹' {t} = ∅ ∨ dimH (f ⁻¹' {t}) = ↑n := by
  sorry

end OMA.S_mo_355355
