import Mathlib

open Finset Set

namespace OMA.S_mo_344658

noncomputable def entropyValue {ι : Type} [Fintype ι]
    (ε : ℝ) (y p : ι → ℝ) : ℝ :=
  ∑ i, (p i * y i - ε * (p i * Real.log (p i)))

noncomputable def entropyConjugate {ι : Type} [Fintype ι] (ε : ℝ) (y : ι → ℝ) : ℝ :=
  sSup (entropyValue ε y '' stdSimplex ℝ ι)

/-- Negative entropy on the simplex gives a smooth conjugate in every finite
dimension, with explicit log-sum-exp formula and positive smoothing scale. -/
theorem main : ∀ (ι : Type) [Fintype ι] [Nonempty ι] (ε : ℝ), 0 < ε →
    (∀ y : ι → ℝ, entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε))) ∧
      ContDiff ℝ ⊤ (entropyConjugate (ι := ι) ε) := by
  sorry

end OMA.S_mo_344658
