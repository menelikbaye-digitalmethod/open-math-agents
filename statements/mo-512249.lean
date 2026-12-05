import Mathlib

namespace OMA.S_mo_512249

open MeasureTheory

/-- MathOverflow 512249 (https://mathoverflow.net/questions/512249/).
Every positive-area compact subset of the plane contains a
bi-Lipschitz image of the product of two positive-measure real sets.
Inner regularity allows compact factors. The product metric and the
Euclidean metric are bi-Lipschitz equivalent. -/
theorem main :
    ∀ K : Set (ℝ × ℝ), IsCompact K → 0 < volume K →
      ∃ A B : Set ℝ, IsCompact A ∧ IsCompact B ∧ 0 < volume A ∧ 0 < volume B ∧
        ∃ (f : {x : ℝ × ℝ // x ∈ A ×ˢ B} → (ℝ × ℝ)) (L : NNReal),
          Set.range f ⊆ K ∧ LipschitzWith L f ∧ AntilipschitzWith L f := by
  sorry

end OMA.S_mo_512249
