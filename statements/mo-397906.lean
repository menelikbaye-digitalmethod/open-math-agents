import Mathlib

namespace OMA.S_mo_397906

/-- MathOverflow 397906, "Are stable images closed?"
https://mathoverflow.net/questions/397906

If `X` is a Banach space and `T : X → X` is a continuous linear operator with `TⁿX = Tⁿ⁺¹X` for
some `n ≥ 1`, does it follow that `TⁿX` is a closed subspace? We state the asked implication
(over `ℝ`). -/
theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : X →L[ℝ] X) (n : ℕ), 1 ≤ n → Set.range ⇑(T ^ n) = Set.range ⇑(T ^ (n + 1)) →
    IsClosed (Set.range ⇑(T ^ n)) := by
  sorry

end OMA.S_mo_397906
