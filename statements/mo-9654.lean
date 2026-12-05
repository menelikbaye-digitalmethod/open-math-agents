import Mathlib

/-!
# Writing `x^x` as a sum of `z` terms `y^y`

Is there a (huge) positive integer `M` such that for every `z > M` there are positive
integers `x, y₁, …, y_z` with `x^x = y₁^y₁ + y₂^y₂ + ⋯ + y_z^y_z`? The `yᵢ` are `≥ 1` and
need not be distinct.

Source: https://mathoverflow.net/questions/9654
Credit: @Ady

Formalization notes:
* The `z` numbers `y₁, …, y_z` are a function `y : Fin z → ℕ`, each value positive.
* `x` is a positive natural number.
-/

namespace OMA.S_mo_9654

/-- There is `M` such that for every `z > M`, `x^x` is a sum of `z` terms `yᵢ^yᵢ`
with `x` and all `yᵢ` positive integers. -/
theorem main : ∃ M : ℕ, ∀ z : ℕ, M < z →
    ∃ x : ℕ, 0 < x ∧ ∃ y : Fin z → ℕ, (∀ i, 0 < y i) ∧ x ^ x = ∑ i, y i ^ y i := by
  sorry

end OMA.S_mo_9654
