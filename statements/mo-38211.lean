import Mathlib

namespace OMA.S_mo_38211

def IsSumTwoSquares (n : ℕ) : Prop :=
  ∃ a b : ℕ, n = a ^ 2 + b ^ 2

theorem main :
    { n : ℕ | IsSumTwoSquares n ∧
            IsSumTwoSquares (n + 1) ∧
            IsSumTwoSquares (n + 2) }.Infinite := by
  sorry

end OMA.S_mo_38211
