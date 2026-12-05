import Mathlib

/-!
# Compositeness from repeated representations by quadratic forms

Source: https://mathoverflow.net/questions/321766
Credit: @marcusbuffett

The question asks for compositeness criteria like the one using two essentially
different representations as sums of two squares, with a broader range of
applications. For each coefficient m > 1, two different nonnegative
representations by a² + m b² certify nonprimality. Adding these tests to the
two-square test strictly extends its coverage, as shown by 18.
-/

namespace OMA.S_mo_321766

def RepeatedWeightedSquares (N : ℕ) : Prop :=
  ∃ m a b c d : ℕ, 1 < m ∧ a ^ 2 + m * b ^ 2 = N ∧
    c ^ 2 + m * d ^ 2 = N ∧ (a ≠ c ∨ b ≠ d)

def RepeatedTwoSquares (N : ℕ) : Prop :=
  ∃ a b c d : ℕ, a ^ 2 + b ^ 2 = N ∧ c ^ 2 + d ^ 2 = N ∧
    ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))

theorem main : (∀ N : ℕ, RepeatedWeightedSquares N → 1 < N ∧ ¬ N.Prime) ∧
    (RepeatedWeightedSquares 18 ∧ ¬ RepeatedTwoSquares 18) := by sorry

end OMA.S_mo_321766
