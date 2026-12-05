import Mathlib

/-!
# Counting the zeros of a quadratic form over a prime field

Source: https://mathoverflow.net/questions/36260
Credit: @marcusbuffett

For a quadratic form in `n + m` variables over the prime field, the number
of roots is given by its complete additive character sums. The formula
works in every characteristic, including characteristic two.
-/

namespace OMA.S_mo_36260

open scoped BigOperators

theorem main :
    ∀ (p n m : ℕ) [Fact p.Prime]
      (Q : QuadraticForm (ZMod p) (Fin (n + m) → ZMod p)),
      (Fintype.card {x : Fin (n + m) → ZMod p // Q x = 0} : ℂ) =
        (∑ a : ZMod p, ∑ x : Fin (n + m) → ZMod p, ZMod.stdAddChar (a * Q x)) / p := by
  sorry

end OMA.S_mo_36260
