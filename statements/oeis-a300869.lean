import Mathlib

/-!
# A300869: Odd numbers m such that sigma(x) = m has more than 1 solution.

Source: https://oeis.org/A300869
Credit: @chmillera-hub

The entry records that the Goormaghtigh conjecture implies that 31 is the only prime in this
sequence. The statement below is that 31 is the only prime in the sequence.

Here `sigma` is the sum of divisors function `ArithmeticFunction.sigma 1`. The number `31` is in
the sequence because `sigma(16) = 1 + 2 + 4 + 8 + 16 = 31` and `sigma(25) = 1 + 5 + 25 = 31`.
-/

namespace OMA.S_oeis_a300869

/-- If an odd prime `m` is the sum of divisors of two different numbers then `m = 31`. -/
theorem main : ∀ m : ℕ, m.Prime → Odd m →
    (∃ x y : ℕ, x ≠ y ∧ ArithmeticFunction.sigma 1 x = m ∧
      ArithmeticFunction.sigma 1 y = m) → m = 31 := by
  sorry

end OMA.S_oeis_a300869
