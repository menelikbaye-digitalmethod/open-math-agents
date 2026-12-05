import Mathlib

/-!
# The Carmichael function and aliquot parts of odd perfect numbers

Source: https://mathoverflow.net/questions/439563
Credit: @petepp2

Let `λ` be the Carmichael function (the exponent of the unit group of `ℤ/mℤ`) and `σ` the sum of
divisors. The poser asks to prove or refute: every odd perfect number `N` (`σ(N) = 2N`) has a
divisor `d` with `1 < d < N` such that `λ(N/d)` divides `σ(N/d)`.

The statement is vacuous if no odd perfect number exists; we state it in this positive form.
-/

namespace OMA.S_mo_439563

open ArithmeticFunction

/-- The Carmichael function. -/
noncomputable def carmichael (m : ℕ) : ℕ := Monoid.exponent (ZMod m)ˣ

/-- MathOverflow 439563: every odd perfect number has a proper divisor `d > 1` with
`λ(N/d) ∣ σ(N/d)`. -/
theorem main : ∀ N : ℕ, Odd N → ArithmeticFunction.sigma 1 N = 2 * N →
    ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N ∧ carmichael (N / d) ∣ ArithmeticFunction.sigma 1 (N / d) := by
  sorry

end OMA.S_mo_439563
