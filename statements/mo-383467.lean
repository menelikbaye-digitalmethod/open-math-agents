import Mathlib

/-!
# On new (purely analytic) perspective towards theory of prime numbers

Source: https://mathoverflow.net/questions/383467
Credit: @zarnab222-dev

The source considers S(t) = sum over n from 2 to t of sin^2(pi Gamma(n)/(2n)) and asserts:
the summand is zero for non-primes greater than 5.
Stated here: for every natural number n with n > 5 that is not prime,
sin(pi * Gamma(n) / (2n))^2 = 0, with Gamma the real Gamma function (Real.Gamma).
-/

namespace OMA.S_mo_383467

theorem main : ∀ n : ℕ, 5 < n → ¬ n.Prime →
    Real.sin (Real.pi * Real.Gamma n / (2 * n)) ^ 2 = 0 := by
  sorry

end OMA.S_mo_383467
