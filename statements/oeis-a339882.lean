import Mathlib

/-!
# OEIS A339882: x^2 - p*y^2 = -2 for primes p congruent to 2 or 3 mod 8

Source: https://oeis.org/A339882
Credit: Sudharsan Rajendiran

A339882(n) (offset 1) is the fundamental positive solution `y(n)` of the Diophantine equation
`x^2 - A045339(n) y^2 = -2`, where A045339 lists the primes congruent to 2 or 3 mod 8
(2, 3, 11, 19, 43, ...). The entry states the conjecture that all A045339 entries have solutions.
We state: for every prime `p` with `p ≡ 2` or `3 (mod 8)` there are natural numbers `x, y` with
`x^2 - p y^2 = -2` (in `ℤ`; necessarily `y ≥ 1`, and signs of `x, y` do not matter).
-/

namespace OMA.S_oeis_a339882

theorem main : ∀ p : ℕ, p.Prime → (p % 8 = 2 ∨ p % 8 = 3) →
    ∃ x y : ℕ, (x : ℤ) ^ 2 - (p : ℤ) * (y : ℤ) ^ 2 = -2 := by
  sorry

end OMA.S_oeis_a339882
