import Mathlib

/-!
# OEIS A072808: Smallest m such that sigma(m) mod phi(m) = n, or 0 if no solution exists

Source: https://oeis.org/A072808
Credit: Sudharsan Rajendiran

A072808(n) (offset 1) is the smallest `m` such that `sigma(m) mod phi(m) = n`, or `0` if no such `m`
exists. The listed data have `a(n) = 0` for `n = 5, 21, 25, 29, 37, 41, 45, 49, 53, 55, 57, 61`
(the zeros among the first 64 terms), and the entry warns that it is only conjectured that there
are no solutions for these `n` (all `m <= 10^10` were searched; Giovanni Resta, Apr 02 2020, confirmed
these zeros up to `m <= 10^24`). We state the conjecture that `a(n) = 0` for each of these twelve `n`,
i.e. that `sigma(m) mod phi(m)` never equals any of them.

Conventions: `m` ranges over positive integers; `sigma(m)` is `ArithmeticFunction.sigma 1 m` (sum of
divisors), `phi(m)` is `Nat.totient m`, and `mod` is natural-number `%`.
-/

namespace OMA.S_oeis_a072808

open Classical in
/-- A072808(n): the smallest positive `m` with `sigma(m) mod phi(m) = n`, or `0` if there is none. -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ m : ℕ, 0 < m ∧ ArithmeticFunction.sigma 1 m % Nat.totient m = n then Nat.find h else 0

theorem main :
    ∀ n ∈ ({5, 21, 25, 29, 37, 41, 45, 49, 53, 55, 57, 61} : Finset ℕ), a n = 0 := by
  sorry

end OMA.S_oeis_a072808
