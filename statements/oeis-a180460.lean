import Mathlib

/-!
# OEIS A180460: sigma(m) = E^n is solvable for all large n, for even E not a power of 2

Source: https://oeis.org/A180460
Credit: Sudharsan Rajendiran

A180460(n) (offset 0) is the smallest number `m` such that `sigma(m) = 22^n`, or 0 if `m` does not
exist (data: 1, 0, 0, 10363, 136647, ...). The entry states the conjecture: given any even integer
`E` not a power of 2 (see A078426), there exists a positive integer `N` such that for all `n ≥ N`
the equation `sigma(m) = E^n` has at least one solution `m`.

Conventions: `sigma` is `ArithmeticFunction.sigma 1` (sum of divisors); `E` ranges over positive
even natural numbers that are not powers of 2. Solutions `m` are natural numbers (necessarily
positive, as `sigma 0 = 0 < E^n`).
-/

namespace OMA.S_oeis_a180460

open ArithmeticFunction

/-- A180460(n): the smallest `m` with `sigma(m) = 22^n`, or `0` if there is none. -/
noncomputable def a (n : ℕ) : ℕ :=
  open Classical in
  if h : ∃ m, sigma 1 m = 22 ^ n then Nat.find h else 0

theorem main : ∀ E : ℕ, 0 < E → Even E → (¬ ∃ k : ℕ, E = 2 ^ k) →
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∃ m : ℕ, sigma 1 m = E ^ n := by
  sorry

end OMA.S_oeis_a180460
