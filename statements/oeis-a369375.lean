import Mathlib

/-!
# OEIS A369375: Mersenne numbers 2^m - 1 that are de Polignac numbers

Source: https://oeis.org/A369375
Credit: Sudharsan Rajendiran

A369375 lists the numbers `m` such that the Mersenne number `2^m - 1` is a de Polignac number
(A006285). The entry states the conjecture: if `n > 5`, then `|2^(2^n-1) - 1 - 2^m|` is not prime
for every `m > 0` (which, by the dual Riesel conjecture, would make `2^(2^n-1) - 1` a dual Riesel
number; that consequence is not part of this statement).

Conventions: the absolute value is computed in `ℤ` and converted with `Int.natAbs`; primality is
`Nat.Prime`. The exponent `2^n - 1` is a natural number (`n > 5`, so no truncation occurs).
-/

namespace OMA.S_oeis_a369375

/-- The number `|2^(2^n-1) - 1 - 2^m|`. -/
def D (n m : ℕ) : ℕ := Int.natAbs ((2 : ℤ) ^ (2 ^ n - 1) - 1 - 2 ^ m)

theorem main : ∀ n : ℕ, 5 < n → ∀ m : ℕ, 0 < m → ¬ Nat.Prime (D n m) := by
  sorry

end OMA.S_oeis_a369375
