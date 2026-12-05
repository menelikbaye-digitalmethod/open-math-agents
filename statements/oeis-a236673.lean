import Mathlib

/-!
# OEIS A236673: exponents of powers of 3 that contain all ten decimal digits

Source: https://oeis.org/A236673
Credit: Sudharsan Rajendiran

A236673 lists, in increasing order, the exponents `k` such that the decimal expansion of `3^k`
contains all ten digits `0, ..., 9`; it begins `39, 45, 47, 48, 53, ...` (offset 1). The entry
states the conjecture that after `a(43)`, `a(n) = n + 63` (i.e., the terms are all natural numbers
beginning with 107).

Conventions: `IsPandigitalPow3 k` means `Nat.digits 10 (3 ^ k)` contains every `d < 10`;
`a n = Nat.nth IsPandigitalPow3 (n - 1)` for `n ≥ 1` (OEIS offset 1). The conjecture is stated
literally as `a n = n + 63` for all `n ≥ 44`.
-/

namespace OMA.S_oeis_a236673

/-- `3^k` contains all ten decimal digits. -/
def IsPandigitalPow3 (k : ℕ) : Prop := ∀ d < 10, d ∈ Nat.digits 10 (3 ^ k)

/-- A236673(n), for `n ≥ 1`: the `n`-th exponent `k` (in increasing order) such that `3^k`
contains all ten decimal digits. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsPandigitalPow3 (n - 1)

/-- Conjecture: after `a(43)`, `a(n) = n + 63`. -/
theorem main : ∀ n : ℕ, 44 ≤ n → a n = n + 63 := by
  sorry

end OMA.S_oeis_a236673
