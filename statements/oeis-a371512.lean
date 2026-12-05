import Mathlib

/-!
# OEIS A371512: digit sum of the least prime using exactly the digits 1..n-2 in base n

Source: https://oeis.org/A371512
Credit: Sudharsan Rajendiran

A371512(n), `n ≥ 3`, is the smallest prime whose representation in base `n` contains each of the
digits `1, ..., n-2` at least once and contains neither the digit `0` nor the digit `n-1`.
Chai Wah Wu conjectured (Apr 2024) that for `n > 3`, `a(n)` has base-`n` digit sum
`2 + (n-2)(n-1)/2` if `n ≡ 3 (mod 4)` and `1 + (n-2)(n-1)/2` otherwise. We state exactly this.

Conventions: base-`n` digits are `Nat.digits n p` (no leading zeros); the least such prime is taken
with `sInf` (such primes exist, as the OEIS data and b-file show; the definition reproduces the
b-file terms checked). `(n - 2) * (n - 1) / 2` is exact since the product is even.
-/

namespace OMA.S_oeis_a371512

/-- `p` is a prime whose base-`n` digits include every digit `1..n-2` and avoid `0` and `n-1`. -/
def Good (n p : ℕ) : Prop :=
  p.Prime ∧ (∀ d ∈ Finset.Icc 1 (n - 2), d ∈ Nat.digits n p) ∧ 0 ∉ Nat.digits n p ∧
    n - 1 ∉ Nat.digits n p

/-- A371512(n) for `n ≥ 3`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {p : ℕ | Good n p}

theorem main : ∀ n : ℕ, 3 < n →
    (Nat.digits n (a n)).sum =
      (if n % 4 = 3 then 2 else 1) + (n - 2) * (n - 1) / 2 := by
  sorry

end OMA.S_oeis_a371512
