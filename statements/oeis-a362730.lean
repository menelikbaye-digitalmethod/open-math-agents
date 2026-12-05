import Mathlib

/-!
# A362730: a(n) = [x^n] E(x)^n where E(x) = exp(∑_{k ≥ 1} binom(2k,k)^2 x^k/k)

Source: https://oeis.org/A362730
Credit: @Ciphore

The entry (posed by Roberto Blanco Gómez) conjectures that the sequences
`a(i, n) = [x^n] E(x)^(i*n)`, `i ≥ 1`, satisfy the supercongruences

  u(n * p^r) ≡ u(n * p^(r-1))  (mod p^(3r))

for all primes `p ≥ 5` and positive integers `n` and `r` (the entry's final comment
restates this for the title sequence `a(n) = a(1, n)`).

Formal reading: writing `E(x) = ∑_m e(m) x^m` and differentiating
`E'(x) = E(x) * ∑_{k ≥ 1} binom(2k,k)^2 x^(k-1)` gives, for `m ≥ 1`,

  m * e(m) = ∑_{k=1}^{m} binom(2k,k)^2 * e(m-k),   e(0) = 1,

which is the recursion used for `e` below (the sum over `Fin m` is the sum over
`k = 1..m`, written with `j = k - 1 : Fin m`). This recursion is the standard
power-series encoding of `E(x) = exp(∑_{k ≥ 1} binom(2k,k)^2 x^k/k)`, following the
merged statement `statements/oeis-a186420.lean`. The values `a(i, n)` are rational
a priori (they are integers in the entry's data); the congruence is stated as the
difference being `p^(3r)` times an integer, the standard reading of `u ≡ v (mod m)`
for integer-valued terms.

Sanity check: the recursion gives `e = 1, 4, 26, ...` and hence
`a(1, 0) = 1, a(1, 1) = 4, a(1, 2) = 68, a(1, 3) = 1336`, matching the entry.
-/

namespace OMA.S_oeis_a362730

/-- The numerator sequence `b(k) = binom(2k,k)^2` of the exponent series. -/
def b (k : ℕ) : ℕ :=
  (Nat.choose (2 * k) k) ^ 2

/-- Coefficients `e(m)` of `E(x) = exp(∑_{k ≥ 1} binom(2k,k)^2 x^k/k)`, defined by the
recursion `m * e(m) = ∑_{k=1}^{m} b(k) * e(m-k)` with `e(0) = 1`. -/
noncomputable def e (n : ℕ) : ℚ :=
  Nat.strongRecOn n fun m ih =>
    if m = 0 then 1
    else
      (∑ j : Fin m, (b (j.1 + 1) : ℚ) * ih (m - (j.1 + 1)) (by have := j.2; omega)) /
        (m : ℚ)

/-- The power series `E(x)` over `ℚ`. -/
noncomputable def seriesE : PowerSeries ℚ :=
  PowerSeries.mk fun n => e n

/-- `a(i, n) = [x^n] E(x)^(i*n)`. -/
noncomputable def a (i n : ℕ) : ℚ :=
  PowerSeries.coeff n (seriesE ^ (i * n))

/-- Blanco Gómez's supercongruence conjecture: for every `i ≥ 1`, prime `p ≥ 5` and
positive integers `n, r`, `a(i, n*p^r) - a(i, n*p^(r-1))` is `p^(3r)` times an integer. -/
theorem main : ∀ i p n r : ℕ, 1 ≤ i → p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    ∃ z : ℤ, a i (n * p ^ r) - a i (n * p ^ (r - 1)) = (z : ℚ) * (p : ℚ) ^ (3 * r) := by
  sorry

end OMA.S_oeis_a362730
