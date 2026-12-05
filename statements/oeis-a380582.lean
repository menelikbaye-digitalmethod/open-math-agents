import Mathlib

/-!
# OEIS A380582: a(n) = [x^n] G(x)^n with G(x) = Product_{k>=1} ((1+x^k)/(1-x^k))^(k^2)

Source: https://oeis.org/A380582
Credit: Sudharsan Rajendiran

A380582(n) (offset 0) is `[x^n] G(x)^n`, where `G(x) = Product_{k ≥ 1} ((1 + x^k)/(1 - x^k))^(k^2)`
is the g.f. of A206622. Peter Bala conjectured the supercongruence
`a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r))` for all primes `p ≥ 5` and positive integers `n` and `r`;
this is what we state.

Not included: the entry also states `a(p) ≡ 1 (mod p^3)` for primes `p ≥ 5`, but numerically
`a(p) ≡ 2 = a(1) (mod p^3)` for all primes `5 ≤ p ≤ 47` (as the general supercongruence with
`n = r = 1` predicts), so that line appears to contain a typo; and a further generalization to
products `Product ((1 + x^k)^A (1 - x^k)^B)^(k^2)`, whose displayed formula omits the `n`-th
power and is therefore not stated.

Conventions: we work in `ℤ⟦X⟧`; `1/(1 - x^k)` is the series `geom k = Sum_j x^(k j)`. Since the
factor for index `k` is `1 + O(x^k)`, the coefficient of `x^n` in `G(x)^n` only depends on the
factors with `k ≤ n`, so `a n` is computed from the finite product over `k ∈ [1, n]`.
-/

namespace OMA.S_oeis_a380582

open PowerSeries

/-- The series `1/(1 - x^k) = Sum_j x^(k j)` (for `k ≥ 1`). -/
def geom (k : ℕ) : PowerSeries ℤ := PowerSeries.mk fun j => if k ∣ j then 1 else 0

/-- The truncated product `Product_{k=1..N} ((1 + x^k)/(1 - x^k))^(k^2)`. -/
noncomputable def Gt (N : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.Icc 1 N, ((1 + X ^ k) * geom k) ^ (k ^ 2)

/-- A380582(n) = [x^n] G(x)^n. -/
noncomputable def a (n : ℕ) : ℤ := PowerSeries.coeff n ((Gt n) ^ n)

theorem main :
    ∀ p n r : ℕ, p.Prime → 5 ≤ p → 0 < n → 0 < r →
      (p : ℤ) ^ (3 * r) ∣ a (n * p ^ r) - a (n * p ^ (r - 1)) := by
  sorry

end OMA.S_oeis_a380582
