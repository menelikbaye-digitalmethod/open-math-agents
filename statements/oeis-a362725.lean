import Mathlib

/-!
# OEIS A362725: a(n) = [x^n] E(x)^n with E(x) = exp(Sum_{k>=1} A005259(k) x^k/k)

Source: https://oeis.org/A362725
Credit: Sudharsan Rajendiran

A362725(n) is the coefficient of `x^n` in `E(x)^n`, where `E(x) = exp(Sum_{k>=1} A005259(k) x^k/k)`
and `A005259(k) = Sum_{j=0..k} C(k,j)^2 C(k+j,j)^2` are the Apery numbers; offset 0, data
`1, 5, 123, 3650, 118059, ...`. Peter Bala (May 2023) defines the family `a(0,n) = A005259(n)` and,
for `i >= 1`, `a(i,n) = [x^n] (exp(Sum_{k>=1} a(i-1,k) x^k/k))^n`, so that A362725 is `a(1,n)`, and
conjectures that every sequence `a(i, .)`, `i >= 1`, satisfies the supercongruences
`u(n p^r) == u(n p^(r-1)) (mod p^(2r))` for all primes `p >= 3` and positive integers `n, r`.
We state this family conjecture; its case `i = 1` is the conjecture stated for A362725 itself.

Conventions: all series are formal power series over `ℚ`; `exp(L)` is `PowerSeries.subst L
(PowerSeries.exp ℚ)` for `L` with constant coefficient `0`. The values are taken in `ℚ` (they are
known to be integers for `i = 1`); a congruence `u == v (mod m)` is stated as `u - v = m * z` for
some integer `z`.
-/

namespace OMA.S_oeis_a362725

/-- The Apery numbers A005259: `apery k = Sum_{j=0..k} C(k,j)^2 C(k+j,j)^2`. -/
def apery (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), k.choose j ^ 2 * (k + j).choose j ^ 2

/-- `exp(Sum_{k>=1} u(k) x^k / k)` over `ℚ`. -/
noncomputable def expLog (u : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.subst (PowerSeries.mk fun k => if k = 0 then 0 else u k / k) (PowerSeries.exp ℚ)

/-- Bala's family: `fam 0 n = A005259(n)`, `fam (i+1) n = [x^n] (expLog (fam i))^n`. -/
noncomputable def fam : ℕ → ℕ → ℚ
  | 0 => fun n => (apery n : ℚ)
  | i + 1 => fun n => PowerSeries.coeff n (expLog (fam i) ^ n)

/-- A362725(n) = `a(1,n)`. -/
noncomputable def a (n : ℕ) : ℚ := fam 1 n

theorem main : ∀ i : ℕ, 1 ≤ i → ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ n : ℕ, 1 ≤ n → ∀ r : ℕ, 1 ≤ r →
    ∃ z : ℤ, fam i (n * p ^ r) - fam i (n * p ^ (r - 1)) = (p : ℚ) ^ (2 * r) * z := by
  sorry

end OMA.S_oeis_a362725
