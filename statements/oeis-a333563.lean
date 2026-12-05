import Mathlib

/-!
# OEIS A333563: a(n) = [x^n] G(x)^n, where G(x) is the o.g.f. of A079489

Source: https://oeis.org/A333563
Credit: Sudharsan Rajendiran

A333563(n) is the coefficient of `x^n` in `G(x)^n`, where `G(x)` is the o.g.f. of A079489, given by
`G(x) = c(sqrt(x)) * c(-sqrt(x))` with `c(x) = (1 - sqrt(1 - 4x))/(2x)` the o.g.f. of the Catalan numbers.
The entry (Peter Bala) conjectures that `a(n p^k) == a(n p^(k-1)) (mod p^(3k))` for every prime `p >= 5`
and all positive integers `n` and `k`, the same supercongruences known for `[x^n] c(x)^n`.

The entry also notes `a(n) = n^2 * Sum_{k = 0..2n} (-1)^k/((n+2k)(5n-2k)) C(n+2k,k) C(5n-2k,2n-k)` for
`n >= 1`, and the analogous sum without the sign `(-1)^k` equals `(1/3) C(6n,2n)`. It conjectures that if
the summation range in both sums is restricted to `k = 0..n`, the two resulting sequences satisfy the
same supercongruences. All three conjectures are stated, as a conjunction.

Conventions: `c(x) c(-x)` is an even power series `H(x)` with integer coefficients
`H_m = Sum_{i = 0..m} (-1)^(m-i) C_i C_(m-i)`; then `G(x) = H(sqrt(x))` is the power series with
coefficients `G_m = H_(2m)`. The restricted sums are rational-valued (they are integers in all computed
cases); their congruences are stated as: the difference is `p^(3k)` times an integer.
-/

namespace OMA.S_oeis_a333563

/-- The coefficients of `H(x) = c(x) c(-x)`, with `c` the Catalan o.g.f. -/
def H (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - i) * (catalan i : ℤ) * (catalan (m - i) : ℤ)

/-- The o.g.f. `G(x) = c(sqrt(x)) c(-sqrt(x))` of A079489, i.e. coefficients `H (2m)`. -/
noncomputable def G : PowerSeries ℤ := PowerSeries.mk fun m => H (2 * m)

/-- A333563(n) = [x^n] G(x)^n. -/
noncomputable def a (n : ℕ) : ℤ := PowerSeries.coeff n (G ^ n)

/-- The signed binomial sum for `a(n)` with summation range restricted to `k = 0..n`. -/
def r (n : ℕ) : ℚ :=
  (n : ℚ) ^ 2 * ∑ k ∈ Finset.range (n + 1),
    (-1 : ℚ) ^ k / (((n : ℚ) + 2 * k) * (5 * n - 2 * k)) *
      (Nat.choose (n + 2 * k) k : ℚ) * (Nat.choose (5 * n - 2 * k) (2 * n - k) : ℚ)

/-- The unsigned binomial sum for `(1/3) C(6n,2n)` with summation range restricted to `k = 0..n`. -/
def u (n : ℕ) : ℚ :=
  (n : ℚ) ^ 2 * ∑ k ∈ Finset.range (n + 1),
    1 / (((n : ℚ) + 2 * k) * (5 * n - 2 * k)) *
      (Nat.choose (n + 2 * k) k : ℚ) * (Nat.choose (5 * n - 2 * k) (2 * n - k) : ℚ)

theorem main :
    (∀ p n k : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ k →
      a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ (3 * k)]) ∧
    (∀ p n k : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ k →
      ∃ z : ℤ, r (n * p ^ k) - r (n * p ^ (k - 1)) = (p : ℚ) ^ (3 * k) * z) ∧
    (∀ p n k : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ k →
      ∃ z : ℤ, u (n * p ^ k) - u (n * p ^ (k - 1)) = (p : ℚ) ^ (3 * k) * z) := by
  sorry

end OMA.S_oeis_a333563
