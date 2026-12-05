import Mathlib

/-!
# OEIS A028342: Expansion of Product_{i>=1} (1 - x^i)^(-1/i), i.e. of exp(Sum_{n>=1} d(n) x^n / n)

Source: https://oeis.org/A028342
Credit: Sudharsan Rajendiran

A028342(n), for `n ≥ 0`, is `n!` times the coefficient of `x^n` in `exp(Sum_{n>=1} d(n) x^n / n)`,
where `d(n)` is the number of divisors of `n` (the entry is an e.g.f. expansion:
`1, 1, 3, 11, 59, 339, 2629, ...`). Peter Bala (Nov 14 2017) conjectured:
(1) for odd `k`, `k` divides `a(n+k) + a(n)`;
(2) for even `k` congruent to `0`, `2` or `6` modulo `8`, `k` divides `a(n+k) - a(n)`;
(3) for even `k` congruent to `4` modulo `8`, `k` divides `2 (a(n+k) - a(n))`.
The entry reports these as proved by Ahaan Kallat (2026). We state all three as a conjunction,
for all `n ≥ 0` and all `k ≥ 1`.

Conventions: the e.g.f. is the formal power series over `ℚ` obtained by substituting
`L = Sum_{n>=1} d(n) x^n / n` (constant coefficient `0`) into `PowerSeries.exp ℚ`, via
`PowerSeries.subst`. The values `a n` are taken in `ℚ`; divisibility by `k` is stated as
`... = k * z` for some integer `z`.
-/

namespace OMA.S_oeis_a028342

/-- The series `L = Sum_{n>=1} d(n) x^n / n` over `ℚ`, with `d(n)` the number of divisors. -/
noncomputable def L : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else ((n.divisors.card : ℚ) / n)

/-- A028342(n): `n!` times the coefficient of `x^n` in `exp(L)`. -/
noncomputable def a (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.subst L (PowerSeries.exp ℚ))

theorem main :
    (∀ k : ℕ, 1 ≤ k → k % 2 = 1 → ∀ n : ℕ, ∃ z : ℤ, a (n + k) + a n = k * z) ∧
    (∀ k : ℕ, 1 ≤ k → (k % 8 = 0 ∨ k % 8 = 2 ∨ k % 8 = 6) →
      ∀ n : ℕ, ∃ z : ℤ, a (n + k) - a n = k * z) ∧
    (∀ k : ℕ, k % 8 = 4 → ∀ n : ℕ, ∃ z : ℤ, 2 * (a (n + k) - a n) = k * z) := by
  sorry

end OMA.S_oeis_a028342
