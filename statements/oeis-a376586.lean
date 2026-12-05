/-
Problem ID: oeis-a376586
OEIS A376586: Irregular triangle T(n, k), n >= 0, k >= 0, read by rows with row
polynomials P(n-1, n-1) for n > 0 with T(0, 0) = 1 where
P(n, k) = (-1)^(n-k)*z^f(n-k+1)*P(n, k-1) + P(k-1, k-1) for 0 < k <= n
with P(n, k) = 0 for k > n, P(n, 0) = 1 for n >= 0 and where
f(2n+1) = n, f(2n) = 2n for n >= 0.
https://oeis.org/A376586

OEIS Conjectures (Mikhail Kurkov, 2024):
- Conjecture: antidiagonal sums equal A000041.
- T(n, 0) = A000045(n+1) for n >= 0.
- T(n, 1) = 0 for n >= 0.
- Sum_{j=0..2*(floor(k/2)+1)} A084610(floor(k/2)+1, j)*T(n+j, k) = 0 for n >= b(k),
  k >= 0 where b(k) is some nonnegative integer sequence (with a single exception at k = 1).
- G.f. for k-th column is Q_k(x)/(1-x-x^2)^(floor(k/2)+1) for k >= 0 where Q_k(x) is
  some family of polynomials (with a single exception at k = 1).
-/

import Mathlib

namespace OMA.S_oeis_a376586

/-- The exponent helper function `f(2n+1) = n`, `f(2n) = 2n` for `n >= 0`. -/
def f376586 (m : ℕ) : ℕ :=
  if m % 2 = 1 then m / 2 else m

/-- The polynomial family `P(n, k)` of OEIS A376586. -/
noncomputable def P376586 (n k : ℕ) : Polynomial ℤ :=
  match k with
  | 0 => 1
  | k' + 1 =>
    if k' + 1 ≤ n then
      ((-1 : ℤ) ^ (n - (k' + 1))) • (Polynomial.X ^ f376586 (n - k') * P376586 n k') +
        P376586 k' k'
    else 0
termination_by (n, k)

/-- The `n`-th row polynomial of OEIS A376586: `1` for `n = 0`, and `P(n-1, n-1)` for `n > 0`. -/
noncomputable def rowPoly376586 : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => P376586 n n

/-- Entry `T(n, k)` of OEIS A376586, the coefficient of `z^k` in the `n`-th row polynomial. -/
noncomputable def T376586 (n k : ℕ) : ℤ :=
  (rowPoly376586 n).coeff k

/-- Entry `A084610(n, j)`: the coefficient of `x^j` in `(1 + x - x^2)^n`. -/
noncomputable def A084610 (n j : ℕ) : ℤ :=
  ((1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ n).coeff j

/-- The generating function of the `k`-th column of `T(n, k)`. -/
noncomputable def colGF376586 (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => T376586 n k)

/-- All five OEIS A376586 conjectures:
1. Antidiagonal sums `∑_{k=0}^n T(n - k, k)` equal the partition number `A000041(n)`.
2. `T(n, 0) = F(n + 1)` (`A000045(n + 1)`) for all `n >= 0`.
3. `T(n, 1) = 0` for all `n >= 0`.
4. For every `k >= 0`, there is a threshold `b(k)` such that for all `n >= b(k)`,
   `∑_{j=0}^{2*(k/2+1)} A084610(k/2 + 1, j) * T(n + j, k) = 0`.
5. For every `k >= 0`, the `k`-th column generating function has the rational form
   `Q_k(x) / (1 - x - x^2)^(k/2 + 1)` for a polynomial `Q_k(x) ∈ ℤ[x]`. -/
theorem main :
    (∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), T376586 (n - k) k =
      (Fintype.card (Nat.Partition n) : ℤ)) ∧
    (∀ n : ℕ, T376586 n 0 = (Nat.fib (n + 1) : ℤ)) ∧
    (∀ n : ℕ, T376586 n 1 = 0) ∧
    (∃ b : ℕ → ℕ, ∀ k n : ℕ, b k ≤ n →
      ∑ j ∈ Finset.range (2 * (k / 2 + 1) + 1),
        A084610 (k / 2 + 1) j * T376586 (n + j) k = 0) ∧
    (∀ k : ℕ, ∃ Q : Polynomial ℤ,
      (((1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ (k / 2 + 1) : Polynomial ℤ) :
        PowerSeries ℤ) * colGF376586 k = (Q : PowerSeries ℤ)) := by
  sorry

end OMA.S_oeis_a376586
