import Mathlib

/-!
# A055356: Triangle of increasing mobiles (circular rooted trees) with n nodes and k leaves

Source: https://oeis.org/A055356
Offset: 1,8

The triangle `T(n, k)` (`n >= 1`, `1 <= k <= n`) is defined by `T(1, 1) = 1`, `T(n, k) = 0`
for `n < 1`, `k < 1`, or `k > n`, and for `n >= 2`, `1 <= k <= n`:
`T(n, k) = (n - 2) * T(n - 1, k - 1) + k * T(n - 1, k)`.

The `n`-th row polynomial is `p(n, x) = Sum_{k=1..n} T(n, k) * x^(k - 1)`
(for example, `p(2, x) = 1`, `p(3, x) = 1 + x`, `p(4, x) = 1 + 4*x + 2*x^2`).

Conjecture from A055356 (Mikhail Kurkov, Apr 11 2025):
*Conjecture: row polynomials are `R(n - 2, 0)` for `n > 1` where
`R(n, k) = R(n - 1, k + 1) + x * Sum_{i=0..n-1} Sum_{j=0..k} binomial(n - 1, i) * R(n - i - 1, j) * R(i, k - j)`
for `n > 0, k >= 0` with `R(0, k) = 1` for `k >= 0`.*
-/

namespace OMA.S_oeis_a055356

/-- Entry `T(n, k)` of OEIS A055356 (1-indexed: `T(1, 1) = 1`, `T(n, k) = 0` outside
`1 <= k <= n`, and `T(n, k) = (n - 2) * T(n - 1, k - 1) + k * T(n - 1, k)` for `n >= 2`). -/
def T : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, k => if k = 1 then 1 else 0
  | n + 2, k =>
      if 1 ≤ k ∧ k ≤ n + 2 then
        n * T (n + 1) (k - 1) + k * T (n + 1) k
      else 0

/-- The `n`-th row polynomial `p(n, x) = Sum_{k=1..n} T(n, k) * x^(k - 1)` of A055356. -/
noncomputable def rowPoly (n : ℕ) : Polynomial ℕ :=
  ∑ k ∈ Finset.Icc 1 n, Polynomial.C (T n k) * Polynomial.X ^ (k - 1)

/-- The conjectured family of polynomials `R(n, k)` of Mikhail Kurkov (A055356):
`R(0, k) = 1`, and for `n >= 1`,
`R(n, k) = R(n - 1, k + 1) + X * Sum_{i=0..n-1} Sum_{j=0..k} binomial(n - 1, i) * R(n - 1 - i, j) * R(i, k - j)`. -/
noncomputable def R : ℕ → ℕ → Polynomial ℕ
  | 0, _ => 1
  | n + 1, k =>
      R n (k + 1) +
        Polynomial.X *
          ∑ i : Fin (n + 1),
            ∑ j ∈ Finset.range (k + 1),
              Polynomial.C (Nat.choose n i.1) * R (n - i.1) j * R i.1 (k - j)
termination_by n _ => n
decreasing_by
  all_goals omega

theorem main : ∀ n : ℕ, 1 < n → rowPoly n = R (n - 2) 0 := by
  sorry

end OMA.S_oeis_a055356
