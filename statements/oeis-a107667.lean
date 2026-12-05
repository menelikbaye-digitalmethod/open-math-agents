import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Int.Defs

/-!
# A107667: triangle T = D + SHIFT_LEFT(T^2) satisfies T(n+m, m) = (n+m+1) * P(n+1, n+1, m)

Source: https://oeis.org/A107667
Credit: @rickyrobinett

OEIS A107667 (offset 0): the lower triangular matrix `T` with `T = D + SHIFT_LEFT(T^2)`, where
`SHIFT_LEFT` shifts each row one place to the left and `D` is the diagonal matrix `{1, 2, 3, ...}`.
Entrywise: `T(n, k) = 0` for `k > n`, and `T(n, k) = [n = k] (n + 1) + (T^2)(n, k + 1)` for `k ≤ n`.
Initial rows: [1], [4, 2], [45, 9, 3], [816, 112, 16, 4], [20225, 2200, 225, 25, 5], ...

The entry records (FORMULA, Mikhail Kurkov): Conjecture: `T(n+m, m) = (n+m+1) * P(n+1, n+1, m)`
where `P(n, k, m) = P(n-1, k, m) + (n+m) * P(n, k-1, m)` for `1 < k < n`, with `P(n, 1, m) = 1`,
`P(n, n, m) = (n+m) * P(n, n-1, m)`.

Formalization notes:
* `P` is only specified for `1 ≤ k ≤ n`; the definition below agrees there (`k = 1`: value 1,
  resolving `P(1, 1, m) = 1` as required by `T(m, m) = m + 1`; `1 < k < n`: the recurrence;
  `k = n ≥ 2`: `(n + m) * P(n, n - 1, m)`), and its values off that range are never used by `main`.
* `T` is described by its defining matrix equation. The sum over `j ≤ n` is the full product
  `(T^2)(n, k+1)` because `T` is lower triangular. The equation fixes `T` uniquely (the right side
  only involves entries `T n j` with `j > k` and entries of earlier rows), and `main` also asserts
  that such a `T` exists, so the universal statement is not vacuous.
-/

namespace OMA.S_oeis_a107667

/-- Kurkov's auxiliary family `P(n, k, m)` (meaningful for `1 ≤ k ≤ n`). -/
def P (n k m : ℕ) : ℤ :=
  if k ≤ 1 then 1
  else if k < n then P (n - 1) k m + ((n + m : ℕ) : ℤ) * P n (k - 1) m
  else ((n + m : ℕ) : ℤ) * P n (k - 1) m
termination_by (n, k)
decreasing_by all_goals omega

/-- `T` is the A107667 triangle: lower triangular with `T = D + SHIFT_LEFT(T^2)`. -/
def IsA107667 (T : ℕ → ℕ → ℤ) : Prop :=
  (∀ n k : ℕ, n < k → T n k = 0) ∧
  ∀ n k : ℕ, k ≤ n →
    T n k = (if n = k then ((n : ℤ) + 1) else 0) +
      ∑ j ∈ Finset.range (n + 1), T n j * T j (k + 1)

/-- OEIS A107667 conjecture: `T(n+m, m) = (n+m+1) * P(n+1, n+1, m)` for all `n, m ≥ 0`. -/
theorem main :
    (∃ T : ℕ → ℕ → ℤ, IsA107667 T) ∧
      ∀ T : ℕ → ℕ → ℤ, IsA107667 T →
        ∀ n m : ℕ, T (n + m) m = ((n : ℤ) + (m : ℤ) + 1) * P (n + 1) (n + 1) m := by
  sorry

end OMA.S_oeis_a107667
