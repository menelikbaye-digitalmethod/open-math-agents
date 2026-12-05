import Mathlib

/-!
# A102086: Triangular matrix, read by rows, that satisfies: T(n,k) = [T^2](n-1,k) when n>k>=0,
with T(n,n) = (n+1).

Source: https://oeis.org/A102086
Credit: @Squee451

Data, by rows: 1; 1, 2; 3, 4, 3; 16, 20, 9, 4; 127, 156, 63, 16, 5; 1363, 1664, 648, 144, 25, 6; ...

Conjecture (Mikhail Kurkov, Jul 03 2026, in the entry's formula section): n-th row polynomial is
P(n+1, n) where P(n, k) = P(n, k-1) + (k+1) * P(n-1, k) for 0 < k < n with P(n, n) = x^n,
P(n, 0) = 1, P(n, k) = 0 for k < 0 or k > n.

Conventions.
* `T` is the infinite lower triangular matrix of the title: `T n n = n + 1`, `T n k = 0` for
  `k > n`, and for `k < n` the entry is the `(n-1, k)` entry of the matrix square,
  `∑_j T (n-1) j * T j k` (the terms with `j < k` vanish because `T` is lower triangular).
* The n-th row polynomial is `∑_{k=0}^{n} T(n,k) * x^k`. For example row 2 is `3 + 4x + 3x^2`, and
  `P(3,2) = P(3,1) + 3*P(2,2) = (P(3,0) + 2*P(2,1)) + 3x^2 = 1 + 2*(1 + 2x) + 3x^2`.
* `P` is the conjecture's recurrence, with the same boundary values; `P 0 0 = 1` is given both by
  `P(n,n) = x^n` and by `P(n,0) = 1`.
-/

namespace OMA.S_oeis_a102086

/-- The triangle: `T n n = n + 1`, and below the diagonal `T n k = (T^2) (n-1) k`. -/
def T (n k : ℕ) : ℕ :=
  if k = n then n + 1
  else if _h : k < n then ∑ j : Fin n, T (n - 1) j * T j k
  else 0
termination_by n
decreasing_by all_goals omega

/-- The polynomials of the conjecture: `P n 0 = 1`, `P n n = x^n`, `P n k = 0` for `k > n`, and
`P n k = P n (k-1) + (k+1) * P (n-1) k` for `0 < k < n`. -/
noncomputable def P : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
      if k = n then Polynomial.X ^ (n + 1)
      else if k < n then P (n + 1) k + Polynomial.C ((k : ℤ) + 2) * P n (k + 1)
      else 0

theorem main : ∀ n : ℕ,
    ∑ k ∈ Finset.range (n + 1), Polynomial.C (T n k : ℤ) * Polynomial.X ^ k = P (n + 1) n := by
  sorry

end OMA.S_oeis_a102086
