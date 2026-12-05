import Mathlib

/-!
# A113413: Schulte's formula for the Riordan array of coordination sequences

Source: https://oeis.org/A113413
Credit: @ivillar

Status: open conjecture (Werner Schulte, Oct 31 2022).

A113413 (offset 0): the Riordan array ((1+x)/(1-x), x(1+x)/(1-x)), read by rows (0 <= k <= n);
data 1, 2, 1, 2, 4, 1, 2, 8, 6, 1, 2, 12, 18, 8, 1, ... The entry gives (Paul Barry, Nov 13 2005)
T(n, k) = D(n, k) + D(n-1, k) where D(n, k) = Sum_{j=0..n-k} C(n-k, j)*C(k, j)*2^j = A008288(n, k)
(the Delannoy numbers, which vanish for n < k, in particular for n = -1); this formula is used here
as the definition of T.

A137513 (offset 1): triangle read by rows of the coefficients of the Mittag-Leffler polynomials
M(n, t), with e.g.f. ((1+x)/(1-x))^t; the entry gives (Peter Bala) M(0, t) = 1 and
M(n, t) = (n-1)! * Sum_{k=1..n} k*2^k*binomial(n, k)*binomial(t, k) for n >= 1, which is used
here as the definition. With the offset 1 of the entry, row r and column c (r, c >= 1) of the
triangle hold the coefficient of t^(c-1) in M(r-1, t) (rows {1}, {0, 2}, {0, 0, 4}, {0, 4, 0, 8},
...). As polynomials in t, binomial(t, k) = descPochhammer(t, k)/k!.

Conjecture (Werner Schulte, Oct 31 2022): T(n, k) = (Sum_{i=2..k+2} A137513(k+2, i) * (n-k)^(i-2))
/ (k!) for 0 <= k < n.
-/

namespace OMA.S_oeis_a113413

open Polynomial

/-- The Delannoy numbers D(n, k) = A008288(n, k), zero for n < k. -/
def D (n k : ℕ) : ℕ :=
  if k ≤ n then ∑ j ∈ Finset.range (n - k + 1), (n - k).choose j * k.choose j * 2 ^ j else 0

/-- A113413: T(n, k) = D(n, k) + D(n-1, k), with D(-1, k) = 0. -/
def T (n k : ℕ) : ℕ := D n k + if n = 0 then 0 else D (n - 1) k

/-- The Mittag-Leffler polynomials M(n, t). -/
noncomputable def M (n : ℕ) : ℚ[X] :=
  if n = 0 then 1 else
    ∑ k ∈ Finset.Icc 1 n,
      C (((n - 1).factorial * k * 2 ^ k * n.choose k : ℕ) / (k.factorial : ℚ)) * descPochhammer ℚ k

/-- A137513 as a triangle with rows and columns indexed from 1. -/
noncomputable def A137513 (r c : ℕ) : ℚ := (M (r - 1)).coeff (c - 1)

/-- Schulte's formula for A113413. -/
theorem main : ∀ n k : ℕ, k < n →
    (T n k : ℚ) = (∑ i ∈ Finset.Icc 2 (k + 2), A137513 (k + 2) i * ((n - k : ℕ) : ℚ) ^ (i - 2)) /
      (k.factorial : ℚ) := by
  sorry

end OMA.S_oeis_a113413
