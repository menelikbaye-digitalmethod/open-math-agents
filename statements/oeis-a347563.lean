import Mathlib

/-!
# A347563: Binomial complement triangle, T(n,k) = LCM(1,...,n)/binomial(n,k) for 0 <= k <= n, a(0) = T(0,0) = 0, read by rows.

Source: https://oeis.org/A347563
Credit: @xor2k

Conjecture in the comment section of A347563 (unsigned, hence by the author of the entry):
  Conjecture: For all n, T(n,0) mod A213999(n-1,n-1) = 0, and T(n,k+1) mod A213999(n,k) = 0
  for 0 <= k <= n-1 (computed and verified for rows = 0..2000).
Both claims of the sentence are stated, as one conjunction.

Conventions:
* `L n` is lcm(1,...,n) (A003418; L 0 = 1, the empty lcm).
* `T n k` is the triangle of A347563 (offset 0, rows n ≥ 0, 0 ≤ k ≤ n): T(0,0) = 0 as the name
  of the entry prescribes, and T(n,k) = lcm(1..n)/binomial(n,k) for n ≥ 1. The division is the
  division of ℕ; it is exact (binomial(n,k) divides lcm(1..n)), which is part of what a proof
  has to establish. Outside the triangle (k > n ≥ 1) the Lean value is the junk value 0; it is
  never used in `main`.
* `pf n k` is the triangle of fractions of A213999/A213998, by the definition of A213999 and its
  Mathematica program: pf(n,0) = 1, pf(n,n) = 1/(n+1), and pf(n,k) = pf(n-1,k) + pf(n-1,k-1)
  for 0 < k < n. Outside the triangle (k > n) the Lean value is whatever the recursion gives;
  it is never used in `main`. `A n k` is A213999(n,k), the denominator of pf(n,k) in lowest
  terms.
* Range of the first claim: A213999(n-1,n-1) does not exist for n = 0, so the first claim is
  stated for n ≥ 1. The second claim is stated for all n ≥ 0 and 0 ≤ k ≤ n-1, i.e. k < n (for
  n = 0 the range of k is empty). `x mod y = 0` is stated literally with `%` on ℕ.

Numerical check: a Python copy of the definitions gives
T: 0, 1, 1, 2, 1, 2, 6, 2, 2, 6, 12, 3, 2, 3, 12, 60, 12, 6, 6, 12, 60, 60, 10, 4, 3, 4, 10, 60,
420, 60, 20, 12, 12, 20, 60, 420, 840, 105, 30, 15, ... (compared with DATA of A347563: identical
for all 55 terms), and
A: 1, 1, 2, 1, 2, 3, 1, 2, 6, 4, 1, 2, 3, 12, 5, 1, 2, 6, 12, 60, 6, 1, 2, 3, 4, 10, 20, 7, 1, 2,
6, 12, 20, 20, 140, 8, ... (compared with DATA of A213999: identical for all 78 terms). Both
claims were checked with exact rationals for all rows n < 120.
-/

namespace OMA.S_oeis_a347563

/-- A003418: lcm(1, ..., n). -/
def L (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

/-- A347563: T(0,0) = 0 and T(n,k) = lcm(1..n)/binomial(n,k) for n ≥ 1, 0 ≤ k ≤ n. -/
def T (n k : ℕ) : ℕ := if n = 0 then 0 else L n / n.choose k

/-- The triangle of fractions of A213999: pf(n,0) = 1, pf(n,n) = 1/(n+1),
pf(n,k) = pf(n-1,k) + pf(n-1,k-1) for 0 < k < n. -/
def pf : ℕ → ℕ → ℚ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => if k = n then 1 / ((n : ℚ) + 2) else pf n (k + 1) + pf n k

/-- A213999(n,k): the denominator of pf(n,k). -/
def A (n k : ℕ) : ℕ := (pf n k).den

/-- The conjecture: A213999(n-1,n-1) divides T(n,0) for n ≥ 1, and A213999(n,k) divides
T(n,k+1) for 0 ≤ k ≤ n-1. -/
theorem main : (∀ n : ℕ, 1 ≤ n → T n 0 % A (n - 1) (n - 1) = 0) ∧
    (∀ n k : ℕ, k < n → T n (k + 1) % A n k = 0) := by
  sorry

end OMA.S_oeis_a347563
