import Mathlib

/-!
# OEIS A065941: T(n,k) = binomial(n-floor((k+1)/2), floor(k/2)). Triangle read by rows, for 0 <= k <= n.

Source: https://oeis.org/A065941
Credit: @YevhenDiachenko0

Comment of Gary W. Adamson (Aug 25 2019) in the entry: for odd N build the first row of the r-t table
by the doubling series mod N, starting from 1: each term is doubled mod N and, of the two choices
(for N = 11 after 4: 8 and -3), the one of smaller absolute value is picked; the row ends when the
trajectory produces a term already used. For N = 11 the row is (1, 2, 4, 3, 5). Conjecture: the
number of terms in the first row is equal to the entry of A003558 corresponding to N, that is the
least m > 0 with 2^m == +-1 (mod N), where N = 2n+1.
Conventions: the table in the comment starts at N = 3, so the claim is stated for odd N >= 3; the
number of terms of the row is the least k > 0 such that the k-th iterate of the step (0-indexed,
0-th iterate = 1) repeats an earlier iterate; A003558 is indexed here by N itself instead of n.
-/

namespace OMA.S_oeis_a065941

/-- One step of the doubling series mod `N`: double `x` modulo `N` and, of the two
representatives `2*x mod N` and `-(2*x) mod N`, pick the one of smaller absolute value. -/
def step (N x : ℕ) : ℕ := min (2 * x % N) (N - 2 * x % N)

/-- Number of terms of the first row `1, step 1, step (step 1), ...` of the r-t table for `N`:
the row ends when the trajectory produces a term already used, so its length is the least
`k > 0` such that the `k`-th iterate equals an earlier one. -/
noncomputable def firstRowLength (N : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∃ j < k, (step N)^[k] 1 = (step N)^[j] 1}

/-- The entry of A003558 corresponding to `N = 2*n + 1`: the least `m > 0` such that
`2^m ≡ ±1 (mod N)`. -/
noncomputable def A003558 (N : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ((N : ℤ) ∣ 2 ^ m - 1 ∨ (N : ℤ) ∣ 2 ^ m + 1)}

theorem main : ∀ N : ℕ, Odd N → 3 ≤ N → firstRowLength N = A003558 N := by
  sorry

end OMA.S_oeis_a065941
