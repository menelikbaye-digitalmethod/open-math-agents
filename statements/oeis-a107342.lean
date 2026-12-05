import Mathlib

/-!
# A107342: Semiprimes with semiprime digits (digits 4, 6, 9 only).

Source: https://oeis.org/A107342
Credit: @jsnider3

Formalizes the conjecture recorded in OEIS A107342 by Charles R Greathouse IV, Nov 12 2021:
Conjecture: almost all terms (asymptotic density 1) end with 9 and have either 3k+1 or 3k+2
occurrences of the digit 4 for some nonnegative k.

Conventions:
* The sequence has offset 1 (data: 4, 6, 9, 46, 49, 69, 94, 446, 466, 469, 649, 669, 694, ...).
* A semiprime (A001358) is a natural number with bigomega(n) = 2, encoded as
  `n.primeFactorsList.length = 2` (equivalently `n = p * q` for primes `p, q`, not necessarily
  distinct; this excludes 0 and 1).
* `IsTerm n` holds iff `n` is a semiprime and every base-10 digit in `Nat.digits 10 n` is 4, 6,
  or 9.
* `Good n` holds iff `n` ends with 9 (`n % 10 = 9`) and the number of occurrences of digit 4 in
  `Nat.digits 10 n` is congruent to 1 or 2 mod 3 (equivalently `3k + 1` or `3k + 2` for some
  `k : ℕ`, i.e., `count 4 % 3 ≠ 0`).
* `almost all terms (asymptotic density 1)` is rendered as the relative asymptotic density
  `#{1 <= n <= N : IsTerm n ∧ Good n} / #{1 <= n <= N : IsTerm n} -> 1` as `N -> infinity` in `ℝ`.
  Because `4` is a term not satisfying `Good`, this limit equals 1 only if A107342 is infinite,
  and in that case it is equivalent to the index-based limit over the first m terms.
-/

namespace OMA.S_oeis_a107342

/-- `n` is a term of A107342: a semiprime whose base-10 digits are all in {4, 6, 9}. -/
abbrev IsTerm (n : ℕ) : Prop :=
  n.primeFactorsList.length = 2 ∧ ∀ d ∈ Nat.digits 10 n, d = 4 ∨ d = 6 ∨ d = 9

/-- `n` ends with 9 and has `3k + 1` or `3k + 2` occurrences of the digit 4 (i.e. count not div by 3). -/
abbrev Good (n : ℕ) : Prop :=
  n % 10 = 9 ∧ (Nat.digits 10 n).count 4 % 3 ≠ 0

/-- Number of terms of A107342 in [1, N]. -/
def countTerms (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => IsTerm n)).card

/-- Number of terms of A107342 in [1, N] satisfying `Good`. -/
def countGood (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => IsTerm n ∧ Good n)).card

/-- The conjecture recorded in A107342: almost all terms satisfy `Good` (asymptotic density 1). -/
theorem main :
    Filter.Tendsto (fun N : ℕ => (countGood N : ℝ) / (countTerms N : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a107342
