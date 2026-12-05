import Mathlib

/-!
# OEIS A065657: r-digit minimizers of |k/phi(k) - golden ratio|

Source: https://oeis.org/A065657
Credit: Sudharsan Rajendiran

A065657 lists the numbers `m` that minimize `|k / EulerPhi(k) - φ|` (`φ` the golden ratio) when `k`
runs over all the numbers with the same number of digits as `m`. Joseph L. Pe (Dec 03 2001) observed
that for `r = 1, ..., 5` all `r`-digit terms share the same set of prime factors and that all listed
terms are multiples of 3, and conjectured that these properties hold in general.

Conventions: the `r`-digit numbers (`r ≥ 1`) are `10^(r-1) ≤ k < 10^r`; `M r` is the set of
`r`-digit minimizers, with the quotient computed in `ℝ`. The conjecture is stated as: for every
`r ≥ 1`, any two elements of `M r` have the same set of prime factors, and every element of `M r`
is divisible by 3.
-/

namespace OMA.S_oeis_a065657

/-- The distance `|k / φ(k) - golden ratio|`. -/
noncomputable def dist (k : ℕ) : ℝ := |(k : ℝ) / (Nat.totient k : ℝ) - Real.goldenRatio|

/-- The set of `r`-digit numbers `m` minimizing `dist` among all `r`-digit numbers: the terms of
A065657 with `r` digits. -/
def M (r : ℕ) : Set ℕ :=
  {m | 10 ^ (r - 1) ≤ m ∧ m < 10 ^ r ∧
    ∀ k : ℕ, 10 ^ (r - 1) ≤ k → k < 10 ^ r → dist m ≤ dist k}

/-- Conjecture: for each number of digits `r ≥ 1`, all `r`-digit terms have the same prime factors,
and every term is a multiple of 3. -/
theorem main : ∀ r : ℕ, 1 ≤ r →
    (∀ m ∈ M r, ∀ m' ∈ M r, m.primeFactors = m'.primeFactors) ∧ (∀ m ∈ M r, 3 ∣ m) := by
  sorry

end OMA.S_oeis_a065657
