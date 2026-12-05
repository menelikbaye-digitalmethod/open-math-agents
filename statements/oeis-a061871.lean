import Mathlib

/-!
# A061871: |First digit - second digit + third digit - fourth digit ...| = 2.

Source: https://oeis.org/A061871
Credit: @jsnider3

Formalizes the conjecture recorded in OEIS A061871 (Charles R Greathouse IV, Jan 01 2026):
`Conjecture: a(n) ~ k*n sqrt(log n) for some k. Possibly the constant is sqrt(1650*Pi)/(18*sqrt(log(10))).`

Conventions:
* The sequence has offset 1 (data 2, 13, 20, 24, 31, 35, 42, 46, 53, 57, 64, 68, 75, 79, ...).
* `(Nat.digits 10 m).reverse` is the list of base-10 digits of `m` from most significant (first
  digit) to least significant. `altSum [d_0, d_1, d_2, ...]` computes `d_0 - d_1 + d_2 - ...`
  in `ℤ`.
* `IsTerm m` requires `0 < m` and `|altSum (Nat.digits 10 m).reverse| = 2`. The set of terms is
  infinite (for example, `2 * 10 ^ r` satisfies `IsTerm` for all `r`).
* Since `Nat.nth` is 0-indexed, `a n := Nat.nth IsTerm (n - 1)` is the n-th term for `n >= 1`
  (`a 0 = 2` is a junk value outside the offset and does not affect limits along `Filter.atTop`).
* Only the conjectured asymptotic `a(n) ~ k * n * sqrt(log n)` for some positive real `k` is
  formalized; the speculative remark `Possibly the constant is sqrt(1650*Pi)/(18*sqrt(log(10)))`
  is not asserted.
* `log` is the natural logarithm `Real.log`, and `a(n) ~ k * n * sqrt(log n)` is stated as
  `Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (k * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) Filter.atTop (nhds 1)`.
-/

namespace OMA.S_oeis_a061871

/-- Alternating sum `d_0 - d_1 + d_2 - ...` of a list of natural numbers, computed in `ℤ`. -/
def altSum : List ℕ → ℤ
  | [] => 0
  | d :: ds => (d : ℤ) - altSum ds

/-- Predicate for membership in A061871: positive integers whose alternating decimal digit sum
has absolute value 2. -/
def IsTerm (m : ℕ) : Prop :=
  0 < m ∧ |altSum (Nat.digits 10 m).reverse| = 2

/-- The n-th term of A061871 (offset 1; `a 0` is a junk value). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth IsTerm (n - 1)

/-- The conjecture recorded in A061871. -/
theorem main :
    ∃ k : ℝ, 0 < k ∧
      Filter.Tendsto
        (fun n : ℕ => (a n : ℝ) / (k * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))))
        Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a061871
