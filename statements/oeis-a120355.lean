import Mathlib

/-!
# OEIS A120355

Source: https://oeis.org/A120355
Credit: @saques

A120355: `a(n) = min{k > 0 : the n-th convergent to e equals m/k! for some m}` (offset 0).
Data: 1, 1, 3, 4, 7, 8, 13, 71, 31, 67, 13, 89, 83, 18089, …

Conjecture (Chai Wah Wu, Feb 25 2026): for `n > 5`, `a(n) = A006530(A007677(n))`, the largest
prime factor of the denominator of the `n`-th convergent to `e`.

## Formalization notes

* The convergents of `e` are those of its regular (simple) continued fraction, Mathlib's
  `GenContFract.of (Real.exp 1)`: the `n`-th convergent is `.convs n` and its denominator
  (A007677) is `.dens n`, indexed from `0` (the `0`-th convergent is `2/1`), matching the
  OEIS offset. For a regular continued fraction the convergent denominators are positive
  integers and each convergent `p/q` is in lowest terms, so `.dens n` is the reduced
  denominator; the theorem asks for a natural number `d` equal to it.
* `m` ranges over the integers (the convergents are positive, so this is the same as natural `m`).
* `A006530(d)`, the greatest prime factor of `d` (with `A006530(1) = 1`), is written
  `max 1 ((Nat.primeFactors d).sup id)`; for `n > 5` the denominators exceed `1`, so the `max 1`
  only matters to match the OEIS convention.
-/

namespace OMA.S_oeis_a120355

open Nat

/-- The regular continued fraction of `e`. -/
noncomputable def eCF : GenContFract ℝ := GenContFract.of (Real.exp 1)

/-- `a(n)`: the least `k > 0` such that the `n`-th convergent to `e` equals `m / k!`
for some integer `m`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∃ m : ℤ, eCF.convs n = (m : ℝ) / (k ! : ℝ)}

/-- Greatest prime factor (A006530), with value `1` at `1`. -/
def gpf (d : ℕ) : ℕ := max 1 ((Nat.primeFactors d).sup id)

/-- Conjecture: for `n > 5`, `a(n)` is the greatest prime factor of the denominator of the
`n`-th convergent to `e`. -/
theorem main : ∀ n : ℕ, 5 < n → ∃ d : ℕ, eCF.dens n = (d : ℝ) ∧ a n = gpf d := by
  sorry

end OMA.S_oeis_a120355
