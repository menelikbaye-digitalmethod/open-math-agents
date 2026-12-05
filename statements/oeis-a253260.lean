import Mathlib

/-!
# OEIS A253260: Brazilian squares

Source: https://oeis.org/A253260
Credit: Sudharsan Rajendiran

A253260 (offset 1; data 16, 36, 64, 81, 100, 121, 144, ...) lists the Brazilian squares, i.e. the
squares that are Brazilian numbers (A125134): numbers `n` such that there is a base `b` with
`1 < b < n - 1` in which `n` has all digits equal. Dimitris Valianatos conjectured (Feb 27 2019) that,
with `r(n) = (a(n) - 1)/(a(n) + 1)`, the product `Product_{n>=1} r(n)` equals
`(150 Pi)/(61 sinh(Pi)) = 0.668923905...`.

Conventions: the base-`b` digits are `Nat.digits b n` (little-endian), whose first entry is
`n % b`; all digits equal is `∀ d ∈ Nat.digits b n, d = n % b`. The terms are listed in increasing
order, `a n = Nat.nth (fun m => IsSquare m ∧ Brazilian m) (n - 1)` for `n ≥ 1` (the set is infinite,
e.g. it contains every even square `> 4`). The infinite product is the limit of the partial products
over `n = 1, ..., N` as `N → ∞`, computed in `ℝ`.
-/

namespace OMA.S_oeis_a253260

/-- `n` is a Brazilian number (A125134): `n` has all digits equal in some base `b`, `1 < b < n - 1`. -/
def Brazilian (n : ℕ) : Prop :=
  ∃ b : ℕ, 1 < b ∧ b < n - 1 ∧ ∀ d ∈ Nat.digits b n, d = n % b

/-- A253260(n): the n-th Brazilian square (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun m => IsSquare m ∧ Brazilian m) (n - 1)

open Filter Topology in
theorem main :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.Icc 1 N, (((a n : ℝ) - 1) / ((a n : ℝ) + 1))) atTop
      (𝓝 (150 * Real.pi / (61 * Real.sinh Real.pi))) := by
  sorry

end OMA.S_oeis_a253260
