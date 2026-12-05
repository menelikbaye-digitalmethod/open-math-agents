import Mathlib

/-!
# OEIS A350085: smallest totient k > 1 with A007617(n)*k a nontotient

Source: https://oeis.org/A350085
Credit: Sudharsan Rajendiran

A350085(n) is the smallest totient number `k > 1` such that `A007617(n) * k` is a nontotient number,
or 0 if no such number exists. Here A007617 lists the positive nontotients (positive integers not in
the range of Euler's `φ`): 3, 5, 7, 9, 11, 13, 14, ... The OEIS entry conjectures that
`a(n) ≠ 0` for all `n`. (A second, less precisely specified conjecture of the entry about which
totients appear is not stated here.)

Conventions: `k` is a totient number when `∃ x, φ x = k`; A007617(n) is
`Nat.nth IsNontotient (n - 1)` for `n ≥ 1`. Since `sInf ∅ = 0` and every element of the set is
`> 1`, `a n = 0` exactly when no such `k` exists, matching the OEIS convention.
-/

namespace OMA.S_oeis_a350085

/-- `k` is a totient number: `k` is a value of Euler's totient function. -/
def IsTotient (k : ℕ) : Prop := ∃ x : ℕ, Nat.totient x = k

/-- `m` is a positive nontotient. -/
def IsNontotient (m : ℕ) : Prop := 1 ≤ m ∧ ¬ IsTotient m

/-- A007617(n) for `n ≥ 1`: the `n`-th positive nontotient. -/
noncomputable def A007617 (n : ℕ) : ℕ := Nat.nth IsNontotient (n - 1)

/-- A350085(n): the smallest totient `k > 1` with `A007617(n) * k` a nontotient, or `0` if none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 < k ∧ IsTotient k ∧ ¬ IsTotient (A007617 n * k)}

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a350085
