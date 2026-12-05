import Mathlib

/-!
# OEIS A260965: representations of k - 3 + prime(n) as x_1 ... x_k + x_1 + ... + x_k

Source: https://oeis.org/A260965
Credit: Sudharsan Rajendiran

A260965(n) is the smallest number `r ≥ 3` such that for every `k ≥ r` the number `k - 3 + prime(n)`
can be represented in the form `x_1 * ... * x_k + x_1 + ... + x_k` with `1 ≤ x_1 ≤ ... ≤ x_k`, or
`a(n) = 0` if there is no such `r`. Vladimir Shevelev (Aug 2015) conjectures that the sequence
contains only a finite number of zero terms.

Conventions: `prime n` is the `n`-th prime with `prime 1 = 2`, i.e. `Nat.nth Nat.Prime (n - 1)`;
the offset is 1. A representation with `k` parts is a monotone `x : Fin k → ℕ` with all entries at
least 1. Since `k ≥ 3`, the natural-number expression `k - 3 + prime n` involves no truncation.
-/

namespace OMA.S_oeis_a260965

/-- The `n`-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- `m` is of the form `x_1 * ... * x_k + x_1 + ... + x_k` with `1 ≤ x_1 ≤ ... ≤ x_k`. -/
def Rep (k m : ℕ) : Prop :=
  ∃ x : Fin k → ℕ, Monotone x ∧ (∀ i, 1 ≤ x i) ∧ ∏ i, x i + ∑ i, x i = m

open Classical in
/-- A260965(n): the least `r ≥ 3` such that `k - 3 + prime n` is representable for all `k ≥ r`,
or `0` if there is none. -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ r, 3 ≤ r ∧ ∀ k, r ≤ k → Rep k (k - 3 + prime n) then Nat.find h else 0

/-- Only finitely many terms are zero. -/
theorem main : {n : ℕ | 1 ≤ n ∧ a n = 0}.Finite := by
  sorry

end OMA.S_oeis_a260965
