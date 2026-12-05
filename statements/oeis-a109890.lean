import Mathlib

/-!
# OEIS A109890: smallest new divisor or multiple of the sum of the previous terms

Source: https://oeis.org/A109890
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(1) = 1`; for `n > 1`, `a(n)` is the smallest number not already present which is a divisor
or a multiple of `a(1) + … + a(n-1)`. The sequence starts
`1, 2, 3, 6, 4, 8, 12, 9, 5, 10, 15, 25, 20, 24, 16, 32, 48, 30, 18, 36, 27, 13, 7, 53, …`.
The entry states: conjectured to be a rearrangement of the natural numbers.

Conventions:
* The terms are positive integers (offset 1, `a(1) = 1`), so the candidates are the `m ≥ 1`
  (otherwise `0`, a multiple of every number, would always be the smallest candidate), and a
  rearrangement of the natural numbers means a permutation of the positive integers.
* The sequence is pinned down by `IsA109890 a`: `a 1 = 1` and, for `n ≥ 2`, `a n` is the least
  `m ≥ 1` outside `{a 1, …, a (n-1)}` with `m ∣ s` or `s ∣ m`, where `s = a 1 + … + a (n-1)`. The
  values `a 0` (outside the offset) are unconstrained. Such a sequence exists and is unique:
  `s` itself is never yet present for `n ≥ 3` (it exceeds every earlier term), and for `n = 2`
  every `m` qualifies since `s = 1`, so the least candidate always exists.
* Every sequence built this way is injective on `n ≥ 1` by construction, so being a
  rearrangement amounts to every positive integer occurring as a term, which is `main`.
-/

namespace OMA.S_oeis_a109890

/-- The sum `a 1 + … + a (n-1)` of the terms before `a n`. -/
def prevSum (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 1 n, a i

/-- `a` is A109890: `a 1 = 1` and, for `n ≥ 2`, `a n` is the least `m ≥ 1` not among
`a 1, …, a (n-1)` that divides or is a multiple of `a 1 + … + a (n-1)`. -/
def IsA109890 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n, 2 ≤ n →
    IsLeast {m : ℕ | 1 ≤ m ∧ (∀ i ∈ Finset.Ico 1 n, a i ≠ m) ∧
      (m ∣ prevSum a n ∨ prevSum a n ∣ m)} (a n)

/-- The conjecture stated in the entry: A109890 is a rearrangement of the positive integers,
i.e. every positive integer occurs as a term. -/
theorem main : ∀ a : ℕ → ℕ, IsA109890 a → ∀ m : ℕ, 1 ≤ m → ∃ n, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a109890
