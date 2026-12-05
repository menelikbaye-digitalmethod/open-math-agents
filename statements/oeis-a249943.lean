import Mathlib

/-!
# OEIS A249943: first time the numbers 1..n have all appeared in the Yellowstone permutation

Source: https://oeis.org/A249943
Credit: Sudharsan Rajendiran

A098550 (the Yellowstone permutation, offset 1): `a(1) = 1`, `a(2) = 2`, `a(3) = 3`, and for
`n > 3`, `a(n)` is the smallest number not already used which shares a factor with `a(n-2)` but has
no factor in common with `a(n-1)`. A249943(n) is the smallest `k` such that the numbers `1..n` appear
among `A098550(1), ..., A098550(k)`, or 0 if there is no such `k`. The entry notes that the
conjecture that all terms are positive is equivalent to the conjecture that A098550 is a
permutation of the positive integers, and the author conjectures that `a(n)/n ≤ a(19)/19 = 43/19`.
We state both: every term (for `n ≥ 1`) is positive, and `19 a(n) ≤ 43 n` for all `n ≥ 1`.

Conventions: the Yellowstone terms are kept as a list, newest first (`terms j` holds the first
`j + 3` terms); `y 0 = 0` is a placeholder. `b n` is `sInf` of the admissible `k`, which is 0 when
there is none, matching the convention of the entry.
-/

namespace OMA.S_oeis_a249943

/-- The Yellowstone term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.gcd m (l.getD 0 0) = 1 ∧ 1 < Nat.gcd m (l.getD 1 0)}

/-- The first `j + 3` terms of A098550, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | j + 1 => next (terms j) :: terms j

/-- A098550(n) for `n ≥ 1` (`y 0 = 0` is a placeholder). -/
noncomputable def y (n : ℕ) : ℕ := if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

/-- A249943(n): the least `k` with `{1, ..., n} ⊆ {y 1, ..., y k}`, or 0 if none. -/
noncomputable def b (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ y j = i}

theorem main : (∀ n : ℕ, 1 ≤ n → 0 < b n) ∧ (∀ n : ℕ, 1 ≤ n → 19 * b n ≤ 43 * n) := by
  sorry

end OMA.S_oeis_a249943
