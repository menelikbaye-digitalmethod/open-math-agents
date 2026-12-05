import Mathlib

/-!
# A360635: a(n) is the smallest nonnegative integer that satisfies p(a(n)+1) - p(a(n)) >= n,
where p denotes the number partition function.

Source: https://oeis.org/A360635
Credit: @Squee451

Data (offset 0): 0, 1, 3, 5, 5, 7, 7, 7, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 11, 12, ...

Conjecture (in the entry's comments; the entry is by Stefano Spezia, Feb 14 2023): except for the
values 2, 4 and 6, this sequence includes all the nonnegative integers.

Conventions.
* `p n` is the number of partitions of `n` (Mathlib's `Nat.Partition n`), with `p 0 = 1`.
* "`m` is a value of the sequence" means: for some `n ≥ 0`, `m` is the least `k` with
  `p(k+1) - p(k) ≥ n`, written without subtraction as `p k + n ≤ p (k+1)`.
* The statement is the full description of the set of values: `m` is a value if and only if
  `m` is not 2, 4 or 6. (For example `a(0) = 0`, `a(1) = 1`, `a(2) = 3`, `a(3) = a(4) = 5`:
  the differences `p(k+1) - p(k)` for k = 0, 1, 2, ... are 0, 1, 1, 2, 2, 4, 4, 7, 8, ...)
-/

namespace OMA.S_oeis_a360635

/-- The number of partitions of `n`. -/
def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

theorem main : ∀ m : ℕ,
    (∃ n : ℕ, IsLeast {k : ℕ | p k + n ≤ p (k + 1)} m) ↔ (m ≠ 2 ∧ m ≠ 4 ∧ m ≠ 6) := by
  sorry

end OMA.S_oeis_a360635
