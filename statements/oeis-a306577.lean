import Mathlib

/-!
# OEIS A306577: the last odd number before 1 in a Collatz trajectory is of the form (4^k - 1)/3

Source: https://oeis.org/A306577

A306577: "Last odd number reached by n before 1 through Collatz iteration, where a(n) = 1 when no
other odd number is reached, or -1 if 1 is never reached."

Comment in the entry: "Assuming the Collatz conjecture is true, every a(n) is defined. Each entry
in this sequence will be a member of A002450, as these are the odd numbers that result in powers
of 2."

Conventions.
* `T` is the Collatz map A006370 (`x / 2` for even `x`, `3 x + 1` for odd `x`).
* `a n` follows the NAME and the PARI program of the entry (`x = n; oddnum = 1; while x != 1: if x
  is odd then oddnum = x; x = T(x)`): if the trajectory of `n` reaches 1, let `s` be the first
  index with `T^s(n) = 1`; then `a n = lastOdd n s`, the last odd number among
  `T^0(n), ..., T^(s-1)(n)` (none of which is 1), and 1 if there is none. If 1 is never reached,
  `a n = -1`. Offset 1.
* `a` uses `Nat.find` and is not computable. The 34 DATA terms 1, 1, 5, 1, 5, 5, 5, 1, 5, 5, 5, 5,
  5, 5, 5, 1, 5, 5, 5, 5, 21, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 5, 5 were reproduced with `#eval`,
  taking for `s` the first `j < 1000` with `T^[j] n = 1` and evaluating `lastOdd n s`.
* A002450 is `(4^k - 1)/3` for `k ≥ 0` (0, 1, 5, 21, 85, ...); the division is exact.
* "Every a(n) is defined" is read as `a n ≠ -1`. The Collatz conjecture (every positive integer
  reaches 1) appears only as a hypothesis; the statement does not assert it.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a306577

/-- The Collatz map A006370. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- The last odd number among `T^0 n, ..., T^(s-1) n`, and `1` if there is none. -/
def lastOdd (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => if T^[s] n % 2 = 1 then T^[s] n else lastOdd n s

open Classical in
/-- A306577: the last odd number before the first occurrence of 1 in the trajectory of `n`
(1 if there is none), and `-1` if the trajectory never reaches 1. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ j : ℕ, T^[j] n = 1 then (lastOdd n (Nat.find h) : ℤ) else -1

/-- The Collatz conjecture: every positive integer reaches 1 under iteration of `T`. -/
def CollatzConjecture : Prop := ∀ n : ℕ, 1 ≤ n → ∃ j : ℕ, T^[j] n = 1

/-- Assuming the Collatz conjecture, every `a(n)` is defined and is a member of A002450. -/
theorem main : CollatzConjecture → ∀ n : ℕ, 1 ≤ n →
    a n ≠ -1 ∧ ∃ k : ℕ, a n = (((4 ^ k - 1) / 3 : ℕ) : ℤ) := by sorry

end OMA.S_oeis_a306577
