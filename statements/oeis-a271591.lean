import Mathlib

/-!
# A271591: Second most significant bit of the tribonacci number A000073(n).

Source: https://oeis.org/A271591
Credit: @xor2k

Comment in A271591 (unsigned, i.e. by the author of the entry):
  It is conjectured that after the first two 0's, the number of consecutive 0's is only 4 or 5,
  and the number of consecutive 1's is only 3 or 4 (tested up to n=10^4).
The next sentence of the comment (The sequence looks quasiperiodic (or with a very long true
period if any)) is an informal remark without a precise claim and is not part of the statement.

Conventions:
* `T` is A000073 (offset 0): T(0) = T(1) = 0, T(2) = 1, T(n) = T(n-1) + T(n-2) + T(n-3).
* A271591 has offset 4. For n ≥ 4 we have T(n) ≥ 2, the binary expansion of T(n) has
  Nat.log 2 (T n) + 1 digits, and the second most significant one is the digit at position
  Nat.log 2 (T n) - 1 (positions counted from 0 at the least significant digit), which is
  `a n = T n / 2 ^ (Nat.log 2 (T n) - 1) % 2`. Only the values a(n), n ≥ 4, are used.
* The first two 0's are a(4) = a(5) = 0, and a(6) = 1; this is stated as the first part of `main`,
  so the terms after the first two 0's are exactly a(n), n ≥ 6, and a run begins at n = 6.
* Runs: a run (maximal block of equal consecutive terms) begins at an index i ≥ 6 exactly when
  a(i-1) ≠ a(i) (for i = 6 this holds, and the block starting at 6 is not anchored artificially:
  it is also maximal in the whole sequence). For every such i the statement gives the length L of
  the run: a(i) = a(i+1) = ... = a(i+L-1) and a(i+L) ≠ a(i); L is 4 or 5 if the common value is 0,
  and L is 3 or 4 if it is 1. In particular every run is finite. Every index n ≥ 6 lies in
  exactly one such run, so this covers all runs after the first two 0's; equivalently, for every
  maximal interval [i, j] of indices ≥ 6 on which a is constant, j - i + 1 is in {4, 5} for the
  value 0 and in {3, 4} for the value 1.

Numerical check: a Python copy of the definition gives, for n = 4, 5, ...,
0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0,
0, 1, 1, 1, 1, 0, 0; compared with DATA: identical for the first 40 terms (and for all 111 terms
of the entry). The run claim was tested for 6 ≤ i < 2900.
-/

namespace OMA.S_oeis_a271591

/-- A000073, the tribonacci numbers (offset 0): 0, 0, 1, 1, 2, 4, 7, 13, 24, 44, ... -/
def T : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | (n + 3) => T (n + 2) + T (n + 1) + T n

/-- A271591 (offset 4): the second most significant binary digit of T(n). -/
def a (n : ℕ) : ℕ := T n / 2 ^ (Nat.log 2 (T n) - 1) % 2

/-- After the first two 0's (a(4), a(5)), every run of 0's has length 4 or 5 and every run of 1's
has length 3 or 4. -/
theorem main : a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 1 ∧
    ∀ i : ℕ, 6 ≤ i → a (i - 1) ≠ a i →
      ∃ L : ℕ, (∀ j : ℕ, j < L → a (i + j) = a i) ∧ a (i + L) ≠ a i ∧
        ((a i = 0 ∧ (L = 4 ∨ L = 5)) ∨ (a i = 1 ∧ (L = 3 ∨ L = 4))) := by
  sorry

end OMA.S_oeis_a271591
