import Mathlib

/-!
# A269740: Index where A054683(n) appears in A270264.

Source: https://oeis.org/A269740
Credit: @rantech-za

Conjecture (OEIS A269740): the sequence is a permutation of the positive numbers excluding 2.
(Chai Wah Wu notes this is equivalent to Polignac's conjecture; that equivalence is not part of
the statement below.)

Definitions.
* A054683, offset 1: the numbers whose sum of decimal digits is even, `0, 2, 4, 6, 8, 11, ...`.
  Here `A054683 (k + 1) = Nat.nth (fun m => Even (digitSum m)) k`, so `Nat.nth ... 0 = 0`.
* A270264, offset 1: the lexicographically earliest sequence of distinct positive integers whose
  cumulative digit sums are the primes: `digitSum a(1) + ... + digitSum a(n) = prime(n)`.
  Terms `2, 1, 11, 20, 4, 101, 13, 110, 22, 6, 200, ...`. The terms are distinct (DATA has
  `a(3) = 11`, not `2`). Equivalently `a(n)` is the least positive integer not among
  `a(1), ..., a(n-1)` with digit sum `prime(n) - prime(n-1)` (with `prime(0) := 0`): such an
  integer always exists, as infinitely many integers have any given positive digit sum, so the
  greedy choice never gets stuck and gives the lexicographically earliest sequence.
  `terms n = [a(1), ..., a(n)]`.
* A269740, offset 1: an index in A270264. DATA starts `1, 5, 10, 25, 3, ...`, so `A269740(1) = 1`
  is the index of `A054683(2) = 2` (the term `A054683(1) = 0` never occurs in A270264 and is
  skipped). So `A269740(k)` is the index `i ≥ 1` with
  `A270264(i) = A054683(k + 1) = Nat.nth (fun m => Even (digitSum m)) k`.

The statement asserts that this index exists for every `k ≥ 1` (so that A269740 is defined
everywhere), and that `k ↦ A269740(k)` is a bijection from the positive integers onto the positive
integers other than `2`. Since the terms of A270264 are distinct, the index is unique when it
exists. Checked with a Python port of these definitions: it reproduces the A270264 b-file
(n = 1..10000), and, computing 40000 terms of A270264, every A269740 b-file entry for
n = 1..9022 (later entries are indices beyond 40000).
-/

namespace OMA.S_oeis_a269740

/-- Sum of the decimal digits. -/
def digitSum (m : ℕ) : ℕ := (Nat.digits 10 m).sum

/-- `p 0 = 0` and `p n` is the `n`-th prime for `n ≥ 1` (`p 1 = 2`). -/
noncomputable def p : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.nth Nat.Prime n

/-- `terms n = [a(1), ..., a(n)]` for A270264: each new term is the least positive integer not used
before whose digit sum is the next prime gap `p (n + 1) - p n`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => terms n ++
      [sInf {m : ℕ | 0 < m ∧ m ∉ terms n ∧ digitSum m = p (n + 1) - p n}]

/-- A270264, offset 1 (`a 0 = 0` is not used). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getLastD 0

/-- `A054683 (k + 1)`: the `k`-th (0-based) natural number with even digit sum. -/
noncomputable def evenDigitSum (k : ℕ) : ℕ := Nat.nth (fun m => Even (digitSum m)) k

theorem main :
    ∃ f : ℕ → ℕ, (∀ k : ℕ, 1 ≤ k → 1 ≤ f k ∧ a (f k) = evenDigitSum k) ∧
      Set.BijOn f {k : ℕ | 1 ≤ k} {n : ℕ | 1 ≤ n ∧ n ≠ 2} := by
  sorry

end OMA.S_oeis_a269740
