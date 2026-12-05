import Mathlib

/-!
# OEIS A373860: EKG-like sequence sharing a factor with the previous term of the same parity

Source: https://oeis.org/A373860
Credit: Sudharsan Rajendiran

A373860: a(n) = n for n <= 4; for n > 4, a(n) is the smallest unused positive number that shares a
factor with the most recently appearing even term before a(n-1) if a(n-1) is even, or with the
most recently appearing odd term before a(n-1) if a(n-1) is odd (following the Python program of
Michael S. Branicky in the entry). The entry (June 2024) states that the fixed points are 1, 2, 3, 4, 16, 32, 124 and it is likely that no more exist, and
that the sequence is conjectured to be a permutation of the positive integers. We state both.

Conventions: `terms k` is the list of the first `k + 4` terms, newest first
(`terms 0 = [4, 3, 2, 1]`). For a list `l`, `partner l` is the most recent entry of `l.tail` with
the same parity as `l.head` (default 0, never used). `next l` is the least positive `m` not in `l`
with `1 < gcd m (partner l)` (it always exists). `a n` (offset 1) reads the `n`-th term; `a 0`
is junk and excluded from the statement.
-/

namespace OMA.S_oeis_a373860

/-- The most recent earlier term with the same parity as the newest term. -/
def partner (l : List ℕ) : ℕ :=
  (l.tail.find? fun x => x % 2 == l.headD 0 % 2).getD 0

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (partner l)}

/-- The first `k + 4` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [4, 3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A373860(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} ∧
      {n | 1 ≤ n ∧ a n = n} = ({1, 2, 3, 4, 16, 32, 124} : Set ℕ) := by
  sorry

end OMA.S_oeis_a373860
