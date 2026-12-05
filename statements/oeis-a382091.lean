import Mathlib

/-!
# OEIS A382091: an EKG-like sequence with a prime race constraint

Source: https://oeis.org/A382091
Credit: Sudharsan Rajendiran

A382091 (offset 1): a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest unused positive number such
that a(n) shares a factor with a(n-1) while the total number of prime terms of the form 4k+1 is
never less than those of the form 4k+3. The OEIS entry states that the sequence is conjectured to be
a permutation of the positive integers; we state this conjecture.

Conventions: `terms k` is the list `[a (k+2), ..., a 2, a 1]` (newest first), so `terms 0 = [2, 1]`.
The next term after the list `l` is the least `m > 0` not in `l` with `gcd m (head of l) > 1` such
that, in `m :: l`, the number of primes `≡ 3 (mod 4)` does not exceed the number of primes
`≡ 1 (mod 4)`. `a n` is read off from the reversed list; `a 0` is a junk value outside the offset.
-/

namespace OMA.S_oeis_a382091

/-- Number of primes `≡ 1 (mod 4)` in a list. -/
def cnt1 (l : List ℕ) : ℕ := l.countP fun x => decide (x.Prime ∧ x % 4 = 1)

/-- Number of primes `≡ 3 (mod 4)` in a list. -/
def cnt3 (l : List ℕ) : ℕ := l.countP fun x => decide (x.Prime ∧ x % 4 = 3)

/-- The next term after the earlier terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0) ∧ cnt3 (m :: l) ≤ cnt1 (m :: l)}

/-- `terms k = [a (k+2), ..., a 1]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A382091(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a382091
