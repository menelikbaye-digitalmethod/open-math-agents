import Mathlib

/-!
# OEIS A088618: odd numbers arranged so that every concatenation of consecutive terms is composite

Source: https://oeis.org/A088618
Credit: Sudharsan Rajendiran

A088618 is the rearrangement of the odd numbers `1, 5, 13, 3, 15, 9, 17, 7, ...` in which every
concatenation of at least two (consecutive) terms is composite. The entry conjectures that the
sequence is infinite and that every odd number is a member.

Conventions: the sequence is the greedy one: each new term is the least odd number not used before
such that every concatenation of two or more consecutive terms ending with it is not prime (all these
concatenations are larger than 1, so this means composite). This reproduces all 66 listed terms,
starting from the empty list. `cat x y` is the decimal concatenation of `x` and `y`; `catList l`
concatenates the entries of `l` in order. The offset is 1: `a n` is the `n`-th term for `n >= 1`.
The statement says that a next term always exists (the sequence is infinite) and that every odd
number occurs.
-/

namespace OMA.S_oeis_a088618

/-- Decimal concatenation of `x` and `y`. -/
def cat (x y : ℕ) : ℕ := x * 10 ^ (Nat.digits 10 y).length + y

/-- Decimal concatenation of the entries of a list, in order. -/
def catList (l : List ℕ) : ℕ := l.foldl cat 0

/-- Candidates for the next term after the list `l` (oldest term first): odd numbers not in `l`
such that each concatenation of a nonempty suffix of `l` followed by `m` is not prime. -/
def cands (l : List ℕ) : Set ℕ :=
  {m | Odd m ∧ m ∉ l ∧ ∀ j < l.length, ¬ (catList (l.drop j ++ [m])).Prime}

/-- The first `k` terms, built greedily. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf (cands (terms k))]

/-- A088618(n), for `n >= 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main :
    (∀ k, (cands (terms k)).Nonempty) ∧ ∀ m : ℕ, Odd m → ∃ n, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a088618
