import Mathlib

/-!
# OEIS A351497: share a factor with the second largest previous term, not with the largest

Source: https://oeis.org/A351497
Credit: Sudharsan Rajendiran

A351497 is the lexicographically earliest infinite sequence of distinct positive numbers such
that, for `n > 2`, `a(n)` has a common factor with the second largest previous term but not with
the largest previous term (offset 1; data 1, 2, 3, 4, 9, 8, 10, 21, 5, 16, ...). The entry (Scott
R. Shannon) conjectures that the sequence is a permutation of the positive integers.

Conventions: for `n = 3` the second largest previous term is `a(1) = 1`, which shares no factor
with anything, so the rule cannot apply there; as in the data, `a(1), a(2), a(3) = 1, 2, 3` are
taken as initial terms and the rule is imposed for `n > 3`. A candidate sequence is `c : ℕ → ℕ`
with `c k = a(k+1)` (0-indexed). `largest c k` and `second c k` are the largest and second largest
of `c 0, ..., c (k-1)`. `Valid c` says: the initial terms, all terms positive and pairwise
distinct, and the rule for every `k ≥ 3`. `LexLeast c` says no valid sequence is lexicographically
smaller. A lexicographically least valid sequence is unique, so the conjecture is: there is a
valid, lexicographically least sequence, and it is a bijection from `ℕ` onto the positive
integers. (Numerically the greedy construction reproduces the data and never gets stuck in the
first 20000 terms.)
-/

namespace OMA.S_oeis_a351497

/-- The largest of `c 0, ..., c (k-1)`. -/
def largest (c : ℕ → ℕ) (k : ℕ) : ℕ := (Finset.range k).sup c

/-- The second largest of `c 0, ..., c (k-1)` (for distinct terms). -/
def second (c : ℕ → ℕ) (k : ℕ) : ℕ :=
  (((Finset.range k).image c).erase (largest c k)).sup id

/-- Initial terms 1, 2, 3, distinct positive terms, and the rule from the 4th term on. -/
def Valid (c : ℕ → ℕ) : Prop :=
  c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 3 ∧ (∀ n, 0 < c n) ∧ Function.Injective c ∧
    ∀ k : ℕ, 3 ≤ k → 1 < Nat.gcd (c k) (second c k) ∧ Nat.Coprime (c k) (largest c k)

/-- No valid sequence is lexicographically smaller than `c`. -/
def LexLeast (c : ℕ → ℕ) : Prop :=
  ∀ d : ℕ → ℕ, Valid d → ¬ ∃ i, (∀ j < i, d j = c j) ∧ d i < c i

theorem main : ∃ c : ℕ → ℕ, Valid c ∧ LexLeast c ∧ Set.BijOn c Set.univ {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a351497
