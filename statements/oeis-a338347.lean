import Mathlib

/-!
# A338347: a(n) = index k such that A338338(k) = n, or -1 if n does not appear in A338338.

Source: https://oeis.org/A338347 and https://oeis.org/A338338 (OEIS Foundation, CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

A338338 is the lexicographically earliest infinite sequence of distinct positive numbers such that
for any prime p, any run of consecutive multiples of p has length exactly 3. It begins
1, 2, 4, 6, 3, 9, 5, 10, 20, 8, 7, 14, 28, 12, ... The entry A338347 records:

  There is a strong conjecture that A338338 is a permutation of the positive integers. If that is
  true, this is the inverse permutation.

and A338338 itself states: Conjecture: This is a permutation of the positive integers. What is
stated here is that conjecture, in the form that makes A338347 well defined without the value -1:
every positive integer appears in A338338.

Reading of the source.
* Sequences are indexed from 0 here, so `s i` is the term `a(i + 1)` of the entry.
* A run of consecutive multiples of `p` is a maximal block of consecutive terms divisible by `p`.
  The condition is that every term divisible by `p` lies in such a block of exactly three terms:
  three consecutive terms divisible by `p`, preceded (if not at the start) and followed by terms
  not divisible by `p`.
* Lexicographically earliest: among all infinite sequences with these properties, the one that is
  smallest in the lexicographic order, that is, at the first index where it differs from any
  other such sequence it has the smaller term. The statement is made for every sequence with
  this minimality property (there is at most one), so no existence claim is hidden.
* The terms are distinct by assumption, so appearing at least once is the same as being a
  permutation of the positive integers.
* Control: the prefix 1, 2, 4, 6, 3, 9, 5, 10, 20, 8, 7, 14, 28, 12 of the entry satisfies the run
  condition for p = 2, 3, 5, 7 (runs 2,4,6 / 6,3,9 / 5,10,20 / 10,20,8 / 7,14,28 / 14,28,12).
-/

namespace OMA.S_oeis_a338347

/-- Distinct positive terms such that, for every prime `p`, every run of consecutive multiples of
`p` has length exactly 3. -/
def IsValid (s : ℕ → ℕ) : Prop :=
  (∀ i, 0 < s i) ∧ Function.Injective s ∧
    ∀ p : ℕ, p.Prime → ∀ i : ℕ, p ∣ s i →
      ∃ a : ℕ, a ≤ i ∧ i ≤ a + 2 ∧ p ∣ s a ∧ p ∣ s (a + 1) ∧ p ∣ s (a + 2) ∧
        (a = 0 ∨ ¬ p ∣ s (a - 1)) ∧ ¬ p ∣ s (a + 3)

/-- `s` is lexicographically earliest among the valid sequences. -/
def IsLexEarliest (s : ℕ → ℕ) : Prop :=
  IsValid s ∧ ∀ t : ℕ → ℕ, IsValid t → t ≠ s → ∃ i : ℕ, (∀ j < i, t j = s j) ∧ s i < t i

/-- The conjecture: every positive integer appears in A338338. -/
theorem main : ∀ s : ℕ → ℕ, IsLexEarliest s → ∀ m : ℕ, 0 < m → ∃ i : ℕ, s i = m := by
  sorry

end OMA.S_oeis_a338347
