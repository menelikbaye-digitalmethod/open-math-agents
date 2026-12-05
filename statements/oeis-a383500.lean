import Mathlib

/-!
# A383500: positive integers with a 9, or an odd digit preceded by a digit at most as large

Source: https://oeis.org/A383500 and https://oeis.org/A382935 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @SulkBash.

A383500 (Paolo Xausa, Apr 29 2025), offset 1: Positive integers that contain the digit 9, or an odd digit d immediately preceded by a digit <= d.
Data: 9, 11, 13, 15, 17, 19, 23, 25, 27, 29, 33, 35, 37, 39, 45, 47, 49, ...
Comment: Conjecture: these are the numbers missing from A382935.

A382935, offset 1: Lexicographically earliest sequence of distinct nonnegative integers such that if a digit d in the digit stream (ignoring commas) is odd, the previous digit is > d.
Data: 0, 2, 1, 4, 3, 6, 5, 8, 7, 10, 20, 21, 22, 12, 14, 16, 18, 24, 26, 28, 30, ...

Formalization notes. The encoding of the greedy sequence follows the merged statement
statements/oeis-a383248.lean (the same kind of conjecture for A342044).
* `(Nat.digits 10 n).reverse` is the digit string of `n`, most significant digit first;
  `firstDigit` and `lastDigit` read its two ends.
* `digitStep p d` is the rule for two consecutive digits `p, d` of the digit stream:
  if `d` is odd then `d < p`.
* `admissible n`: `n` has no digit 9 and the rule holds between consecutive digits of `n`. A digit 9 can never occur: it would need a predecessor larger than 9, inside the term or as the last digit of the previous term.
* `follows n m`: the rule holds across the boundary from the term `n` to the next term `m`.
* `next used previous` is the least admissible `m`, not yet used, that follows the previous
  term; `a n` is the greedy sequence, zero-based (`a n` is the source term `n + 1`).
  The seed previous term `9` imposes no restriction on an admissible first term: every odd digit other than 9 is less than 9. `Nat.digits 10 0` is empty, and its boundary digits read as 0, the digit of the source term 0.
  The greedy sequence is the lexicographically earliest one because a repdigit `88…8` is admissible and may follow, and be followed by, any admissible term, so no choice is a dead end.
* `bad m` is the defining property of A383500: `m` has a digit 9, or some odd digit `d` of `m` is immediately preceded by a digit `p ≤ d`.
* `main` states the conjecture: a positive integer `m` satisfies `bad m` iff it is not a term.
-/

namespace OMA.S_oeis_a383500

/-- The rule for consecutive digits `p, d` of the digit stream. -/
def digitStep (p d : ℕ) : Prop := d % 2 = 1 → d < p

/-- A possible term. -/
def admissible (n : ℕ) : Prop :=
  9 ∉ Nat.digits 10 n ∧ ((Nat.digits 10 n).reverse).IsChain digitStep

def firstDigit (n : ℕ) : ℕ := (Nat.digits 10 n).reverse.headD 0

def lastDigit (n : ℕ) : ℕ := (Nat.digits 10 n).headD 0

def follows (n m : ℕ) : Prop := digitStep (lastDigit n) (firstDigit m)

noncomputable def next (used : Finset ℕ) (previous : ℕ) : ℕ :=
  sInf {m : ℕ | admissible m ∧ m ∉ used ∧ follows previous m}

noncomputable def state : ℕ → Finset ℕ × ℕ
  | 0 => (∅, 9)
  | n + 1 =>
    let m := next (state n).1 (state n).2
    (insert m (state n).1, m)

noncomputable def a (n : ℕ) : ℕ := next (state n).1 (state n).2

/-- The defining property of A383500. -/
def bad (m : ℕ) : Prop :=
  9 ∈ Nat.digits 10 m ∨
    ∃ p d : ℕ, [p, d] <:+: (Nat.digits 10 m).reverse ∧ d % 2 = 1 ∧ p ≤ d

/-- The conjecture: the numbers with `bad m` are exactly the numbers missing from A382935. -/
theorem main : ∀ m : ℕ, 0 < m → (bad m ↔ ¬ ∃ n : ℕ, a n = m) := by
  sorry

end OMA.S_oeis_a383500
