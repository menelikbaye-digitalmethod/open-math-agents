import Mathlib

/-!
# A382464: positive integers with an even digit preceded by a digit at least as large

Source: https://oeis.org/A382464 and https://oeis.org/A382462 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @SulkBash.

A382464 (Paolo Xausa, Mar 28 2025), offset 1: Positive integers that contain an even digit d immediately preceded by a digit >= d.
Data: 10, 20, 22, 30, 32, 40, 42, 44, 50, 52, 54, 60, 62, 64, 66, 70, 72, ...
Comment: Conjecture: these are the numbers missing from A382462.

A382462, offset 1: Lexicographically earliest sequence of distinct positive integers such that if a digit d in the digit stream (ignoring commas) is even, the previous digit is < d.
Data: 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 31, 21, 23, ...

Formalization notes. The encoding of the greedy sequence follows the merged statement
statements/oeis-a383248.lean (the same kind of conjecture for A342044).
* `(Nat.digits 10 n).reverse` is the digit string of `n`, most significant digit first;
  `firstDigit` and `lastDigit` read its two ends.
* `digitStep p d` is the rule for two consecutive digits `p, d` of the digit stream:
  if `d` is even then `p < d`.
* `admissible n`: `n` is positive and the rule holds between consecutive digits of `n`. (A digit 0 can never occur, since no digit is less than 0; the rule already excludes it inside a term, and a first digit is never 0.)
* `follows n m`: the rule holds across the boundary from the term `n` to the next term `m`.
* `next used previous` is the least admissible `m`, not yet used, that follows the previous
  term; `a n` is the greedy sequence, zero-based (`a n` is the source term `n + 1`).
  The seed previous term `0` imposes no restriction on the first term, whose first digit has no predecessor: every digit `d ≥ 1` exceeds 0.
  The greedy sequence is the lexicographically earliest one because a repunit `11…1` (all digits odd, last digit 1) is admissible and may follow, and be followed by, any admissible term, so no choice is a dead end.
* `bad m` is the defining property of A382464: some even digit `d` of `m` is immediately preceded by a digit `p ≥ d`.
* `main` states the conjecture: a positive integer `m` satisfies `bad m` iff it is not a term.
-/

namespace OMA.S_oeis_a382464

/-- The rule for consecutive digits `p, d` of the digit stream. -/
def digitStep (p d : ℕ) : Prop := d % 2 = 0 → p < d

/-- A possible term. -/
def admissible (n : ℕ) : Prop :=
  0 < n ∧ ((Nat.digits 10 n).reverse).IsChain digitStep

def firstDigit (n : ℕ) : ℕ := (Nat.digits 10 n).reverse.headD 0

def lastDigit (n : ℕ) : ℕ := (Nat.digits 10 n).headD 0

def follows (n m : ℕ) : Prop := digitStep (lastDigit n) (firstDigit m)

noncomputable def next (used : Finset ℕ) (previous : ℕ) : ℕ :=
  sInf {m : ℕ | admissible m ∧ m ∉ used ∧ follows previous m}

noncomputable def state : ℕ → Finset ℕ × ℕ
  | 0 => (∅, 0)
  | n + 1 =>
    let m := next (state n).1 (state n).2
    (insert m (state n).1, m)

noncomputable def a (n : ℕ) : ℕ := next (state n).1 (state n).2

/-- The defining property of A382464. -/
def bad (m : ℕ) : Prop :=
  ∃ p d : ℕ, [p, d] <:+: (Nat.digits 10 m).reverse ∧ d % 2 = 0 ∧ d ≤ p

/-- The conjecture: the numbers with `bad m` are exactly the numbers missing from A382462. -/
theorem main : ∀ m : ℕ, 0 < m → (bad m ↔ ¬ ∃ n : ℕ, a n = m) := by
  sorry

end OMA.S_oeis_a382464
