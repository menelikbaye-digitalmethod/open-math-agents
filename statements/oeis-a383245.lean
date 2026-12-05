import Mathlib

/-!
# OEIS A383245

Name: Nonnegative integers that contain the digit 0, or an even digit d immediately followed by
a digit >= d.

Conjecture (Paolo Xausa, in the entry): these are the numbers missing from A342043.

Sources: https://oeis.org/A383245 and https://oeis.org/A342043.

A342043 (When a digit d is even, the next digit is < d) is always extended with the smallest
positive integer not yet present that does not lead to a contradiction. Its greedy
construction is formalized exactly as in the accepted statement of oeis-a383246 (same
definitions `digitStep`, `admissible`, `firstDigit`, `lastDigit`, `follows`, `next`, `state`,
`a`): a candidate must be admissible (positive, no digit zero, every even digit of its own
decimal representation followed by a smaller digit), unused, and its first digit must respect
the rule after the last digit of the previous term. The seed previous term one imposes no
initial restriction; the zero-based function `a` represents source term n+1.

`inEntry m` is the defining property of A383245: the decimal representation of `m` contains
the digit 0, or contains two adjacent digits `d, e` (a contiguous sublist `[d, e]` of the
digits most significant first, `(Nat.digits 10 m).reverse`) with `d` even and `e >= d`. Since
`Nat.digits 10 0` is the empty list while the decimal representation of zero is the single
digit 0, the case `m = 0` is listed explicitly (zero is the first term of A383245).

The statement: the numbers missing from A342043 (natural numbers that are not a value of `a`)
are exactly the numbers of A383245.
-/

namespace OMA.S_oeis_a383245

def digitStep (d e : ℕ) : Prop := d % 2 = 0 → e < d

def admissible (n : ℕ) : Prop :=
  0 < n ∧ 0 ∉ Nat.digits 10 n ∧
    ((Nat.digits 10 n).reverse).IsChain digitStep

def firstDigit (n : ℕ) : ℕ := (Nat.digits 10 n).reverse.headD 0

def lastDigit (n : ℕ) : ℕ := (Nat.digits 10 n).headD 0

def follows (n m : ℕ) : Prop := digitStep (lastDigit n) (firstDigit m)

noncomputable def next (used : Finset ℕ) (previous : ℕ) : ℕ :=
  sInf {m : ℕ | admissible m ∧ m ∉ used ∧ follows previous m}

noncomputable def state : ℕ → Finset ℕ × ℕ
  | 0 => (∅, 1)
  | n + 1 =>
    let m := next (state n).1 (state n).2
    (insert m (state n).1, m)

/-- A342043, zero-based: `a n` is source term `n + 1`. -/
noncomputable def a (n : ℕ) : ℕ := next (state n).1 (state n).2

/-- The defining property of A383245 (zero, whose decimal representation is the digit 0,
is listed explicitly). -/
def inEntry (m : ℕ) : Prop :=
  m = 0 ∨ 0 ∈ Nat.digits 10 m ∨
    ∃ d e : ℕ, [d, e] <:+: (Nat.digits 10 m).reverse ∧ d % 2 = 0 ∧ d ≤ e

theorem main : ∀ m : ℕ, (¬ ∃ n : ℕ, a n = m) ↔ inEntry m := by
  sorry

end OMA.S_oeis_a383245
