import Mathlib

/-!
# OEIS A347298

Name: Numbers that contain an even digit d immediately followed by a digit <= d.

Conjecture (in the entry): This is precisely the list of numbers missing from A342042.

Sources: https://oeis.org/A347298 and https://oeis.org/A342042.

A342042 (When a digit d in the digit-stream of this sequence is even, the next digit is > d)
starts with 0 and is always extended with the smallest nonnegative integer not yet present
that does not lead to a contradiction. Its greedy construction is formalized as in the
accepted statements of oeis-a383246 and oeis-a383245 (definitions `digitStep`, `admissible`,
`firstDigit`, `lastDigit`, `follows`, `next`, `state`, `a`), with the rule of A342042: an even
digit `d` must be followed by a digit `e > d` (the digit 0 is even). A candidate must be
admissible (every even digit of its own decimal representation is followed by a larger
digit), unused, and its first digit must respect the rule after the last digit of the
previous term. The seed previous term one imposes no initial restriction; the zero-based
function `a` represents source term n+1, so `a 0` is the first term 0.

Zero: `Nat.digits 10 0` is the empty list, so zero is admissible (a single digit has no
internal step), and `firstDigit 0 = lastDigit 0 = 0` (default value), which is exactly the
single digit 0 of its decimal representation, so the boundary rule is modeled faithfully
also before and after the term 0.

`inEntry m` is the defining property of A347298: the decimal representation of `m` contains
two adjacent digits `d, e` (a contiguous sublist `[d, e]` of the digits most significant
first, `(Nat.digits 10 m).reverse`) with `d` even and `e <= d`. Zero (the single digit 0)
has no two adjacent digits, so it is not in A347298, which matches its empty digit list.

The statement: the numbers missing from A342042 (natural numbers that are not a value of `a`)
are exactly the numbers of A347298.
-/

namespace OMA.S_oeis_a347298

def digitStep (d e : ℕ) : Prop := d % 2 = 0 → d < e

def admissible (n : ℕ) : Prop := ((Nat.digits 10 n).reverse).IsChain digitStep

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

/-- A342042, zero-based: `a n` is source term `n + 1`. -/
noncomputable def a (n : ℕ) : ℕ := next (state n).1 (state n).2

/-- The defining property of A347298. -/
def inEntry (m : ℕ) : Prop :=
  ∃ d e : ℕ, [d, e] <:+: (Nat.digits 10 m).reverse ∧ d % 2 = 0 ∧ e ≤ d

theorem main : ∀ m : ℕ, (¬ ∃ n : ℕ, a n = m) ↔ inEntry m := by
  sorry

end OMA.S_oeis_a347298
