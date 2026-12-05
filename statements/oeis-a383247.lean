import Mathlib

/-!
# OEIS A383247

Name: Positive integers that contain the digit 9, or an odd digit d immediately followed by a
digit <= d.

Conjecture (Paolo Xausa, in the entry): these are the numbers missing from A342044.

Sources: https://oeis.org/A383247 and https://oeis.org/A342044.

A342044 (When a digit d is odd, the next digit is > d) starts with zero and is always extended
with the smallest positive integer not yet present that does not lead to a contradiction. Its
greedy construction is formalized exactly as in the accepted statement of oeis-a383248
(same definitions `digitStep`, `admissible`, `firstDigit`, `lastDigit`, `follows`, `next`,
`state`, `a`): a candidate must be admissible (no digit nine, every odd digit of its own
decimal representation followed by a larger digit), unused, and its first digit must respect
the rule after the last digit of the previous term. The seed previous term zero imposes no
initial restriction; the zero-based function `a` represents source term n+1, so `a 0 = 0`.

`inEntry m` is the defining property of A383247: `m` is positive and its decimal digits (most
significant first, `(Nat.digits 10 m).reverse`) contain a nine, or contain two adjacent
digits `d, e` (a contiguous sublist `[d, e]`) with `d` odd and `e <= d`.

The statement: the numbers missing from A342044 (natural numbers that are not a value of `a`)
are exactly the numbers of A383247. Zero is a term of A342044 and is not in A383247, so this
is the same as the claim restricted to positive integers.
-/

namespace OMA.S_oeis_a383247

def digitStep (d e : ℕ) : Prop := d % 2 = 1 → d < e

def admissible (n : ℕ) : Prop :=
  9 ∉ Nat.digits 10 n ∧
    ((Nat.digits 10 n).reverse).IsChain digitStep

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

/-- A342044, zero-based: `a n` is source term `n + 1`. -/
noncomputable def a (n : ℕ) : ℕ := next (state n).1 (state n).2

/-- The defining property of A383247. -/
def inEntry (m : ℕ) : Prop :=
  0 < m ∧ (9 ∈ Nat.digits 10 m ∨
    ∃ d e : ℕ, [d, e] <:+: (Nat.digits 10 m).reverse ∧ d % 2 = 1 ∧ e ≤ d)

theorem main : ∀ m : ℕ, (¬ ∃ n : ℕ, a n = m) ↔ inEntry m := by
  sorry

end OMA.S_oeis_a383247
