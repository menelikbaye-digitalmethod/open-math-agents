import Mathlib

/-!
# OEIS A383249

Name: Positive integers ending with the digit 1, or containing an odd digit d immediately
followed by a digit >= d.

Conjecture (Paolo Xausa, in the entry): these are the numbers missing from A342045.

Sources: https://oeis.org/A383249 and https://oeis.org/A342045.

A342045 (When a digit d is odd, the next digit is < d) starts with a(1) = 0 and is then always
extended with the smallest positive integer not yet present that does not lead to a
contradiction. Its greedy construction is formalized exactly as in the accepted statement of
oeis-a383250 (same definitions `digitStep`, `admissible`, `firstDigit`, `lastDigit`,
`follows`, `next`, `state`, `a`): a later term must be positive, admissible (not ending with
the digit 1, every odd digit of its own decimal representation followed by a smaller digit),
unused, and its first digit must respect the rule after the last digit of the previous term.
The function `a` is indexed from zero, with `a 0 = 0` representing the source term a(1) = 0.

`inEntry m` is the defining property of A383249: `m` is positive, and `m` ends with the digit
1 or its decimal digits (most significant first, `(Nat.digits 10 m).reverse`) contain two
adjacent digits `d, e` (a contiguous sublist `[d, e]`) with `d` odd and `e >= d`.

The statement: the numbers missing from A342045 (natural numbers that are not a value of `a`)
are exactly the numbers of A383249. Zero is a term of A342045 and is not in A383249, so this
is the same as the claim restricted to positive integers.
-/

namespace OMA.S_oeis_a383249

def digitStep (d e : ℕ) : Prop := d % 2 = 1 → e < d

def admissible (n : ℕ) : Prop :=
  n % 10 ≠ 1 ∧ ((Nat.digits 10 n).reverse).IsChain digitStep

def firstDigit (n : ℕ) : ℕ := (Nat.digits 10 n).reverse.headD 0

def lastDigit (n : ℕ) : ℕ := (Nat.digits 10 n).headD 0

def follows (n m : ℕ) : Prop := digitStep (lastDigit n) (firstDigit m)

noncomputable def next (used : Finset ℕ) (previous : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ admissible m ∧ m ∉ used ∧ follows previous m}

noncomputable def state : ℕ → Finset ℕ × ℕ
  | 0 => ({0}, 0)
  | n + 1 =>
    let m := next (state n).1 (state n).2
    (insert m (state n).1, m)

/-- A342045, indexed from zero: `a 0 = 0` and each later term is the greedy choice. -/
noncomputable def a (n : ℕ) : ℕ := (state n).2

/-- The defining property of A383249. -/
def inEntry (m : ℕ) : Prop :=
  0 < m ∧ (m % 10 = 1 ∨
    ∃ d e : ℕ, [d, e] <:+: (Nat.digits 10 m).reverse ∧ d % 2 = 1 ∧ d ≤ e)

theorem main : ∀ m : ℕ, (¬ ∃ n : ℕ, a n = m) ↔ inEntry m := by
  sorry

end OMA.S_oeis_a383249
