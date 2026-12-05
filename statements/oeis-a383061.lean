import Mathlib

/-!
# OEIS A383061

Name: Positive integers that contain an odd digit d immediately preceded by a digit >= d.

Conjecture (Paolo Xausa, in the entry): these are the numbers missing from A383059.

Sources: https://oeis.org/A383061 and https://oeis.org/A383059.

A383059 is the lexicographically earliest sequence of distinct nonnegative integers such that
if a digit d in the digit stream (ignoring commas) is odd, the previous digit is < d. Its
greedy construction is formalized exactly as in the accepted statement of oeis-a383062
(same definitions `digitStep`, `admissible`, `firstDigit`, `lastDigit`, `follows`, `next`,
`state`, `a`): a candidate must be admissible (every odd digit of its own decimal
representation, after the first, preceded by a smaller digit), unused, and its first digit
must respect the rule after the last digit of the previous term. The seed previous term zero
imposes no restriction on any admissible first term; the zero-based function `a` represents
source term n+1, so `a 0 = 0`.

`inEntry m` is the defining property of A383061: `m` is positive and its decimal digits (most
significant first, `(Nat.digits 10 m).reverse`) contain two adjacent digits `c, d` (a
contiguous sublist `[c, d]`) with `d` odd and `c >= d`.

The statement: the numbers missing from A383059 (natural numbers that are not a value of `a`)
are exactly the numbers of A383061. Zero is a term of A383059 and is not in A383061, so this
is the same as the claim restricted to positive integers.
-/

namespace OMA.S_oeis_a383061

def digitStep (d e : ℕ) : Prop := e % 2 = 1 → d < e

def admissible (n : ℕ) : Prop :=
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

/-- A383059, zero-based: `a n` is source term `n + 1`. -/
noncomputable def a (n : ℕ) : ℕ := next (state n).1 (state n).2

/-- The defining property of A383061. -/
def inEntry (m : ℕ) : Prop :=
  0 < m ∧ ∃ c d : ℕ, [c, d] <:+: (Nat.digits 10 m).reverse ∧ d % 2 = 1 ∧ d ≤ c

theorem main : ∀ m : ℕ, (¬ ∃ n : ℕ, a n = m) ↔ inEntry m := by
  sorry

end OMA.S_oeis_a383061
