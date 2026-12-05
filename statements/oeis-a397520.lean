import Mathlib

/-!
# A397520: Lexicographically earliest infinite sequence of distinct nonnegative integers such that each 1-bit in the binary plot of the sequence is a knight's move apart from one, and only one, other 1-bit.

Source: https://oeis.org/A397520
Credit: @sobrien032

"It is conjectured that all nonnegative numbers appear."

Definition (Scott R. Shannon, 2026; offset 0, from OEIS revision 19). The infinite
sequence is indexed by the natural numbers, with row 0 containing its first term.
The binary plot has one row per term and one column per bit, with column 0 the
least significant bit and higher columns continuing toward higher place values.
A cell is occupied when that bit is 1. Leading zero bits, including every bit
in a row of value 0, give no occupied cells. A knight move has absolute row and
column differences 1 and 2 in either order. Both cells must lie in the plot,
whose row and column indices are nonnegative.

An admissible sequence has no repeated terms and every occupied cell has
exactly one occupied knight neighbor in the full infinite plot. The earliest
sequence is compared with all admissible infinite sequences, using the natural
order of the terms at the first differing index. The conjecture asserts that
every natural number occurs in this lexicographically earliest sequence.
-/

namespace OMA.S_oeis_a397520

/-- A cell is specified by its row and its bit position. -/
def occupied (a : ℕ → ℕ) (p : ℕ × ℕ) : Prop :=
  (a p.1).testBit p.2 = true

/-- The two cells differ by a chess knight move. -/
def knight (p q : ℕ × ℕ) : Prop :=
  (Nat.dist p.1 q.1 = 1 ∧ Nat.dist p.2 q.2 = 2) ∨
  (Nat.dist p.1 q.1 = 2 ∧ Nat.dist p.2 q.2 = 1)

/-- Distinct row values and exactly one occupied knight neighbor per occupied cell. -/
def admissible (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ ∀ p, occupied a p → ∃! q, occupied a q ∧ knight p q

/-- Admissibility and lexicographic minimality among all admissible infinite sequences. -/
def lexEarliest (a : ℕ → ℕ) : Prop :=
  admissible a ∧ ∀ b, admissible b →
    a = b ∨ Pi.Lex (· < ·) (· < ·) a b

/-- Every nonnegative integer appears in the lexicographically earliest sequence. -/
theorem main : ∀ a : ℕ → ℕ, lexEarliest a → Function.Surjective a := by
  sorry

end OMA.S_oeis_a397520
