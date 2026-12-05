import Mathlib

/-!
# OEIS A329411

Source: https://oeis.org/A329411
Credit: Eric Angelini and Jean-Marc Falcoz (sequence), M. F. Hasler (existence claim)

The entry defines the lexicographically earliest infinite sequence of distinct positive integers
in which exactly two of the three pairwise sums in each consecutive triple are prime. Its comments
assert that this sequence is well-defined and that prepending 0 gives the lexicographically earliest
sequence for the corresponding nonnegative problem.

Formalization notes.
* Index 0 in a positive sequence represents the first OEIS term. Prepending 0 gives the
  nonnegative variant with the same indices as in the entry.
* The three pairs are the pairs of positions in a window of length three. Each prime sum
  contributes one to `primeCount`.
* The lexicographic comparison ranges over infinite valid sequences, as the entry distinguishes
  existence of such a sequence from success of locally greedy choices.
-/

namespace OMA.S_oeis_a329411

/-- Count the prime sums of the three pairs in a triple. -/
def primeCount (x y z : ℕ) : ℕ :=
  (if (x + y).Prime then 1 else 0) +
  (if (x + z).Prime then 1 else 0) +
  (if (y + z).Prime then 1 else 0)

/-- The distinctness and prime-sum conditions shared by the two variants. -/
def Valid (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ ∀ n, primeCount (a n) (a (n + 1)) (a (n + 2)) = 2

/-- Validity for A329411, whose terms must be positive. -/
def PositiveValid (a : ℕ → ℕ) : Prop := Valid a ∧ ∀ n, 0 < a n

/-- Lexicographically earliest among the sequences satisfying `P`. -/
def LexLeast (P : (ℕ → ℕ) → Prop) (a : ℕ → ℕ) : Prop :=
  P a ∧ ∀ b, P b → b ≠ a → ∃ i, (∀ j < i, a j = b j) ∧ a i < b i

/-- Prepend 0, keeping all the positive terms in order. -/
def prependZero (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => a n

theorem main : ∃ a : ℕ → ℕ, LexLeast PositiveValid a ∧ LexLeast Valid (prependZero a) := by
  sorry

end OMA.S_oeis_a329411
