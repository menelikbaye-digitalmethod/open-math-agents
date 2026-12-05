import Mathlib

/-!
# OEIS A340347: an aware-like sowing sequence

Source: https://oeis.org/A340347
Credit: Sudharsan Rajendiran

Empty the first pit (integer) and sow its content to the right, one unit per following integer;
then continue from the next unsown integer. Collecting the sown (incremented) integers in order
gives a new sequence b, and A340347 is the lexicographically earliest sequence of distinct
positive integers such that a and b have the same succession of decimal digits.
Eric Angelini conjectured (Jan 2021) that it is a permutation of the positive integers.

Conventions: sequences are 0-indexed, a 0 = a(1). The pits are p_0 = 0 and
p_(k+1) = p_k + a(p_k) + 1; the terms between consecutive pits are exactly the sown ones, so
b(n) = a(i_n) + 1 where i_n is the n-th index that is not a pit. The digit succession of a
sequence f with positive terms is the concatenation of the decimal digits of f 0, f 1, ...;
its k-th digit is read off from the first k + 1 terms. Lexicographically earliest means: valid,
and every valid sequence agreeing with it below index n has n-th term at least as large.
We state: every lexicographically earliest valid sequence takes every positive value.
-/

namespace OMA.S_oeis_a340347

/-- The k-th pit position of the sequence a. -/
def pit (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => pit a k + a (pit a k) + 1

/-- The sown sequence b: the non-pit terms of a, each increased by one, in order. -/
noncomputable def sown (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  a (Nat.nth (fun i => ∀ k, pit a k ≠ i) n) + 1

/-- The decimal digits (most significant first) of the first N terms of f, concatenated. -/
def digitList (f : ℕ → ℕ) (N : ℕ) : List ℕ :=
  (List.range N).flatMap (fun i => (Nat.digits 10 (f i)).reverse)

/-- The k-th digit (0-indexed) of the digit succession of a sequence of positive integers. -/
def digitAt (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  (digitList f (k + 1)).getD k 0

/-- Valid: distinct positive integers whose digit succession equals that of the sown sequence. -/
def Valid (a : ℕ → ℕ) : Prop :=
  (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ k, digitAt a k = digitAt (sown a) k

/-- a is the lexicographically earliest valid sequence. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ c : ℕ → ℕ, Valid c → ∀ n, (∀ i < n, c i = a i) → a n ≤ c n

theorem main : ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a340347
