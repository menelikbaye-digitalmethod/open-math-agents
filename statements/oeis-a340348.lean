import Mathlib

/-!
# A340348: permutation conjecture for the sequence with the same digits as its pair sums

Source: https://oeis.org/A340348
Credit: @harryxo

Group the terms of a sequence into successive pairs and add the terms within each pair.
OEIS A340348 is the lexicographically earliest sequence of distinct positive integers
whose decimal digit stream equals that of the resulting pair sums. The conjecture is
that this sequence is a permutation of the positive integers.

Formalization notes:
* The sequence is indexed from zero, so pair `n` consists of terms `2*n` and `2*n+1`.
  Decimal digits are most significant first with no leading zeros.
* At every pair boundary the sums occupy at most as many digits as the original terms:
  for positive `x,y` of lengths `r,s`, the sum is less than `10^(r+s)`.
  Stream equality is thus equivalent to the sum prefix being a prefix of the original
  digits at each pair boundary. Both prefix lengths tend to infinity.
* Lexicographic minimality compares each term with any valid competitor that agrees
  at all earlier positions. Positivity and injectivity are in validity, so `main`
  states the remaining surjectivity condition.
-/

namespace OMA.S_oeis_a340348

/-- Ordinary decimal digits, most significant first. -/
def decimal (n : ℕ) : List ℕ := (Nat.digits 10 n).reverse

/-- The digit stream of the first `n` pairs of terms. -/
def input (a : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => input a n ++ (decimal (a (2 * n)) ++ decimal (a (2 * n + 1)))

/-- The digit stream of the first `n` pair sums. -/
def output (a : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => output a n ++ decimal (a (2 * n) + a (2 * n + 1))

def Valid (a : ℕ → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ Function.Injective a ∧ ∀ n, output a n <+: input a n

def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b : ℕ → ℕ, Valid b → ∀ i, (∀ j < i, b j = a j) → a i ≤ b i

theorem main : ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ m : ℕ, 0 < m → ∃ i, a i = m := by
  sorry

end OMA.S_oeis_a340348
