import Mathlib

/-!
# A350419: Irregular table read by rows, where row k lists the semiprimes, s*t (s<=t) in increasing order, where s and t are the smaller and larger parts of the partitions of m = 2k+2 into two parts.

Source: https://oeis.org/A350419
Credit: @sobrien032

Conjecture (OEIS revision #34):
"If the Goldbach conjecture is true, each row of the table in the example will have at least one
Goldbach partition, m = s + t, where s and t are prime. For each odd semiprime that makes its first
appearance in the sequence, and thus in some row u = m/2-1 of the table, that semiprime will occur
again exactly once in row v = (s*t-1)/2 as the partition 1 + s*t. Likewise, each odd semiprime that
makes its second appearance in the sequence will be a partition of some m of the form
s + t = 1 + pq in some row v where p and q are (odd) primes. Its first occurrence will appear
earlier in row u = (p+q)/2-1 of the table (see example)."

The offset is 1,1: the flattened sequence starts at term 1, which is already greater than 1,
and row 1 is the partition row for m = 4. For every row k ≥ 1, take positive ordered parts
s ≤ t with s + t = 2k + 2 and retain s*t when it has exactly two prime factors counted with
multiplicity, as in the entry's Maple filter. In particular, s = 1 is allowed and prime squares
are semiprimes. Products strictly increase with the smaller part within a fixed row:
for smaller parts s < s', the product difference is (s' - s)*(2k + 2 - s' - s) > 0.
Thus each value can occur at most once in any row. Reading by rows makes a first appearance
the earliest row containing the value and a second appearance a row with exactly one such
earlier row. This representation also permits empty rows.

Goldbach means the strong Goldbach conjecture for every even m ≥ 4. Its hypothesis applies to
the first sentence, which concerns all rows of the table illustrated by the example. The two
odd-semiprime sentences are unconditional. The quotients in the row formulas are exact because
the relevant sums are even and the products are odd. The subtractions are within the natural
number range since the row sums are at least 4 and the products are positive.

The separate comment identifying the set of all values as {4} union the odd semiprimes is
outside the quoted target.
-/

namespace OMA.S_oeis_a350419

/-- Semiprimes have two prime factors counted with multiplicity. -/
def Semiprime (n : ℕ) : Prop := ArithmeticFunction.cardFactors n = 2

/-- A retained partition in the one-based row k, recording both parts. -/
def RowEntry (k s t : ℕ) : Prop :=
  1 ≤ k ∧ 1 ≤ s ∧ s ≤ t ∧ s + t = 2 * k + 2 ∧ Semiprime (s * t)

/-- The product n is listed in row k. -/
def Occurs (k n : ℕ) : Prop :=
  ∃ s t : ℕ, RowEntry k s t ∧ s * t = n

/-- This row lists n and all rows listing n are at least as late. -/
def FirstOccurrence (k n : ℕ) : Prop :=
  Occurs k n ∧ ∀ j : ℕ, Occurs j n → k ≤ j

/-- This row lists n and exactly one earlier row lists n. -/
def SecondOccurrence (k n : ℕ) : Prop :=
  Occurs k n ∧ ∃! j : ℕ, j < k ∧ Occurs j n

/-- Every even natural number at least four is the sum of two primes. -/
def Goldbach : Prop :=
  ∀ m : ℕ, 4 ≤ m → Even m → ∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s + t = m

/-- Conditional existence of prime partitions, and the two directions of the occurrence rule. -/
theorem main :
    (Goldbach → ∀ k : ℕ, 1 ≤ k →
      ∃ s t : ℕ, RowEntry k s t ∧ s.Prime ∧ t.Prime) ∧
    (∀ u n : ℕ, Odd n → FirstOccurrence u n →
      ∃ s t : ℕ, RowEntry u s t ∧ s * t = n ∧
        u = (s + t) / 2 - 1 ∧ u < (s * t - 1) / 2 ∧
        RowEntry ((s * t - 1) / 2) 1 (s * t) ∧
        ∀ j : ℕ, u < j → Occurs j n → j = (s * t - 1) / 2) ∧
    (∀ v n : ℕ, Odd n → SecondOccurrence v n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p * q = n ∧
        RowEntry v 1 (p * q) ∧ (p + q) / 2 - 1 < v ∧
        RowEntry ((p + q) / 2 - 1) p q ∧ FirstOccurrence ((p + q) / 2 - 1) n) := by
  sorry

end OMA.S_oeis_a350419
