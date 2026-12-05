import Mathlib

/-!
# A067589: Numbers k such that A067588(k) is an odd number.

Source: https://oeis.org/A067589
Credit: @jsnider3

Formalizes the conjecture of Peter Bala (Jan 10 2025) recorded in A067589: for positive integer m,
define b_m(n) = Sum_{k = 1..n} k^(2*m+1)*A000009(k)*A000009(n-k). We conjecture that
i) for odd n, b(n)/n is an integer;
ii) b(2*n)/n is an integer, which is odd iff n is a member of this sequence.

Conventions:
* A000009(k), the number of partitions of k into distinct parts, is `#(Nat.Partition.distincts k)`
  (`q` below), with A000009(0) = 1.
* A067588(k), the total number of parts in all partitions of k into odd parts, is the sum of
  `p.parts.card` over `Nat.Partition.odds k` (`totalOddParts` below). A067589 (offset 1) is the set
  of positive k for which this total is odd (`IsTerm`). A comment of James Sellers in the entry
  identifies these as the odd generalized pentagonal numbers 1, 5, 7, 15, 35, ...; the statement
  uses the definition of the sequence, not that description.
* `b m n` is b_m(n), a natural number. `b(n)/n is an integer` is `n ∣ b m n`. Part ii) is stated
  for positive n, and `which is odd` refers to the quotient `b m (2 * n) / n`.
* The conjecture is asserted for every positive integer m.
-/

namespace OMA.S_oeis_a067589

open Finset

/-- A000009(k): the number of partitions of k into distinct parts. -/
def q (k : ℕ) : ℕ := #(Nat.Partition.distincts k)

/-- A067588(k): the total number of parts in all partitions of k into odd parts. -/
def totalOddParts (k : ℕ) : ℕ := ∑ p ∈ Nat.Partition.odds k, p.parts.card

/-- k is a term of A067589. -/
def IsTerm (k : ℕ) : Prop := 0 < k ∧ Odd (totalOddParts k)

/-- b_m(n) = Sum_{k = 1..n} k^(2m+1) * A000009(k) * A000009(n-k). -/
def b (m n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, k ^ (2 * m + 1) * q k * q (n - k)

/-- Bala's conjecture recorded in A067589. -/
theorem main : ∀ m : ℕ, 0 < m →
    (∀ n : ℕ, Odd n → n ∣ b m n) ∧
    (∀ n : ℕ, 0 < n → n ∣ b m (2 * n) ∧ (Odd (b m (2 * n) / n) ↔ IsTerm n)) := by
  sorry

end OMA.S_oeis_a067589
