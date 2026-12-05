import Mathlib

/-!
# A132415: Integers that can be expressed as the sum of distinct squares in exactly a prime number of ways

Source: https://oeis.org/A132415
Related: https://oeis.org/A033461 (number of partitions of n into distinct squares).
Author of the entry: Jonathan Vos Post, Nov 12 2007.

Conjecture (from the entry): "Conjecture: Indices of primes in sequence A033461.
- Vaclav Kotesovec, Aug 04 2019"

Formalization notes.
* `ways n` counts the ways to write n as a sum of distinct (positive) squares: the finite
  sets S of positive integers with sum of k^2 over S equal to n. Every such k satisfies
  k ≤ sqrt n, so S ranges over subsets of `{0, …, Nat.sqrt n}` not containing 0.
* A132415 lists, in increasing order, the positive integers n with `ways n` prime.
  Offset 1: `a 1 = 25` is `Nat.nth P 0`.
* A033461(n) is the number of partitions of n into distinct squares, taken literally:
  partitions of n (`Nat.Partition n`) whose parts are pairwise distinct and all squares.
* "Indices of primes in A033461" is the increasing list of the n with A033461(n) prime.
  The conjecture says the two sequences agree term by term, for every index k ≥ 1.
-/

namespace OMA.S_oeis_a132415

/-- Number of ways to write `n` as a sum of distinct positive squares. -/
def ways (n : ℕ) : ℕ :=
  ((Finset.range (Nat.sqrt n + 1)).powerset.filter
    (fun S => 0 ∉ S ∧ ∑ k ∈ S, k ^ 2 = n)).card

/-- A132415(k), offset 1: the k-th positive integer with a prime number of such ways. -/
noncomputable def a (k : ℕ) : ℕ := Nat.nth (fun n => 0 < n ∧ (ways n).Prime) (k - 1)

/-- A033461(n): number of partitions of `n` into distinct squares. -/
def A033461 (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter
    (fun p => p.parts.Nodup ∧ ∀ i ∈ p.parts, IsSquare i)).card

/-- The k-th index n (in increasing order) with A033461(n) prime, offset 1. -/
noncomputable def primeIndex (k : ℕ) : ℕ := Nat.nth (fun n => (A033461 n).Prime) (k - 1)

theorem main : ∀ k : ℕ, 1 ≤ k → a k = primeIndex k := by
  sorry

end OMA.S_oeis_a132415
