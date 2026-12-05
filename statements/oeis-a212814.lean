import Mathlib

/-!
# OEIS A212814: first arrival at 8 and partitions into primes

Source: https://oeis.org/A212814

Hans Havermann observes that the 2632 integers first reaching 8 in three
iterations of A036288 can be counted by taking prime partitions of one less
than each of the eleven integers first reaching 8 in two iterations. He
also records that the same sum over the three one-step integers is 12.

Formalization notes

* A036288 adds one to the sum of the prime factors with multiplicity.
* The first-arrival predicate checks that the starting integer is at least 7
  and stops as soon as it reaches 8. Integers below 7 stay below 7 under the
  map, so the lower-bound test can also be applied at each intermediate step.
* A prime partition is a weakly increasing list of primes with the specified
  sum. The enumeration prepends one prime at a time, keeping the unused sum
  and the least allowed next prime. Its fuel is the sum being partitioned.
* Cardinalities of first-arrival classes use the full sets of natural numbers.
  The two small classes are given explicitly as in the source comment.
-/

namespace OMA.S_oeis_a212814

/-- A036288, one plus the sum of prime factors with multiplicity. -/
def advance (n : ℕ) : ℕ := n.primeFactorsList.sum + 1

/-- First arrival at 8 in exactly d steps starting at n, for n at least 7. -/
def firstArrival : ℕ → ℕ → Prop
  | 0, n => n = 8
  | d + 1, n => 7 ≤ n ∧ n ≠ 8 ∧ firstArrival d (advance n)

/-- Weakly increasing lists of prime parts, with a length bound and a lower bound on parts. -/
def primeLists : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, w, _ => if w = 0 then [[]] else []
  | fuel + 1, w, low =>
    if w = 0 then [[]] else
      (List.range (w + 1)).flatMap fun p =>
        if low ≤ p ∧ Nat.Prime p then
          (primeLists fuel (w - p) p).map (List.cons p)
        else []

/-- Prime partitions of w, in the A000607 convention. -/
def primePartitions (w : ℕ) : Finset (List ℕ) := (primeLists w w 2).toFinset

/-- The integers listed in the source as reaching 8 in one step. -/
def oneStep : Finset ℕ := {7, 10, 12}

/-- The integers listed in the source as reaching 8 in two steps. -/
def twoSteps : Finset ℕ := {9, 11, 14, 20, 24, 27, 28, 40, 45, 48, 54}

theorem main :
    {n : ℕ | firstArrival 1 n} = (oneStep : Set ℕ) ∧
    {n : ℕ | firstArrival 2 n} = (twoSteps : Set ℕ) ∧
    ({n : ℕ | firstArrival 3 n}).ncard =
      (∑ n ∈ twoSteps, (primePartitions (n - 1)).card) ∧
    (∑ n ∈ twoSteps, (primePartitions (n - 1)).card) = 2632 ∧
    (∑ n ∈ oneStep, (primePartitions (n - 1)).card) = 12 := by
  sorry

end OMA.S_oeis_a212814
