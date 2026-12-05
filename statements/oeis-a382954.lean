import Mathlib

/-!
# A382954: Partitions of distinct primes into three sets of equal sum n

Source: https://oeis.org/A382954
-- Credit: @julianibarz

Statement:
A382954(n) is the number of ways to partition distinct prime numbers into three
disjoint sets such that the sum of each set equals n.
Conjecture: a(n) > 0 for n > 35.

Conventions:
- Offset 0. OEIS gives a(0) = 1 (three empty sets) and, for n > 0,
  a(n) = 1/6 * [(x*y*z)^n] Product_{p prime} (1 + x^p + y^p + z^p).
- For n > 0 the three blocks are nonempty, pairwise disjoint and hence pairwise
  distinct, so each unordered partition corresponds to exactly 6 ordered triples
  (A, B, C) of pairwise disjoint finite sets of primes with sum A = sum B = sum C = n.
  Here a(n) is the number of such ordered triples divided by 6 (an exact division),
  and a(0) = 1 is set by hand as in OEIS.
- Every prime in such a set is at most n, so it suffices to search subsets of the
  primes in [0, n].
- Checked: a(0) = 1, a(1) = a(10) = a(20) = 0, a(19) = a(22) = 1, a(24) = 2,
  a(29) = 3, a(30) = 2, a(31) = 8, matching the OEIS terms.
-/

namespace OMA.S_oeis_a382954

/-- Sets of distinct primes whose sum is `n`. -/
def primeSets (n : ℕ) : Finset (Finset ℕ) :=
  (((Finset.range (n + 1)).filter Nat.Prime).powerset).filter (fun s => s.sum id = n)

/-- Ordered triples of pairwise disjoint sets of primes, each summing to `n`. -/
def orderedTriples (n : ℕ) : Finset (Finset ℕ × Finset ℕ × Finset ℕ) :=
  (primeSets n ×ˢ primeSets n ×ˢ primeSets n).filter
    (fun t => Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2)

/-- A382954(n). -/
def a (n : ℕ) : ℕ := if n = 0 then 1 else (orderedTriples n).card / 6

theorem main : ∀ n : ℕ, n > 35 → a n > 0 := by
  sorry

end OMA.S_oeis_a382954
