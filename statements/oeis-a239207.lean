import Mathlib

/-!
# A239207: a(n) = |{0 < k <= n: k*p(n)*q(n)*r(n) - 1 is prime}|, where p(.), q(.) and r(.) are given by A000041, A000009 and A047967 respectively.

Source: https://oeis.org/A239207
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A239207 (Zhi-Wei Sun, Mar 12 2014), part (i), first
sentence: (i) a(n) > 0 for all n > 1.

Conventions:
* The sequence has offset 1 (data 0, 1, 3, 3, 4, 3, 2, 5, 4, 4, 2, 3, ...).
* p(.) is the partition function A000041: p(z) is the cardinality of the Mathlib type
  `Nat.Partition z` (helper `pt`).
* q(.) is the strict partition function A000009: q(m) is the number of partitions of m into
  distinct parts, the cardinality of the Mathlib finset `Nat.Partition.distincts m` (helper `q`).
* r(.) is A047967: r(m) = p(m) - q(m), the number of partitions of m with at least one repeated
  part (helper `r`, an exact subtraction).
* a(n) > 0 says that a number k with the property in the OEIS name exists; this existence
  statement is what is formalized.
* Only the first sentence of part (i) is formalized.
-/

namespace OMA.S_oeis_a239207

/-- p(n), the number of partitions of n. -/
def pt (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- q(m), the number of partitions of m into distinct parts (A000009). -/
def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-- r(m) = p(m) - q(m) (A047967). -/
def r (m : ℕ) : ℕ := pt m - q m

/-- The conjecture recorded in A239207. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (k * pt n * q n * r n - 1).Prime := by
  sorry

end OMA.S_oeis_a239207
