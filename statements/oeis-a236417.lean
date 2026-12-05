import Mathlib

/-!
# A236417: a(n) = |{0 < k < n: p = phi(k)/2 + phi(n-k)/12 + 1 and A047967(p) are both prime}|.

Source: https://oeis.org/A236417
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A236417 (Zhi-Wei Sun, Jan 25 2014): Conjecture: a(n) >
0 for all n > 98.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ...).
* phi is the Euler totient function `Nat.totient`.
* p(.) is the partition function A000041: p(z) is the cardinality of the Mathlib type
  `Nat.Partition z` (helper `pt`).
* q(.) is the strict partition function A000009: q(m) is the number of partitions of m into
  distinct parts, the cardinality of the Mathlib finset `Nat.Partition.distincts m` (helper `q`).
* A047967(m) = p(m) - q(m), the number of partitions of m with at least one repeated part (helper
  `r`, an exact subtraction).
* p = phi(k)/2 + phi(n-k)/12 + 1 is written 12*p = 6*phi(k) + phi(n-k) + 12 (in particular p is an
  integer).
* a(n) > 0 says that a number k with the property in the OEIS name exists; this existence
  statement is what is formalized.
-/

namespace OMA.S_oeis_a236417

/-- p(n), the number of partitions of n. -/
def pt (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- q(m), the number of partitions of m into distinct parts (A000009). -/
def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-- r(m) = p(m) - q(m) (A047967). -/
def r (m : ℕ) : ℕ := pt m - q m

/-- The conjecture recorded in A236417. -/
theorem main : ∀ n : ℕ, 98 < n → ∃ k p : ℕ, 0 < k ∧ k < n ∧
    12 * p = 6 * Nat.totient k + Nat.totient (n - k) + 12 ∧ p.Prime ∧ (r p).Prime := by
  sorry

end OMA.S_oeis_a236417
