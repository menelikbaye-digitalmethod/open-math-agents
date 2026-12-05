import Mathlib

/-!
# A236412: a(n) = |{0 < k < n: m = phi(k)/2 + phi(n-k)/8 is an integer with p(m)^2 + q(m)^2 prime}|, where phi(.) is Euler's totient, p(.) is the partition function (A000041) and q(.) is the strict partition function (A000009).

Source: https://oeis.org/A236412
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A236412 (Zhi-Wei Sun, Jan 24 2014): Conjecture: a(n) >
0 for all n > 17.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, ...).
* phi is the Euler totient function `Nat.totient`.
* p(.) is the partition function A000041: p(z) is the cardinality of the Mathlib type
  `Nat.Partition z` (helper `pt`).
* q(.) is the strict partition function A000009: q(m) is the number of partitions of m into
  distinct parts, the cardinality of the Mathlib finset `Nat.Partition.distincts m` (helper `q`).
* m = phi(k)/2 + phi(n-k)/8 is an integer m exactly when 8*m = 4*phi(k) + phi(n-k).
* a(n) > 0 says that a number k with the property in the OEIS name exists; this existence
  statement is what is formalized.
-/

namespace OMA.S_oeis_a236412

/-- p(n), the number of partitions of n. -/
def pt (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- q(m), the number of partitions of m into distinct parts (A000009). -/
def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-- The conjecture recorded in A236412. -/
theorem main : ∀ n : ℕ, 17 < n → ∃ k m : ℕ, 0 < k ∧ k < n ∧
    8 * m = 4 * Nat.totient k + Nat.totient (n - k) ∧ (pt m ^ 2 + q m ^ 2).Prime := by
  sorry

end OMA.S_oeis_a236412
