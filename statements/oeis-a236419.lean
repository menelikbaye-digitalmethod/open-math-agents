import Mathlib

/-!
# A236419: a(n) = |{0 < k < n: r = phi(k) + phi(n-k)/6 + 1 and p(r) + q(r) are both prime}|, where phi(.) is Euler's totient function, p(.) is the partition function (A000041) and q(.) is the strict partition function (A000009).

Source: https://oeis.org/A236419
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A236419 (Zhi-Wei Sun, Jan 25 2014): Conjecture: a(n) >
0 for all n > 127.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, ...).
* phi is the Euler totient function `Nat.totient`.
* p(.) is the partition function A000041: p(z) is the cardinality of the Mathlib type
  `Nat.Partition z` (helper `pt`).
* q(.) is the strict partition function A000009: q(m) is the number of partitions of m into
  distinct parts, the cardinality of the Mathlib finset `Nat.Partition.distincts m` (helper `q`).
* r = phi(k) + phi(n-k)/6 + 1 is written 6*r = 6*phi(k) + phi(n-k) + 6 (in particular r is an
  integer); the number r of the OEIS name is called `s` in the statement.
* a(n) > 0 says that a number k with the property in the OEIS name exists; this existence
  statement is what is formalized.
-/

namespace OMA.S_oeis_a236419

/-- p(n), the number of partitions of n. -/
def pt (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- q(m), the number of partitions of m into distinct parts (A000009). -/
def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-- The conjecture recorded in A236419. -/
theorem main : ∀ n : ℕ, 127 < n → ∃ k s : ℕ, 0 < k ∧ k < n ∧
    6 * s = 6 * Nat.totient k + Nat.totient (n - k) + 6 ∧ s.Prime ∧ (pt s + q s).Prime := by
  sorry

end OMA.S_oeis_a236419
