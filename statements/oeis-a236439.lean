import Mathlib

/-!
# A236439: a(n) = |{0 < k < n-2: A000009(m)^2 + A047967(m)^2 is prime with m = k + phi(n-k)/2}|, where phi(.) is Euler's totient function.

Source: https://oeis.org/A236439
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A236439 (Zhi-Wei Sun, Jan 25 2014): Conjecture: a(n) >
0 for all n > 3.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 1, 2, 3, 3, 2, 2, 2, 1, 1, ...).
* phi is the Euler totient function `Nat.totient`.
* p(.) is the partition function A000041: p(z) is the cardinality of the Mathlib type
  `Nat.Partition z` (helper `pt`).
* A000009(m) is the number of partitions of m into distinct parts, the cardinality of the Mathlib
  finset `Nat.Partition.distincts m` (helper `q`).
* A047967(m) = p(m) - q(m), the number of partitions of m with at least one repeated part (helper
  `r`, an exact subtraction).
* m = k + phi(n-k)/2 is written 2*m = 2*k + phi(n-k); the range 0 < k < n - 2 is written k + 2 <
  n.
* a(n) > 0 says that a number k with the property in the OEIS name exists; this existence
  statement is what is formalized.
-/

namespace OMA.S_oeis_a236439

/-- p(n), the number of partitions of n. -/
def pt (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- q(m), the number of partitions of m into distinct parts (A000009). -/
def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-- r(m) = p(m) - q(m) (A047967). -/
def r (m : ℕ) : ℕ := pt m - q m

/-- The conjecture recorded in A236439. -/
theorem main : ∀ n : ℕ, 3 < n → ∃ k m : ℕ, 0 < k ∧ k + 2 < n ∧ 2 * m = 2 * k + Nat.totient (n - k) ∧
    (q m ^ 2 + r m ^ 2).Prime := by
  sorry

end OMA.S_oeis_a236439
