import Mathlib

/-!
# A235358: a(n) = |{0 < k < n: g(n,k) - 1, g(n,k) + 1 and q(g(n,k)) - 1 are all prime with g(n,k) = phi(k) + phi(n-k)/8}|, where phi(.) is Euler's totient function and q(.) is the strict partition function (A000009).

Source: https://oeis.org/A235358
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A235358 (Zhi-Wei Sun, Jan 07 2014): Conjecture: a(n) >
0 for all n > 1234.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ...).
* phi is the Euler totient function `Nat.totient`.
* q(.) is the strict partition function A000009: q(m) is the number of partitions of m into
  distinct parts, the cardinality of the Mathlib finset `Nat.Partition.distincts m` (helper `q`).
* The quantity defined with a division must be an integer; this is expressed by multiplying out
  (e.g. 4*f = 4*phi(k) + phi(n-k)).
* a(n) > 0 says that a number k with the property in the OEIS name exists; this existence
  statement is what is formalized.
-/

namespace OMA.S_oeis_a235358

/-- q(m), the number of partitions of m into distinct parts (A000009). -/
def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-- The conjecture recorded in A235358. -/
theorem main : ∀ n : ℕ, 1234 < n → ∃ k g : ℕ, 0 < k ∧ k < n ∧
    8 * g = 8 * Nat.totient k + Nat.totient (n - k) ∧
    (g - 1).Prime ∧ (g + 1).Prime ∧ (q g - 1).Prime := by
  sorry

end OMA.S_oeis_a235358
