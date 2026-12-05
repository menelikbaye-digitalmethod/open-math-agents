import Mathlib

/-!
# A235343: a(n) = |{0 < k < n: f(n,k) - 1, f(n,k) + 1 and q(f(n,k)) + 1 are all prime with f(n,k) = phi(k) + phi(n-k)/4}|, where phi(.) is Euler's totient function, and q(.) is the strict partition function (A000009).

Source: https://oeis.org/A235343
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A235343 (Zhi-Wei Sun, Jan 06 2014), part (i): (i) a(n)
> 0 for all n >= 60.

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

namespace OMA.S_oeis_a235343

/-- q(m), the number of partitions of m into distinct parts (A000009). -/
def q (m : ℕ) : ℕ := (Nat.Partition.distincts m).card

/-- The conjecture recorded in A235343. -/
theorem main : ∀ n : ℕ, 60 ≤ n → ∃ k f : ℕ, 0 < k ∧ k < n ∧ 4 * f = 4 * Nat.totient k + Nat.totient (n - k) ∧
    (f - 1).Prime ∧ (f + 1).Prime ∧ (q f + 1).Prime := by
  sorry

end OMA.S_oeis_a235343
