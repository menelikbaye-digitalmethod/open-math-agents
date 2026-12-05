import Mathlib

/-!
# A210444: a(n) = |{0<k<n: k*n is practical, k*n-1 and k*n+1 are twin primes}|.

Source: https://oeis.org/A210444
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A210444 (Zhi-Wei Sun, Jan 20 2013): Conjecture: a(n)>0
for all n>911.

Conventions:
* The sequence has offset 1 (data 0, 0, 1, 2, 0, 4, 1, 0, 2, 2, 0, 4, ...).
* A positive integer m is practical (A005153) if every natural number k <= sigma(m) is a sum of
  distinct divisors of m; this is the helper `Practical`, where sigma(m) is the sum over
  `Nat.divisors m` and a sum of distinct divisors is the sum over a subset of `Nat.divisors m`. 0
  is not practical.
* a(n) > 0 says that a number k with the property in the OEIS name exists; this existence
  statement is what is formalized.
-/

namespace OMA.S_oeis_a210444

/-- m is a practical number (A005153): m > 0 and every k <= sigma(m) is a sum of distinct
divisors of m. -/
def Practical (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, k ≤ ∑ d ∈ m.divisors, d → ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k

/-- The conjecture recorded in A210444. -/
theorem main : ∀ n : ℕ, 911 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧
    (k * n + 1).Prime := by
  sorry

end OMA.S_oeis_a210444
