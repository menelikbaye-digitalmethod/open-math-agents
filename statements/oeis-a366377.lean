import Mathlib

/-!
# OEIS A366377: Number of branching factorizations of the primorial inflation of n

Source: https://oeis.org/A366377
Credit: Sudharsan Rajendiran

a(n) = A277120(A108951(n)) for n ≥ 1 (offset 1), where A108951 is the primorial inflation
(fully multiplicative with p ↦ p#, the product of all primes ≤ p) and A277120(m) is the number
of branching factorizations of m, given by A277120(1) = 0 and, for m > 1,
A277120(m) = 1 + Sum_{d | m, 1 < d < m} A277120(d) * A277120(m/d).
Data: 0, 1, 3, 2, 19, 11, 207, 5, 62, 113, 3211, 45, ...

Conjecture (Antti Karttunen, Jan 2024): the sequence is injective.

Formalization: A277120 is characterized by its recursion; the statement quantifies over every
f : ℕ → ℕ satisfying it (this determines f on all m ≥ 1, the only values used, by strong
induction). Primorial inflation uses Mathlib primorial p, the product of the primes ≤ p.
Injectivity is stated on the indices n ≥ 1.
-/

namespace OMA.S_oeis_a366377

/-- Primorial inflation A108951: fully multiplicative with p ↦ p# (product of primes ≤ p). -/
noncomputable def infl (n : ℕ) : ℕ := n.factorization.prod fun p e => primorial p ^ e

/-- f satisfies the defining recursion of A277120 (number of branching factorizations). -/
def IsBF (f : ℕ → ℕ) : Prop :=
  f 1 = 0 ∧ ∀ m : ℕ, 1 < m →
    f m = 1 + ∑ d ∈ m.divisors.filter (fun d : ℕ => 1 < d ∧ d < m), f d * f (m / d)

theorem main : ∀ f : ℕ → ℕ, IsBF f →
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → f (infl m) = f (infl n) → m = n := by
  sorry

end OMA.S_oeis_a366377
