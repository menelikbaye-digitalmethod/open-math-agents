import Mathlib

/-!
# OEIS A375775: unbounded runs of prime translates of pronic numbers

Source: https://oeis.org/A375775

The term a(n) is the longest initial run of primes p + i(i + 1), starting at
i = 1, where p is the n-th lower member of a twin-prime pair. The entry
states that Dickson's conjecture implies that the sequence is unbounded.

Formalization notes:
* Dickson's conjecture concerns finite nonempty families of integer affine
  forms with positive slopes. If for each prime there is an integer input
  where that prime divides none of the values, then arbitrarily large natural
  inputs make all the values prime.
* A lower twin prime is a prime p such that p + 2 is prime. Unboundedness
  means that for every K there is a lower twin prime p at which all the
  translates with 1 ≤ i ≤ K are prime. Each such initial run is finite
  because the translate at i = p is p(p + 2).
* A direct Lean computation gives run lengths 1, 3, 9, 15, 1, 39 at the
  first six lower twin primes 3, 5, 11, 17, 29, 41, matching the entry.
-/

namespace OMA.S_oeis_a375775

/-- Dickson's conjecture for a finite nonempty family of integer affine forms. -/
def Dickson : Prop :=
  ∀ (m : ℕ) (slope intercept : Fin m → ℤ), 0 < m →
    (∀ i, 0 < slope i) →
    (∀ q : ℕ, q.Prime → ∃ x : ℤ, ∀ i, ¬ (q : ℤ) ∣ slope i * x + intercept i) →
    ∀ B : ℕ, ∃ x > B, ∀ i, (slope i * (x : ℤ) + intercept i).toNat.Prime

theorem main : Dickson → ∀ K : ℕ, ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ K → (p + i * (i + 1)).Prime := by
  sorry

end OMA.S_oeis_a375775
