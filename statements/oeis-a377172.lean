import Mathlib

/-!
# A377172: Primes p such that -3/2 is a primitive root modulo p.

Source: https://oeis.org/A377172
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A377172 (Jianing Song, Oct 18 2024): Conjecture: this
sequence has relative density equal to Artin's constant (A005596) with respect to the set of
primes.

Conventions:
* The sequence has offset 1 (data 17, 23, 37, 41, 43, 47, 67, 89, 109, 113, 137, 139, ...).
* -3/2 modulo p is the residue class u in `ZMod p` with 2*u = -3 (unique for an odd prime p; for p
  = 2 there is none, so 2 is not a term); it is a primitive root modulo p when its multiplicative
  order (`orderOf`) is p - 1.
* Artin's constant (A005596) is the product over all primes q of 1 - 1/(q*(q-1)), the infinite
  product `∏'` over the subtype `Nat.Primes` (helper `artin`).
* `Relative density c with respect to the set of primes` says that the number of terms not
  exceeding N divided by the number pi(N) of primes not exceeding N tends to c as N tends to
  infinity (`Filter.Tendsto`); the number of terms up to N is `Set.ncard` of a finite set and
  pi(N) is `Nat.primeCounting N`.
-/

namespace OMA.S_oeis_a377172

/-- Artin's constant: the product over all primes q of 1 - 1/(q*(q-1)). -/
noncomputable def artin : ℝ := ∏' q : Nat.Primes, (1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)))

/-- p is a term of A377172. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ ∃ u : ZMod p, 2 * u = ((-3 : ℤ) : ZMod p) ∧ orderOf u = p - 1

/-- The conjecture recorded in A377172. -/
theorem main : Filter.Tendsto (fun N : ℕ => (Set.ncard {p : ℕ | p ≤ N ∧ T p} : ℝ) /
    (Nat.primeCounting N : ℝ)) Filter.atTop (nhds artin) := by
  sorry

end OMA.S_oeis_a377172
