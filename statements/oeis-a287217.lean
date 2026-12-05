import Mathlib

/-!
# A287217: Primes p where A196202 reaches a new local minimum, i.e., the value of A196202 is strictly smaller than the value for both the previous prime and the next prime.

Source: https://oeis.org/A287217
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A287217 (Felix Fröhlich, May 27 2017), first
conjecture: Conjecture: There are no consecutive Wieferich primes

Conventions:
* The sequence has offset 1 (data 7, 13, 19, 29, 37, 59, 71, 79, 89, 107, 131, 139, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* A Wieferich prime is a prime p with p^2 dividing 2^(p-1) - 1 (predicate `Wief`). Consecutive
  Wieferich primes are prime(k) and prime(k+1) both Wieferich; the conjecture says this never
  happens. Only the first part of the sentence is formalized (the subsequence claim is a
  reformulation in terms of the present sequence).
-/

namespace OMA.S_oeis_a287217

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- p is a Wieferich prime. -/
def Wief (p : ℕ) : Prop := p.Prime ∧ p ^ 2 ∣ 2 ^ (p - 1) - 1

/-- The conjecture recorded in A287217. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ¬ (Wief (pr k) ∧ Wief (pr (k + 1))) := by
  sorry

end OMA.S_oeis_a287217
