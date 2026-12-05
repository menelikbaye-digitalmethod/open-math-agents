import Mathlib

/-!
# A289827: a(n) = largest m <= n such that pi(m + n) = pi(m) + pi(n), where pi function is A000720 (with pi(0) = 0).

Source: https://oeis.org/A289827
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A289827 (Thomas Ordowski, Aug 13 2017), first
conjecture: First conjecture: for n > 1, all a(n) belong to the set {1, 2, 4, 10}.

Conventions:
* The sequence has offset 1 (data 0, 2, 2, 4, 2, 2, 1, 1, 4, 10, 2, 2, ...).
* pi(x) is `Nat.primeCounting x`, the number of primes not exceeding x. (pi(0) = 0).
* a(n) is the largest m <= n with pi(m + n) = pi(m) + pi(n) (m = 0 always qualifies, so it
  exists); the conjecture is stated for every greatest such m (`IsGreatest`).
-/

namespace OMA.S_oeis_a289827

/-- The conjecture recorded in A289827. -/
theorem main : ∀ n : ℕ, 1 < n → ∀ m : ℕ,
    IsGreatest {k : ℕ | k ≤ n ∧
      Nat.primeCounting (k + n) = Nat.primeCounting k + Nat.primeCounting n} m →
    m ∈ ({1, 2, 4, 10} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a289827
