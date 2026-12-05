import Mathlib

/-!
# A236066: Primes p with g(p), g(g(p)), g(g(g(p))), g(g(g(g(p)))), g(g(g(g(g(p))))) all prime, where g(n) = prime(n) - n - 1.

Source: https://oeis.org/A236066
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A236066 (Zhi-Wei Sun, Jan 18 2014): Conjecture: For any
integer m > 1, there are infinitely many chains p(1) < ... < p(m) of m primes with p(k+1) =
prime(p(k)) - p(k) - 1 for all 0 < k < m.

Conventions:
* The sequence has offset 1 (data 5, 98893, 1110709, 4231849, 5319707, 6763349, 7904087, 10823431,
  13893109, 15323939, 15544079, 15716713, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* A chain p(1) < ... < p(m) is a strictly increasing function c on `Fin m` (c i = p(i+1)) with
  prime values; the relation p(k+1) = prime(p(k)) - p(k) - 1 is written without subtraction as
  c(k+1) + c(k) + 1 = prime(c(k)).
* `Infinitely many chains` is `Set.Infinite` of the set of such functions.
* Only the general conjecture stated in the entry is formalized.
-/

namespace OMA.S_oeis_a236066

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A236066. -/
theorem main : ∀ m : ℕ, 1 < m → Set.Infinite {c : Fin m → ℕ | StrictMono c ∧ (∀ k, (c k).Prime) ∧
    ∀ k : Fin m, ∀ h : k.val + 1 < m, c ⟨k.val + 1, h⟩ + c k + 1 = pr (c k)} := by
  sorry

end OMA.S_oeis_a236066
