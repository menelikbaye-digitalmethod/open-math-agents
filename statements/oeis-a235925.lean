import Mathlib

/-!
# A235925: Primes p with q = prime(p) - p + 1 and r = prime(q) - q + 1 both prime.

Source: https://oeis.org/A235925
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A235925 (Zhi-Wei Sun, Jan 17 2014): Conjecture: For any
integer m > 1, there are infinitely many chains p(1) < p(2) < ... < p(m) of m primes with p(k+1) =
prime(p(k)) - p(k) + 1 for all 0 < k < m.

Conventions:
* The sequence has offset 1 (data 2, 3, 5, 17, 23, 41, 61, 83, 181, 271, 311, 337, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* A chain p(1) < ... < p(m) is a strictly increasing function c on `Fin m` (c i = p(i+1)) with
  prime values; the relation p(k+1) = prime(p(k)) - p(k) + 1 is written without subtraction as
  c(k+1) + c(k) = prime(c(k)) + 1.
* `Infinitely many chains` is `Set.Infinite` of the set of such functions.
* Only the general conjecture stated in the entry is formalized (the terms of the sequence itself
  are the first members p of such chains of length 3, without the monotonicity requirement).
-/

namespace OMA.S_oeis_a235925

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A235925. -/
theorem main : ∀ m : ℕ, 1 < m → Set.Infinite {c : Fin m → ℕ | StrictMono c ∧ (∀ k, (c k).Prime) ∧
    ∀ k : Fin m, ∀ h : k.val + 1 < m, c ⟨k.val + 1, h⟩ + c k = pr (c k) + 1} := by
  sorry

end OMA.S_oeis_a235925
