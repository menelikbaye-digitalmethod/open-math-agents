import Mathlib

/-!
# A291690: Least positive integer g which is a primitive root modulo prime(n) and also a primitive root modulo prime(n+1).

Source: https://oeis.org/A291690
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A291690 (Zhi-Wei Sun, Aug 29 2017), part (i), first
sentence: (i) For any distinct primes p and q, there is a positive integer g not exceeding
sqrt(4*p*q+1) such that g is a primitive root modulo p and also a primitive root modulo q.

Conventions:
* The sequence has offset 1 (data 5, 2, 3, 17, 2, 6, 3, 10, 10, 3, 13, 13, ...).
* An integer g is a primitive root modulo a prime P when its residue class has multiplicative
  order P - 1 in `ZMod P` (`orderOf`).
* g <= sqrt(4*p*q+1) is written as g^2 <= 4*p*q + 1.
* Only the first sentence of part (i) is formalized; the second sentence is a separate refinement.
-/

namespace OMA.S_oeis_a291690

/-- The conjecture recorded in A291690. -/
theorem main : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∃ g : ℕ, 0 < g ∧ g ^ 2 ≤ 4 * p * q + 1 ∧
    orderOf ((g : ℕ) : ZMod p) = p - 1 ∧ orderOf ((g : ℕ) : ZMod q) = q - 1 := by
  sorry

end OMA.S_oeis_a291690
