import Mathlib

/-!
# A242277: Least positive primitive root g < prime(n) mod prime(n) such that g is the sum of the first k primes for some k > 0, or 0 if such a number g does not exist.

Source: https://oeis.org/A242277
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A242277 (Zhi-Wei Sun, May 10 2014): According to the
conjecture in A242266, a(n) should be positive for all n > 1.

Conventions:
* The sequence has offset 1 (data 0, 2, 2, 5, 2, 2, 5, 2, 5, 2, 17, 2, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* An integer g is a primitive root modulo a prime P when its residue class has multiplicative
  order P - 1 in `ZMod P` (`orderOf`). a(n) is positive when a primitive root g < prime(n) modulo
  prime(n) that is the sum of the first k primes for some k > 0 exists.
-/

namespace OMA.S_oeis_a242277

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A242277. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ g k : ℕ, 0 < k ∧ g = ∑ i ∈ Finset.Icc 1 k, pr i ∧ g < pr n ∧
    orderOf ((g : ℕ) : ZMod (pr n)) = pr n - 1 := by
  sorry

end OMA.S_oeis_a242277
