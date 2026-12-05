import Mathlib

/-!
# A241604: Least Fibonacci number smaller than prime(n)/2 which is a quadratic nonresidue modulo prime(n), or 0 if such a Fibonacci number does not exist.

Source: https://oeis.org/A241604
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A241604 (Zhi-Wei Sun, Apr 26 2014): According to the
conjecture in A241568, a(n) should be positive for all n > 2.

Conventions:
* The sequence has offset 1 (data 0, 0, 2, 3, 2, 2, 3, 2, 5, 2, 3, 2, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* a(n) is positive when a Fibonacci number F = `Nat.fib k` with F < prime(n)/2 (written 2*F <
  prime(n)) that is a quadratic nonresidue modulo prime(n) exists; a quadratic nonresidue modulo
  the prime P is a residue class that is not a square in `ZMod P` (such a class is nonzero).
-/

namespace OMA.S_oeis_a241604

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A241604. -/
theorem main : ∀ n : ℕ, 2 < n → ∃ k : ℕ, 2 * Nat.fib k < pr n ∧ ¬ IsSquare ((Nat.fib k : ℕ) : ZMod (pr n)) := by
  sorry

end OMA.S_oeis_a241604
