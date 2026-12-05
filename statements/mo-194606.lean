import Mathlib

/-!
# Length of the binary representation of a primorial

Source: https://mathoverflow.net/questions/194606
Credit: @jaredwilder

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- p_n# is the product of the first n primes; with p_n = `Nat.nth Nat.Prime (n - 1)` it equals
  Mathlib `primorial p_n` (product of the primes up to p_n).
- The thread proposes n^n as the upper bound fixing the bit length up to a few bits; the claim
  stated is that it is an upper bound from n = 4 on (n = 1, 2, 3 fail trivially).
-/

namespace OMA.S_mo_194606

theorem main : ∀ n : ℕ, 4 ≤ n → primorial (Nat.nth Nat.Prime (n - 1)) ≤ n ^ n := by
  sorry

end OMA.S_mo_194606
