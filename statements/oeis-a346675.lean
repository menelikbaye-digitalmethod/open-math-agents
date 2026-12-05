import Mathlib

/-!
# OEIS A346675: each term greater than 4 appears at least twice

Source: https://oeis.org/A346675
Credit: @max-otc

Claim: in A346675, the first differences of A088176, every term greater than 4 occurs at least twice, i.e. at two different indices.
Conventions: offset 1, so a n = A088176(n+1) - A088176(n) for n ≥ 1. A088176 lists the primes whose previous two primes form a twin prime pair. Values are in ℤ.
Caveat: `Nat.nth` returns 0 past the end of a finite set, so the definition is only faithful to the OEIS sequence if there are infinitely many twin primes (which the OEIS assumes).
-/

namespace OMA.S_oeis_a346675

/-- The k-th prime, 0-indexed: P 0 = 2, P 1 = 3, ... -/
noncomputable def P (k : ℕ) : ℕ := Nat.nth Nat.Prime k

/-- A088176 with offset 1: the n-th prime whose previous two primes differ by 2. -/
noncomputable def A088176 (n : ℕ) : ℕ :=
  P (Nat.nth (fun k => 2 ≤ k ∧ P (k - 1) = P (k - 2) + 2) (n - 1))

/-- A346675 with offset 1: first differences of A088176. -/
noncomputable def a (n : ℕ) : ℤ := (A088176 (n + 1) : ℤ) - (A088176 n : ℤ)

theorem main : ∀ n : ℕ, 1 ≤ n → a n > 4 → ∃ m : ℕ, 1 ≤ m ∧ m ≠ n ∧ a m = a n := by
  sorry

end OMA.S_oeis_a346675
