import Mathlib

/-!
# A308411: Number of ways to write n as 2^i*3^j + A008347(k), where i, j and k > 0 are nonnegative integers.

Source: https://oeis.org/A308411
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A308411 (Zhi-Wei Sun, May 25 2019): Conjecture: a(n) >
0 for all n > 1.

Conventions:
* The sequence has offset 1 (data 0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 3, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* A008347(k) = prime(k) - prime(k-1) + ... + (-1)^(k-1)*prime(1) is the helper `s k` (an integer
  sum over m = 1..k of (-1)^(k-m) * prime(m)). a(n) > 0 says that a representation with
  nonnegative integers i, j and k > 0 exists.
-/

namespace OMA.S_oeis_a308411

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- A008347(k) = prime(k) - prime(k-1) + ... + (-1)^(k-1) * prime(1), as an integer. -/
noncomputable def s (k : ℕ) : ℤ := ∑ m ∈ Finset.Icc 1 k, (-1) ^ (k - m) * (pr m : ℤ)

/-- The conjecture recorded in A308411. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ i j k : ℕ, 0 < k ∧ (n : ℤ) = 2 ^ i * 3 ^ j + s k := by
  sorry

end OMA.S_oeis_a308411
