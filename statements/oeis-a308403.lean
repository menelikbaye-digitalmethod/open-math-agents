import Mathlib

/-!
# A308403: Number of ways to write n as 6^i + 3^j + A008347(k), where i, j and k > 0 are nonnegative integers.

Source: https://oeis.org/A308403
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A308403 (Zhi-Wei Sun, May 25 2019), Conjecture 1:
Conjecture 1: a(n) > 0 for all n > 2. In other words, each n = 3,4,... can be written as 6^i + 3^j
+ prime(k) - prime(k-1) + ... + (-1)^(k-1)*prime(1), where i, j and k > 0 are nonnegative
integers.

Conventions:
* The sequence has offset 1 (data 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* A008347(k) = prime(k) - prime(k-1) + ... + (-1)^(k-1)*prime(1) is the helper `s k` (an integer
  sum over m = 1..k of (-1)^(k-m) * prime(m)). a(n) > 0 says that a representation with
  nonnegative integers i, j and k > 0 exists.
-/

namespace OMA.S_oeis_a308403

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- A008347(k) = prime(k) - prime(k-1) + ... + (-1)^(k-1) * prime(1), as an integer. -/
noncomputable def s (k : ℕ) : ℤ := ∑ m ∈ Finset.Icc 1 k, (-1) ^ (k - m) * (pr m : ℤ)

/-- The conjecture recorded in A308403. -/
theorem main : ∀ n : ℕ, 2 < n → ∃ i j k : ℕ, 0 < k ∧ (n : ℤ) = 6 ^ i + 3 ^ j + s k := by
  sorry

end OMA.S_oeis_a308403
