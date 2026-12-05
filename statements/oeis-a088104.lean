import Mathlib

/-!
# A088104: Smallest n-digit prime beginning with prime(n), or 0 if no such prime exists.

Source: https://oeis.org/A088104
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A088104 (Amarnath Murthy, Sep 24 2003): Conjecture: No
term is zero.

Conventions:
* The sequence has offset 1 (data 2, 31, 503, 7001, 11003, 130003, 1700021, 19000013, 230000003,
  2900000017, 31000000027, 370000000003, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* An n-digit number beginning with prime(n) is prime(n)*10^(n-L) + t with L the number of decimal
  digits of prime(n) and 0 <= t < 10^(n-L) (L <= n always holds). No term is zero when such a
  prime exists for every n >= 1.
-/

namespace OMA.S_oeis_a088104

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A088104. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧
    (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime := by
  sorry

end OMA.S_oeis_a088104
