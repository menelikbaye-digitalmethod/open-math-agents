import Mathlib

/-!
# A192789: Number of distinct solutions of 4/p = 1/a + 1/b + 1/c in positive integers satisfying 1<=a<=b<=c where p is the n-th prime.

Source: https://oeis.org/A192789
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A192789 (Charles R Greathouse IV, Jul 10 2011), the
conjecture that a(n) > 0 for all n: The Erdos-Straus conjecture is equivalent to the conjecture
that a(n) > 0 for all n.

Conventions:
* The sequence has offset 1 (data 1, 3, 2, 7, 9, 4, 4, 11, 21, 7, 19, 9, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* a(n) > 0 says that 4/p = 1/a + 1/b + 1/c for some integers 1 <= a <= b <= c, where p = prime(n);
  the equation is stated in `ℚ`. The range is n >= 1 (the offset).
-/

namespace OMA.S_oeis_a192789

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A192789. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / pr n = 1 / a + 1 / b + 1 / c := by
  sorry

end OMA.S_oeis_a192789
