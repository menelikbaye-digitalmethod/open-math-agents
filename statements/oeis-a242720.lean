import Mathlib

/-!
# A242720: Smallest even k such that the pair {k-3,k-1} is not a twin prime pair and lpf(k-1) > lpf(k-3) >= prime(n), where lpf = least prime factor (A020639).

Source: https://oeis.org/A242720
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A242720 (Vladimir Shevelev, May 21 2014), Vladimir
Shevelev, Jun 01 2014: Conjecture: a(n) <= prime(n)^4.

Conventions:
* The sequence has offset 2 (data 12, 38, 80, 212, 224, 440, 440, 854, 1250, 1460, 1742, 2282,
  ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* lpf(m), the least prime factor of m, is `Nat.minFac m` (equal to 1 for m = 1).
* a(n) is the smallest even k such that {k-3, k-1} is not a twin prime pair (k-3 and k-1 are not
  both prime) and lpf(k-1) > lpf(k-3) >= prime(n), so a(n) <= prime(n)^4 says that an even k <=
  prime(n)^4 with this property exists. The statement is for all n >= 2 (the offset).
-/

namespace OMA.S_oeis_a242720

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A242720. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, Even k ∧ k ≤ pr n ^ 4 ∧ ¬ ((k - 3).Prime ∧ (k - 1).Prime) ∧
    Nat.minFac (k - 3) < Nat.minFac (k - 1) ∧ pr n ≤ Nat.minFac (k - 3) := by
  sorry

end OMA.S_oeis_a242720
