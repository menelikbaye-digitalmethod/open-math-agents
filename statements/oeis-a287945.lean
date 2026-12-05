import Mathlib

/-!
# A287945: a(n) = largest prime q such that q | 2^p - 2 and p - 1 | q - 1, where p = prime(n).

Source: https://oeis.org/A287945
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A287945 (Thomas Ordowski, Sep 01 2017), first
conjecture: First conjecture: a(n) > prime(n) for all n > 6.

Conventions:
* The sequence has offset 1 (data 2, 3, 5, 7, 31, 13, 257, 73, 683, 113, 331, 109, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* a(n) is the largest prime q with q | 2^p - 2 and p - 1 | q - 1, where p = prime(n) (the set
  of such q is finite since 2^p - 2 > 0, and nonempty since q = p qualifies, as p divides
  2^p - 2); a(n) > p says that some such prime q exceeds p. The subtractions are not truncated
  for p >= 2.
-/

namespace OMA.S_oeis_a287945

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A287945. -/
theorem main : ∀ n : ℕ, 6 < n → ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ pr n - 2 ∧ pr n - 1 ∣ q - 1 ∧
    pr n < q := by
  sorry

end OMA.S_oeis_a287945
