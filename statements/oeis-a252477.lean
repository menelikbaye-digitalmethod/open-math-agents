import Mathlib

/-!
# A252477: Integer part of 1/(sqrt(prime(n+1))-sqrt(prime(n))).

Source: https://oeis.org/A252477
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A252477 (M. F. Hasler, Dec 31 2014), Andrica conjecture
quoted in the first comment: Andrica's conjecture states that sqrt(prime(n+1))-sqrt(prime(n)) < 1
for all n.

Conventions:
* The sequence has offset 1 (data 3, 1, 2, 1, 3, 1, 4, 2, 1, 5, 1, 3, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* The square roots are real (`Real.sqrt`); the range is n >= 1 (the offset).
-/

namespace OMA.S_oeis_a252477

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A252477. -/
theorem main : ∀ n : ℕ, 1 ≤ n → Real.sqrt (pr (n + 1)) - Real.sqrt (pr n) < 1 := by
  sorry

end OMA.S_oeis_a252477
