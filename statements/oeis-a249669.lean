import Mathlib

/-!
# A249669: a(n) = floor(prime(n)^(1+1/n)).

Source: https://oeis.org/A249669
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A249669 (M. F. Hasler, Nov 03 2014), Firoozbakht
conjecture in the equivalent form stated in the first comment: Firoozbakht's conjecture
(prime(n)^(1/n) is a decreasing function), is equivalent to say that prime(n+1) <= a(n).

Conventions:
* The sequence has offset 1 (data 4, 5, 8, 11, 17, 19, 25, 27, 32, 40, 42, 49, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* prime(n) is `pr n`; the real powers are `Real.rpow` (written ^ with a real exponent). The range
  is n >= 1. a(n) = floor(prime(n)^(1+1/n)) is `Nat.floor` of the real power; the statement
  formalized is the stated equivalent form prime(n+1) <= a(n).
-/

namespace OMA.S_oeis_a249669

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A249669. -/
theorem main : ∀ n : ℕ, 1 ≤ n → pr (n + 1) ≤ ⌊(pr n : ℝ) ^ (1 + 1 / (n : ℝ))⌋₊ := by
  sorry

end OMA.S_oeis_a249669
