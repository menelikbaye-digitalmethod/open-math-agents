import Mathlib

/-!
# A239451: a(n) = |{1 < k < sqrt(n)*log(n): prime(n) + C(prime(k)-1, (prime(k)-1)/2) is prime}|, where C(2j,j) = (2j)!/(j!)^2.

Source: https://oeis.org/A239451
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A239451 (Zhi-Wei Sun, Mar 19 2014), part (i): (i) a(n)
> 0 for all n > 4.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 0, 2, 1, 4, 1, 3, 4, 2, 2, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* The bound 1 < k < sqrt(n)*log(n) is a comparison of real numbers (`Real.sqrt`, `Real.log`).
  C(prime(k)-1, (prime(k)-1)/2) is `Nat.choose (prime(k) - 1) ((prime(k) - 1) / 2)` (an exact
  division for k > 1).
* a(n) > 0 says that a number k with the property in the OEIS name exists; this existence
  statement is what is formalized.
-/

namespace OMA.S_oeis_a239451

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A239451. -/
theorem main : ∀ n : ℕ, 4 < n → ∃ k : ℕ, 1 < k ∧ (k : ℝ) < Real.sqrt n * Real.log n ∧
    (pr n + Nat.choose (pr k - 1) ((pr k - 1) / 2)).Prime := by
  sorry

end OMA.S_oeis_a239451
