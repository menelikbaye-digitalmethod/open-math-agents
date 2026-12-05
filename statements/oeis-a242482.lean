import Mathlib

/-!
# OEIS A242482: complement of A242483 (with 1 excluded)

Source: https://oeis.org/A242482

Credit: @max-otc

Claim: apart from the number 1, A242482 is the complement of A242483. Here A242482 is the set of n with
A242481(n) = 1 and A242483 is the set of n with A242481(n) = 2, where
A242481(n) = ((n(n+1)/2) mod n + sigma(n) mod n + antisigma(n) mod n) / n, and antisigma(n) = n(n+1)/2 - sigma(n).
Conventions: offset 1; the statement ranges over n ≥ 2 (1 has A242481(1) = 0 and is in neither set).
The ℕ subtraction is safe since sigma(n) ≤ n(n+1)/2, and the ℕ division is exact.
-/

namespace OMA.S_oeis_a242482

/-- A242481(n) -/
def A242481 (n : ℕ) : ℕ :=
  ((n * (n + 1) / 2) % n + (ArithmeticFunction.sigma 1 n) % n
    + (n * (n + 1) / 2 - ArithmeticFunction.sigma 1 n) % n) / n

/-- A242482: numbers n ≥ 1 with A242481(n) = 1. -/
def A242482 (n : ℕ) : Prop := 1 ≤ n ∧ A242481 n = 1

/-- A242483: numbers n ≥ 1 with A242481(n) = 2. -/
def A242483 (n : ℕ) : Prop := 1 ≤ n ∧ A242481 n = 2

open Classical in
instance : DecidablePred A242482 := fun n => by unfold A242482; infer_instance

theorem main : ∀ n : ℕ, 2 ≤ n → (A242482 n ↔ ¬ A242483 n) := by
  sorry

end OMA.S_oeis_a242482
