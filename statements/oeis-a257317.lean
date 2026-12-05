import Mathlib

/-!
# A257317: Number of unordered ways to write n as the sum of two distinct elements of the set {floor(x/3): 3*x-1 and 3*x+1 are twin prime} one of which is even.

Source: https://oeis.org/A257317
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A257317 (Zhi-Wei Sun, Apr 25 2015): Conjecture: a(n) >
0 for all n > 0.

Conventions:
* The sequence has offset 1 (data 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, ...).
* The set of the OEIS name is `S`: the numbers floor(x/3) (natural-number division `x / 3`) with
  3*x - 1 and 3*x + 1 both prime. a(n) > 0 says that n = a + b for two distinct elements a, b of S
  one of which is even.
-/

namespace OMA.S_oeis_a257317

/-- The set {floor(x/3): 3*x-1 and 3*x+1 are twin prime}. -/
def S : Set ℕ := {y : ℕ | ∃ x : ℕ, (3 * x - 1).Prime ∧ (3 * x + 1).Prime ∧ y = x / 3}

/-- The conjecture recorded in A257317. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
  sorry

end OMA.S_oeis_a257317
