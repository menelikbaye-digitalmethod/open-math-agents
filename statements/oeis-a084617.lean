import Mathlib

/-!
# A084617: maximum number of unit-diameter circles packed in an n×n square

Source: https://oeis.org/A084617
Credit: @max-otc

The site says the terms for n > 5 are only conjectures. The statement fixes that conjecture as: for 1 ≤ n ≤ 16 the maximum equals the listed data.
Packing model: centers lie in [1/2, n-1/2]^2 and have pairwise Euclidean distance at least 1 (diameter 1 circles, disjoint interiors).
Offset 1, with n an integer side length.
Not stated here: any claim about values of n beyond the 16 listed terms.
-/

namespace OMA.S_oeis_a084617

/-- A finite set of centers is a valid packing of unit-diameter circles in the square of side n. -/
def IsPacking (n : ℕ) (S : Finset (ℝ × ℝ)) : Prop :=
  (∀ p ∈ S, 1/2 ≤ p.1 ∧ p.1 ≤ (n : ℝ) - 1/2 ∧ 1/2 ≤ p.2 ∧ p.2 ≤ (n : ℝ) - 1/2) ∧
  (∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ (p.1 - q.1)^2 + (p.2 - q.2)^2)

/-- Maximum number of circles of diameter 1 packable in a square of side n. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (ℝ × ℝ), S.card = k ∧ IsPacking n S}

/-- The listed OEIS data, indexed from offset 1. -/
def data : List ℕ := [1,4,9,16,25,36,49,68,86,106,128,152,181,216,247,280]

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 16 → a n = data.getD (n - 1) 0 := by
  sorry

end OMA.S_oeis_a084617
