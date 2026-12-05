import Mathlib

/-!
# A385175: Cubes using at most three distinct digits, not ending in 0.

Source: https://oeis.org/A385175
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A385175 (Gonzalo Martínez, Jun 20 2025): Conjecture:
a(26) = 3163316636166336 is the largest term with nonzero digits

Conventions:
* The sequence has offset 1 (data 1, 8, 27, 64, 125, 216, 343, 512, 729, 1331, 2744, 3375, ...).
* The terms are the cubes x^3 (x >= 1) using at most three distinct decimal digits (the finset of
  `Nat.digits 10 (x ^ 3)` has at most 3 elements) and not ending in 0. A term with nonzero digits
  has no digit 0 at all. The conjecture says that every cube whose digits are all nonzero and take
  at most three distinct values is at most 3163316636166336 (= a(26), which is itself such a
  cube).
-/

namespace OMA.S_oeis_a385175

/-- The conjecture recorded in A385175. -/
theorem main : ∀ x : ℕ, 0 ∉ Nat.digits 10 (x ^ 3) →
    (Nat.digits 10 (x ^ 3)).toFinset.card ≤ 3 →
    x ^ 3 ≤ 3163316636166336 := by
  sorry

end OMA.S_oeis_a385175
