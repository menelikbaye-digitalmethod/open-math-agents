import Mathlib

/-! # What does the computation of irrationality and transcendentality via a fancy implementation of analytic Markov's property look like?
https://mathoverflow.net/questions/463756
-/
namespace OMA.S_mo_463756

/-- Precision at which the putative dyadic closeness evidence must fail. -/
def precision (q : ℚ) : ℕ := Nat.log 2 (5 * q.den ^ 2) + 1

/-- The sign branch can be selected entirely by rational arithmetic. -/
def below (q : ℚ) : Bool := decide (q < 0 ∨ q ^ 2 < 2)

theorem main : ∀ q : ℚ,
    ((q : ℝ) < Real.sqrt 2 ∨ Real.sqrt 2 < (q : ℝ)) ∧
    (if below q then (q : ℝ) + 1 / (2 : ℝ) ^ precision q ≤ Real.sqrt 2
     else Real.sqrt 2 + 1 / (2 : ℝ) ^ precision q ≤ (q : ℝ)) := by sorry

end OMA.S_mo_463756
