import Mathlib

/-!
# Quadratic patterns in summands of Goldbach's conjecture

Source: https://mathoverflow.net/questions/426188
Credit: @SwetoFill
-/

namespace OMA.S_mo_426188

/-- First summands of ordered prime pairs with sum `n`. -/
def goldbachPrimes (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun p => p.Prime ∧ (n - p).Prime

/-- Sum of the Legendre symbols over the ordered representations of `n`. -/
def quadraticSum (n : ℕ) : ℤ :=
  ∑ p ∈ goldbachPrimes n,
    if h : (n - p).Prime then
      letI : Fact (n - p).Prime := ⟨h⟩
      legendreSym (n - p) (p : ℤ)
    else 0

/-- On even integers with at least one representation, the mean Legendre symbol tends to zero. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (quadraticSum n : ℝ) / ((goldbachPrimes n).card : ℝ))
      (Filter.atTop ⊓ Filter.principal {n | Even n ∧ (goldbachPrimes n).Nonempty})
      (nhds 0) := by
  sorry

end OMA.S_mo_426188
