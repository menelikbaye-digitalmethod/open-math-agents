import Mathlib

/-!
# Branch dependence of logarithmic powers

Source: https://mathoverflow.net/questions/463240

On any complex slice, the logarithmic power of a nonzero base is
independent of the choice of logarithm exactly for integer exponents.
Thus this logarithmic construction cannot give a branch-independent
octonion or sedenion power even on a single complex slice, for example
for exponent 3 + 4i.
-/

namespace OMA.S_mo_463240

def IndependentOfLog (z w : ℂ) : Prop :=
  ∀ a b : ℂ, Complex.exp a = z → Complex.exp b = z →
    Complex.exp (w * a) = Complex.exp (w * b)

theorem main :
    (∀ z w : ℂ, z ≠ 0 → (IndependentOfLog z w ↔ ∃ n : ℤ, w = (n : ℂ))) ∧
    (∀ z : ℂ, z ≠ 0 → ¬ IndependentOfLog z (3 + 4 * Complex.I)) := by
  sorry

end OMA.S_mo_463240
