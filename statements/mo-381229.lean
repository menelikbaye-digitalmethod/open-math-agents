import Mathlib

/-! Source: https://mathoverflow.net/questions/381229 -/

open ArithmeticFunction

namespace OMA.S_mo_381229

def AbsSummable (f : ArithmeticFunction ℂ) : Prop := Summable fun n : ℕ => ‖f n‖

/-- Complete multiplicativity is a sufficient condition for absolute
summability of the inverse. Absolute summability alone is insufficient. -/
theorem main :
    (∀ f g : ArithmeticFunction ℂ, f 1 = 1 →
      (∀ a b : ℕ, f (a * b) = f a * f b) → f * g = 1 →
      AbsSummable f → AbsSummable g) ∧
    (∃ f g : ArithmeticFunction ℂ, f * g = 1 ∧ AbsSummable f ∧ ¬ AbsSummable g) := by sorry

end OMA.S_mo_381229
