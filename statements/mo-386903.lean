import Mathlib

/-! Source: https://mathoverflow.net/questions/386903 -/

open Polynomial

namespace OMA.S_mo_386903

def MultipleZero (f : ℝ → ℝ) (x : ℝ) : Prop :=
  f x = 0 ∧ deriv f x = 0

/-- Polynomial expressions in the exponential or logarithm inherit a
repeated-root test by changing variables. The exponential requires a
positive repeated root of the associated polynomial. In degree two this
combines the usual discriminant condition with a sign test on the vertex. -/
theorem main :
    (∀ p : ℝ[X],
      ((∃ x : ℝ, MultipleZero (fun t => p.eval (Real.exp t)) x) ↔
        ∃ y : ℝ, 0 < y ∧ p.eval y = 0 ∧ p.derivative.eval y = 0) ∧
      ((∃ x : ℝ, 0 < x ∧ MultipleZero (fun t => p.eval (Real.log t)) x) ↔
        ∃ y : ℝ, p.eval y = 0 ∧ p.derivative.eval y = 0)) ∧
    (∀ a b c : ℝ, a ≠ 0 →
      ((∃ x : ℝ, MultipleZero (fun t => a * Real.exp t ^ 2 + b * Real.exp t + c) x) ↔
        discrim a b c = 0 ∧ 0 < -b / (2 * a)) ∧
      ((∃ x : ℝ, 0 < x ∧ MultipleZero (fun t => a * Real.log t ^ 2 + b * Real.log t + c) x) ↔
        discrim a b c = 0)) := by sorry

end OMA.S_mo_386903
