import Mathlib

/-!
# Constant Heisenberg overlap in dimension two

Source: https://mathoverflow.net/questions/2897
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This is the d = 2 case. The three expressions are the overlaps with
shift, phase, and shift followed by phase. The squared moduli are 1/3.
-/

namespace OMA.S_mo_2897

theorem main :
    ∃ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 ∧
      Complex.normSq (star a*b + star b*a) = 1/3 ∧
      Complex.normSq (star a*a - star b*b) = 1/3 ∧
      Complex.normSq (star a*b - star b*a) = 1/3 := by
  sorry

end OMA.S_mo_2897