import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card

/-!
# Circle discrepancy for a fixed unimodular lattice

Source: Stanley Yao Xiao, https://mathoverflow.net/questions/356238 (CC BY-SA 4.0).
Use squared radius X. The conjectural exponent is stated in its usual epsilon sense. The constant and the starting radius may depend on the lattice and on epsilon.
-/

namespace OMA.S_mo_356238

noncomputable def latticeCount (a b c d X : ℝ) : ℕ :=
  Set.ncard {z : ℤ × ℤ |
    (a * z.1 + b * z.2) ^ 2 + (c * z.1 + d * z.2) ^ 2 ≤ X}

theorem main : ∀ a b c d : ℝ, |a * d - b * c| = 1 →
    ∀ ε : ℝ, 0 < ε → ∃ C R : ℝ, 0 < C ∧ ∀ X : ℝ, R ≤ X →
      |(latticeCount a b c d X : ℝ) - Real.pi * X| ≤ C * X ^ (1 / 4 + ε) := by
  sorry

end OMA.S_mo_356238
