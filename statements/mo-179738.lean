import Mathlib

/-!
# Family of (Cumulative Distribution) Functions

Source: https://mathoverflow.net/questions/179738
Credit: @marcusbuffett
-/

namespace OMA.S_mo_179738

open scoped BigOperators

/-- Three plateau heights provide a fixed-size parameterization. Threshold
values are assigned symmetrically so reflection holds pointwise. -/
noncomputable def plateau (a b c x : ℝ) : ℝ :=
  if x ≤ 1 / 5 then 0 else if x ≤ 2 / 5 then a
  else if x < 3 / 5 then b else if x < 4 / 5 then c else 1

def Heights (a b c : ℝ) : Prop := 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 1

theorem main :
    (∀ a b c, Heights a b c →
      Monotone (plateau a b c) ∧ plateau a b c 0 = 0 ∧ plateau a b c 1 = 1) ∧
    (∀ a b c d e f, Heights a b c → Heights d e f →
      Heights (a * d) (b * e) (c * f) ∧
      ∀ x, plateau a b c x * plateau d e f x = plateau (a * d) (b * e) (c * f) x) ∧
    (∀ a b c, Heights a b c →
      Heights (1 - c) (1 - b) (1 - a) ∧
      ∀ x, 1 - plateau a b c (1 - x) = plateau (1 - c) (1 - b) (1 - a) x) ∧
    Function.Injective (fun p : ℝ × ℝ × ℝ => plateau p.1 p.2.1 p.2.2) := by
  sorry

end OMA.S_mo_179738
