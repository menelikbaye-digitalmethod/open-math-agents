import Mathlib

/-!
# Large centered modular roots of minus one

Source: https://mathoverflow.net/questions/308419
Credit: @marcusbuffett

This states that the ratio in the first question is unbounded even for positive coprime
pairs in the range a < b < 2a used in the second question. The quotient a/b modulo q is
expressed as the congruence αb = a modulo q, with α in the centered interval.
-/

namespace OMA.S_mo_308419

theorem main : ∀ B : ℝ, ∃ (a b : ℕ) (α : ℤ),
    0 < a ∧ a < b ∧ b < 2 * a ∧ a.Coprime b ∧
    (let q := a ^ 2 + b ^ 2;
     -(q : ℤ) ≤ 2 * α ∧ 2 * α < (q : ℤ) ∧
     Int.ModEq (q : ℤ) (α * b) a ∧ Int.ModEq (q : ℤ) (α ^ 2) (-1) ∧
     B < ((|α| : ℤ) : ℝ) / Real.sqrt (q : ℝ)) := by
  sorry

end OMA.S_mo_308419
