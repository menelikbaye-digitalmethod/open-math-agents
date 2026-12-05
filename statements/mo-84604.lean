import Mathlib

open scoped BigOperators

namespace OMA.S_mo_84604

theorem main :
    ∀ {X : Type*} [Fintype X] (a b : X → ℝ),
      (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) →
      ((∑ x, a x * b x / (a x + b x)) ≤ (∑ x, min (a x) (b x)) ∧
       (∑ x, min (a x) (b x)) ≤ 2 * (∑ x, a x * b x / (a x + b x))) ∧
      (∀ c : ℝ, c < 2 →
        c * (∑ _ : Unit, (1 / 2 : ℝ) * (1 / 2 : ℝ) / ((1 / 2 : ℝ) + (1 / 2 : ℝ)))
          < (∑ _ : Unit, min (1 / 2 : ℝ) (1 / 2 : ℝ))) := by
  sorry

end OMA.S_mo_84604
