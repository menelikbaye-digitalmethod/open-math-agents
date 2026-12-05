import Mathlib

/-!
# Numerically decomposing a function as a sum of non-integer powers

Source: https://mathoverflow.net/questions/248252
Credit: @marcusbuffett
-/

open Set

namespace OMA.S_mo_248252

/-- The assumed convergent expansion alone gives no finite-sample
identification guarantee. For every finite set of exact evaluations in
(0,1), two convergent power expansions can agree there and still have
lowest nonzero exponents 0 and −1. -/
theorem main :
    ∀ S : Finset ℝ, (S : Set ℝ) ⊆ Ioo 0 1 →
      (∃ (f g : ℝ → ℝ) (a b : ℕ → ℝ),
        a 0 ≠ 0 ∧ b 0 ≠ 0 ∧
        (∀ x ∈ Ioo (0 : ℝ) 1,
          HasSum (fun n => a n * x ^ (n : ℝ)) (f x) ∧
          HasSum (fun n => b n * x ^ ((n : ℝ) - 1)) (g x)) ∧
        (∀ x ∈ S, f x = g x)) := by
  sorry

end OMA.S_mo_248252
