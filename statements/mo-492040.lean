import Mathlib

/-! # Designing a loss function in the form of a linear combination
https://mathoverflow.net/questions/492040

No universally convergent choice of weights under the stated smoothness/sign assumptions:
there are smooth data with an attained constrained maximum for which no finite weight
is exact, and even noise-free gradient steps from a particular start fail for *every*
sequence of positive weights (including history-dependent choices) and step sizes.
-/
namespace OMA.S_mo_492040

def loss (f g : ℝ → ℝ) (w x : ℝ) := -w * g x - f x

theorem main : ∃ (f g : ℝ → ℝ) (a : ℝ),
    ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ g ∧
    (∀ x, 0 ≤ f x) ∧ (∀ x, g x ≤ 0) ∧
    (∃ z, g z = 0 ∧ ∀ y, g y = 0 → f y ≤ f z) ∧
    (∀ w : ℝ, 0 < w → ∀ z, g z = 0 → ¬ IsLocalMin (loss f g w) z) ∧
    ∀ (w η x : ℕ → ℝ), (∀ k, 0 < w k) → (∀ k, 0 < η k) → x 0 = a →
      (∀ k, x (k+1) = x k - η k * deriv (loss f g (w k)) (x k)) →
      ¬ ∃ z, g z = 0 ∧ Filter.Tendsto x Filter.atTop (nhds z) := by sorry

end OMA.S_mo_492040
