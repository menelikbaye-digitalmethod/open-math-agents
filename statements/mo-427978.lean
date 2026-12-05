import Mathlib
open Set

namespace OMA.S_mo_427978

/-- Under the continuity and monotonicity hypotheses of MathOverflow 427978,
strictly increasing target values between `f(0)` and `f(1)` have strictly
ordered solutions in `[0,1]`. This justifies reusing a previous solution as a
left bracket, but does not claim an algorithmic complexity improvement.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (k : ℕ) (f : ℝ → ℝ) (c : Fin k → ℝ) (hf : ContinuousOn f (Icc 0 1)) (hm : MonotoneOn f (Icc 0 1)) (hc : StrictMono c) (hlo : ∀ i, f 0 < c i) (hhi : ∀ i, c i < f 1),
    ∃ a : Fin k → ℝ, (∀ i, a i ∈ Icc 0 1 ∧ f (a i) = c i) ∧ StrictMono a := by
  sorry

end OMA.S_mo_427978
