import Mathlib

/-!
# Mapping smooth functions on an interval injectively to smooth functions on the circle

Source: https://mathoverflow.net/questions/394346
Credit: @marcusbuffett

The question asks whether there is an injective operation Φ sending every smooth function
f : [0, 1] → ℝ to a smooth function Φ(f) on the circle, preferably a simple one in the spirit
of the cosine transform (which reflects f and wraps it around the circle, but only preserves
continuity).

Smooth functions on [0, 1] are the functions that are C^∞ on the closed interval, and smooth
functions on the circle are the C^∞, 2π-periodic functions on ℝ. The statement: there is a
linear map Φ with these properties that is injective on smooth functions on [0, 1].
-/

namespace OMA.S_mo_394346

theorem main : ∃ Φ : (ℝ → ℝ) → (ℝ → ℝ),
    (∀ f g : ℝ → ℝ, Φ (f + g) = Φ f + Φ g) ∧ (∀ (c : ℝ) (f : ℝ → ℝ), Φ (c • f) = c • Φ f) ∧
    (∀ f : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Icc 0 1) →
      ContDiff ℝ (⊤ : ℕ∞) (Φ f) ∧ Function.Periodic (Φ f) (2 * Real.pi)) ∧
    ∀ f g : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Icc 0 1) →
      ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Icc 0 1) → Φ f = Φ g → Set.EqOn f g (Set.Icc 0 1) := by
  sorry

end OMA.S_mo_394346
