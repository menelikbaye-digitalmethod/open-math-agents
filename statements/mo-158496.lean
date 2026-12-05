import Mathlib
namespace OMA.S_mo_158496
 theorem main :
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (φ : ℝ → X → X) (x y : X),
    x ≠ y →
    (∀ t : ℝ, Function.Surjective (φ t)) →
    (∀ ε : ℝ, 0 < ε →
      ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
        ∀ a b : X, dist (φ t a) (φ t b) < ε) →
    False := by
  sorry
end OMA.S_mo_158496
