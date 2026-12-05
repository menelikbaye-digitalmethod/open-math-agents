import Mathlib

namespace OMA.S_mo_114868

theorem main :
    ∀ {X : Type*} [MetricSpace X] [CompactSpace X]
      {p : X → ℂ}, Continuous p →
    ∀ η > 0, ∃ δ > 0, ∀ q : X → ℂ, Continuous q →
      (∀ x, dist (q x) (p x) < δ) →
      ∀ x, q x = 0 → ∃ y, p y = 0 ∧ dist x y < η := by
  sorry

end OMA.S_mo_114868
