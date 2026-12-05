import Mathlib

namespace OMA.S_mo_382944

/-- What is the purpose of converting a level-set function into a signed distance function?
https://mathoverflow.net/questions/382944

Reinitialization preserves the sign partition and the interface, while calibrating the
magnitude of the level-set function to the distance to the interface. -/
theorem main :
    ∀ (n : ℕ) (Ω A : Set (EuclideanSpace ℝ (Fin n)))
      (f : EuclideanSpace ℝ (Fin n) → ℝ),
      A ⊆ Ω → (frontier A).Nonempty →
      (∀ x ∈ Ω, (0 < f x ↔ x ∈ interior A) ∧ (f x = 0 ↔ x ∈ frontier A)) →
      let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
        @ite ℝ (x ∈ A) (Classical.propDecidable _) (Metric.infDist x (frontier A))
          (-Metric.infDist x (frontier A))
      (∀ x ∈ Ω, |φ x| = Metric.infDist x (frontier A)) ∧
      {x ∈ Ω | φ x = 0} = Ω ∩ frontier A ∧
      (∀ x ∈ Ω, (0 < φ x ↔ 0 < f x) ∧ (φ x < 0 ↔ f x < 0)) := by sorry

end OMA.S_mo_382944
