import Mathlib
/-! # Projection of BV function
Source: https://mathoverflow.net/questions/328754

We represent the given jump measure by its rank-one density with respect to
its total variation measure μ. Projection is on the output side. For a unit
vector a the map y ↦ ⟪a,y⟫ a is the orthogonal projection onto ℝa.
The result gives equality of densities, zero residual operator norm, and
equality and zero residual for the measure evaluated on every set (via
Bochner integration). No additional property of BV is needed.
-/
namespace OMA.S_mo_328754
noncomputable def tensor {N : ℕ} (a b : EuclideanSpace ℝ (Fin N)) :=
  (innerSL ℝ b).smulRight a

theorem main : ∀ {N : ℕ} (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N)))
    (a b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
    (∀ x, ‖a x‖ = 1) → (∀ x, ‖b x‖ = 1) →
    (∀ x, (tensor (a x) (a x)).comp (tensor (a x) (b x)) = tensor (a x) (b x) ∧
      ‖tensor (a x) (b x) - (tensor (a x) (a x)).comp (tensor (a x) (b x))‖ = 0) ∧
    (∀ s : Set (EuclideanSpace ℝ (Fin N)),
      (∫ x in s, (tensor (a x) (a x)).comp (tensor (a x) (b x)) ∂μ) =
        (∫ x in s, tensor (a x) (b x) ∂μ) ∧
      ‖(∫ x in s, tensor (a x) (b x) ∂μ) -
        (∫ x in s, (tensor (a x) (a x)).comp (tensor (a x) (b x)) ∂μ)‖ = 0) := by sorry
end OMA.S_mo_328754
