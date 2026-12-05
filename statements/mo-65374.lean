import Mathlib

open scoped BigOperators InnerProductSpace

namespace OMA.S_mo_65374

def localPoints {E : Type*} [PseudoMetricSpace E] (s : Set E) (x : E) (r : ℝ) : Set E :=
  {y ∈ s | dist y x ≤ r}

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    (∀ (s : Set E) (x : E) (r : ℝ),
      (affineSpan ℝ (localPoints s x r) = ⊤ ∧ x ∈ convexHull ℝ (localPoints s x r)) ↔
      ∃ t : Set E, t ⊆ s ∧ AffineIndependent ℝ ((↑) : t → E) ∧
        affineSpan ℝ t = ⊤ ∧ x ∈ convexHull ℝ t ∧ ∀ y ∈ t, dist y x ≤ r) ∧
    (∀ (s : Finset E) (x : E), affineSpan ℝ (s : Set E) = ⊤ → x ∈ convexHull ℝ (s : Set E) →
      ∃ r ∈ s.image (fun p => dist p x),
        (affineSpan ℝ (localPoints (s : Set E) x r) = ⊤ ∧
          x ∈ convexHull ℝ (localPoints (s : Set E) x r)) ∧
        ∀ q : ℝ, affineSpan ℝ (localPoints (s : Set E) x q) = ⊤ →
          x ∈ convexHull ℝ (localPoints (s : Set E) x q) → r ≤ q) ∧
    (∀ (s : Finset E) (x c : E) (R : ℝ) (w : E → ℝ),
      (∀ y ∈ s, R ≤ ‖y - c‖^2) → (∀ y ∈ s, 0 ≤ w y) →
      (∑ y ∈ s, w y) = 1 → (∑ y ∈ s, w y • y) = x →
      let L := 2 * ⟪c,x⟫_ℝ + R - ‖c‖^2;
      L ≤ (∑ y ∈ s, w y * ‖y‖^2) ∧
      (L = (∑ y ∈ s, w y * ‖y‖^2) ↔ ∀ y ∈ s, w y ≠ 0 → ‖y - c‖^2 = R)) := by
  sorry

end OMA.S_mo_65374
