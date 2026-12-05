import Mathlib

/-!
# Contraction of the measure of nonconvexity

Source: https://mathoverflow.net/questions/435446
Credit: @marcusbuffett
-/

namespace OMA.S_mo_435446

open scoped BigOperators

open EMetric Metric Filter Set Topology

/-- The Eisenfeld–Lakshmikantham measure of nonconvexity, using extended
Hausdorff distance so that the definition also applies to unbounded sets. -/
noncomputable def nonconvexity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set E) : ENNReal := hausdorffEDist (closure (convexHull ℝ A)) A

theorem main :
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (A : Set E) (T : E → E) (L : NNReal),
      A.Nonempty → LipschitzWith L T →
      closure (convexHull ℝ (T '' A)) ⊆ T '' closure (convexHull ℝ A) →
      nonconvexity (T '' A) ≤ (L : ENNReal) * nonconvexity A) ∧
    (∃ (C : Set ℝ) (T : ℝ → ℝ) (X : ℕ → Set ℝ),
      MapsTo T C C ∧ Antitone X ∧
      (∀ n, X n ⊆ C ∧ IsClosed (X n) ∧ ¬ Convex ℝ (X n) ∧ MapsTo T (X n) (X n)) ∧
      Tendsto (fun n => nonconvexity (X n)) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_435446
