import Mathlib
/-! # Dividing a convex region to minimize average distances
https://mathoverflow.net/questions/202779

Diameter-sensitive additive bounds for both cross-evaluation gaps. -/
namespace OMA.S_mo_202779
open MeasureTheory
open scoped ENNReal
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def Feasible {n : ℕ} (C : Set Plane) (A : Fin n → Set Plane) : Prop :=
  (∀ i, MeasurableSet (A i) ∧ volume (A i) = 1 / (n : ℝ≥0∞)) ∧
  Set.PairwiseDisjoint Set.univ A ∧ (⋃ i, A i) = C
noncomputable def cost {n : ℕ} (p : Fin n → Plane) (k : ℕ) (A : Fin n → Set Plane) : ℝ :=
  ∑ i, ∫ x in A i, dist x (p i) ^ k
 theorem main : ∀ {n : ℕ}, 0 < n → ∀ (C : Set Plane), Convex ℝ C → MeasurableSet C → volume C = 1 →
  ∀ (p : Fin n → Plane), Function.Injective p → (∀ i, p i ∈ C) →
  ∀ (D : ℝ), 0 < D → (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D) →
  ∀ (A B : Fin n → Set Plane), Feasible C A → Feasible C B →
  (∀ T, Feasible C T → cost p 1 A ≤ cost p 1 T) →
  (∀ T, Feasible C T → cost p 2 B ≤ cost p 2 T) →
  cost p 2 A - cost p 2 B ≤ D^2/4 ∧ cost p 1 B - cost p 1 A ≤ D/4 := by sorry
end OMA.S_mo_202779
