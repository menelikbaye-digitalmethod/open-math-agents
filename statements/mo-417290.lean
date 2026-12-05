import Mathlib

/-! # Tightly placed sphere caps
https://mathoverflow.net/questions/417290

An exact iterated integral in every dimension. At each stage the remaining
integration region is clipped by a closed spherical cap.
-/
namespace OMA.S_mo_417290
open MeasureTheory
open scoped ENNReal
abbrev S (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1
noncomputable def uniform (d : ℕ) : Measure (S d) :=
  ProbabilityTheory.cond (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).toSphere Set.univ
noncomputable def capIntegral {d : ℕ} (r : ℝ) : ℕ → Set (S d) → ℝ≥0∞
  | 0, _ => 1
  | n+1, A => ∫⁻ x in A, capIntegral r n (A ∩ Metric.closedBall x r) ∂uniform d
theorem main : ∀ (d n : ℕ), 0 < n → ∀ r : ℝ, 0 < r →
  (Measure.pi fun _ : Fin n => uniform d) {x | ∀ i j, dist (x i) (x j) ≤ r} =
    capIntegral (d := d) r n Set.univ := by sorry
end OMA.S_mo_417290
