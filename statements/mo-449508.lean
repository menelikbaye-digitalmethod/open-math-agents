import Mathlib

namespace OMA.S_mo_449508

open MeasureTheory Set
open scoped NNReal ENNReal Topology

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev MeasFns {n : ℕ} (A : Set (E n)) := {f : A → ℝ // Measurable f}

def shifted {n : ℕ} {A : Set (E n)} (f v : MeasFns A) : MeasFns A :=
  ⟨fun x ↦ f.val x + v.val x, f.property.add v.property⟩

def shy {n : ℕ} {A : Set (E n)} (S : Set (MeasFns A)) : Prop :=
  letI : MeasurableSpace (MeasFns A) := borel _
  ∃ (B : Set (MeasFns A)), S ⊆ B ∧ MeasurableSet B ∧
    ∃ (ν : Measure (MeasFns A)), IsProbabilityMeasure ν ∧
      (∃ K : Set (MeasFns A), IsCompact K ∧ ν Kᶜ = 0) ∧
      ∀ v : MeasFns A, ν ((fun f ↦ shifted f v) ⁻¹' B) = 0

noncomputable def gaugeMeasure {n : ℕ} (A : Set (E n)) (h : ℝ≥0 → ℝ≥0∞) : Measure A :=
  Measure.mkMetric (fun r ↦ h r.toNNReal)

theorem main : ∀ (n : ℕ) (A : Set (E n)) (h : ℝ≥0 → ℝ≥0∞), Monotone h →
    (∀ r > 0, 0 < h r) → (∀ r, ContinuousWithinAt h (Ici r) r) →
    0 < gaugeMeasure A h univ → gaugeMeasure A h univ < ∞ →
    shy {f : MeasFns A | Integrable f.val (gaugeMeasure A h)} := by
  sorry

end OMA.S_mo_449508
