import OMAReductions.R_Kakeya_kakeya_set_conjecture_R4
import Mathlib

-- Reduction Kakeya.kakeya_set_conjecture.R4.H2.R1 of step Kakeya.kakeya_set_conjecture.R4.H2.
--
-- The step is the restricted-type Kakeya maximal estimate in dimensions at least three:
-- the spherical integral of the maximal tube average of an indicator is controlled by
-- volume A to the power 1 / n. It splits into a geometric volume lemma and the analytic
-- core estimate.
--
-- H1 is the uniform tube-volume lower bound at the sharp scale: every unit-direction
-- tube of radius d contains volume at least c * d ^ (n - 1) for a constant c depending
-- only on the dimension. The matching upper bound is already proved in the R4 module.
-- H2 is the same maximal estimate with the tube volume in the denominator replaced by
-- the deterministic quantity c * d ^ (n - 1); the constant C may depend on the chosen
-- normalization c. H2 carries the open Kakeya content.
-- From H1 each maximal ratio is pointwise bounded by its frozen-denominator version,
-- and the comparison lifts through the spherical integral because the pushed-forward
-- sphere measure sees only unit directions.

namespace OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1

open MeasureTheory Filter Metric
open scoped ENNReal

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ ω x : EuclideanSpace ℝ (Fin n), ‖ω‖ = 1 →
      ENNReal.ofReal (c * δ ^ (n - 1)) ≤
        volume (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ)

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ η : ℝ, 0 < η → ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet A → volume A ≠ ∞ →
      (∫⁻ ω, (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
        ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (n - 1)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤
        ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) *
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ^
            (1 - 1 / (n : ℝ))

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R4.H2 := by
  intro h1 h2 n hn η hη
  obtain ⟨c, hc, hlow⟩ := h1 n hn
  obtain ⟨C, hC, hbound⟩ := h2 n hn η hη c hc
  refine ⟨C, hC, fun δ hδ hδ1 A hmA hAfin => ?_⟩
  have hpw : ∀ ω : EuclideanSpace ℝ (Fin n), ‖ω‖ = 1 →
      (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
        ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) /
        volume (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ)) ≤
      (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
        ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (n - 1))) := by
    intro ω hω
    refine iSup_mono fun x => ENNReal.div_le_div_left (hlow δ hδ hδ1 ω x hω) _
  have hsph : MeasurableSet (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.isClosed_sphere.measurableSet
  have hembed : MeasurableEmbedding (Subtype.val :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)) :=
    MeasurableEmbedding.subtype_coe hsph
  have hae : ∀ᵐ ω ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val),
      (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
        ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) /
        volume (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ)) ≤
      (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
        ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (n - 1))) :=
    hembed.ae_map_iff.mpr
      (Filter.Eventually.of_forall fun s => hpw s.val (by
        have h := Metric.mem_sphere.mp s.property
        rwa [dist_zero_right] at h))
  exact le_trans (MeasureTheory.lintegral_mono_ae hae) (hbound δ hδ hδ1 A hmA hAfin)

end OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1
