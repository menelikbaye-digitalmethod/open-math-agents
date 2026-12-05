import OMAStatements.S_mo_103199
import Mathlib

open MeasureTheory Set

namespace OMA.P_mo_103199

noncomputable def box (a : ℝ) : ℝ → ℝ := (Ioc 0 a).indicator (fun _ => a⁻¹)

theorem box_integrable (a : ℝ) : Integrable (box a) := by
  unfold box
  exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc

theorem box_integral (a : ℝ) (ha : 0 < a) : (∫ x in Ioi (0 : ℝ), box a x) = 1 := by
  unfold box
  rw [integral_indicator_const _ measurableSet_Ioc, measureReal_def, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.2 Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal ha.le, smul_eq_mul, mul_inv_cancel₀ ha.ne']

noncomputable def boxD (a : ℝ) (ha : 0 < a) : OMA.S_mo_103199.Density :=
  ⟨box a, (box_integrable a).integrableOn,
    Filter.Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => (inv_pos.2 ha).le) _,
    box_integral a ha⟩

end OMA.P_mo_103199

open OMA.P_mo_103199 in
theorem OMA.solution : type_of% @OMA.S_mo_103199.main := by
  intro τ hτ
  refine ⟨⟨fun f => (f.2.1.mono_set (Ioi_subset_Ioi hτ.le)).toL1 f.val,
    fun f => Integrable.coeFn_toL1 _, fun f g => ?_⟩, ?_⟩
  · rw [L1.dist_eq_integral_dist, OMA.S_mo_103199.partialVariation]
    apply integral_congr_ae
    filter_upwards [Integrable.coeFn_toL1 (f.2.1.mono_set (Ioi_subset_Ioi hτ.le)),
      Integrable.coeFn_toL1 (g.2.1.mono_set (Ioi_subset_Ioi hτ.le))] with x hx1 hx2
    rw [hx1, hx2, Real.dist_eq]
  · have hτ2 : 0 < τ / 2 := by linarith
    refine ⟨boxD τ hτ, boxD (τ / 2) hτ2, ?_, ?_⟩
    · intro h
      have h' : ∀ᵐ x ∂(volume.restrict (Ioo (τ / 2) τ)), box τ x = box (τ / 2) x :=
        ae_restrict_of_ae_restrict_of_subset
          (fun x hx => (show (0 : ℝ) < x by linarith [hx.1])) h
      rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at h'
      have hsub : Ioo (τ / 2) τ ⊆ {a | ¬(a ∈ Ioo (τ / 2) τ → box τ a = box (τ / 2) a)} := by
        intro x hx
        simp only [mem_setOf_eq, _root_.not_imp]
        refine ⟨hx, ?_⟩
        have h1 : x ∈ Ioc 0 τ := ⟨by linarith [hx.1], hx.2.le⟩
        have h2 : x ∉ Ioc 0 (τ / 2) := fun h => by linarith [h.2, hx.1]
        simp only [box, indicator_of_mem h1, indicator_of_notMem h2]
        exact (inv_pos.2 hτ).ne'
      have := measure_mono_null hsub h'
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
      linarith
    · unfold OMA.S_mo_103199.partialVariation
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      have h1 : x ∉ Ioc 0 τ := fun h => by linarith [h.2, mem_Ioi.1 hx]
      have h2 : x ∉ Ioc 0 (τ / 2) := fun h => by linarith [h.2, mem_Ioi.1 hx]
      simp [boxD, box, indicator_of_notMem h1, indicator_of_notMem h2]
