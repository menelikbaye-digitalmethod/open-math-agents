import OMAStatements.S_mo_428672
import Mathlib

open MeasureTheory
open scoped Pointwise

namespace OMA.P_mo_428672

lemma inner_pos {d : ℕ} (Ω : Set (Fin d → ℝ)) (k : (Fin d → ℝ) → ℝ) (hΩ : IsOpen Ω)
    (hk0 : ∀ x, 0 ≤ k x) (hkm : Measurable k) (hsymm : ∀ x, k x = k (-x))
    (y : Fin d → ℝ) (ω s : Fin d → ℝ) (hω : ω ∈ Ω) (hs : s ∈ OMA.S_mo_428672.essSupp k)
    (hy : ω + s = y) :
    (∫⁻ x in Ω, ENNReal.ofReal (k (x - y))) ≠ 0 := by
  intro h0
  set O : Set (Fin d → ℝ) := (fun z => y - z) ⁻¹' Ω with hO
  have hOo : IsOpen O := hΩ.preimage (continuous_const.sub continuous_id)
  have hsO : s ∈ O := by
    simp only [hO, Set.mem_preimage]
    rw [← hy]
    simpa using hω
  let g : (Fin d → ℝ) → ENNReal := O.indicator (fun z => ENNReal.ofReal (k z))
  have e1 : (∫⁻ x in Ω, ENNReal.ofReal (k (x - y))) = ∫⁻ x, g (y - x) := by
    rw [← lintegral_indicator hΩ.measurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ Ω
    · have hx' : y - x ∈ O := by simp [hO, hx]
      simp only [g, Set.indicator, hx, hx', if_true]
      rw [hsymm (x - y), neg_sub]
    · have hx' : y - x ∉ O := by simp [hO, hx]
      simp only [g, Set.indicator, hx, hx', if_false]
  have e2 : (∫⁻ x, g (y - x)) = ∫⁻ z in O, ENNReal.ofReal (k z) := by
    rw [lintegral_sub_left_eq_self g y]
    exact lintegral_indicator hOo.measurableSet _
  rw [e1, e2] at h0
  have hmeas : Measurable fun z => ENNReal.ofReal (k z) := ENNReal.measurable_ofReal.comp hkm
  rw [lintegral_eq_zero_iff hmeas] at h0
  have hkO : k =ᵐ[volume.restrict O] 0 := by
    filter_upwards [h0] with z hz
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hz ⊢
    exact le_antisymm hz (hk0 z)
  apply hs
  exact ⟨O, ⟨hOo, hkO⟩, hsO⟩

end OMA.P_mo_428672

theorem OMA.solution : type_of% @OMA.S_mo_428672.main := by
  intro d Ω k u hΩ hk0 hkm _ hum hsymm _ hout hin hint
  set S := OMA.S_mo_428672.essSupp k with hS
  have hA : IsOpen (Ω + S) := hΩ.add_right
  have hF : Measurable (Function.uncurry fun x y : Fin d → ℝ =>
      ENNReal.ofReal (|u y| ^ 2 * k (x - y))) := by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.mul
    · exact ((hum.comp measurable_snd).abs).pow_const 2
    · exact hkm.comp (measurable_fst.sub measurable_snd)
  rw [lintegral_lintegral_swap hF.aemeasurable] at hint
  have hmeasI : Measurable fun y => ∫⁻ x in Ω, ENNReal.ofReal (|u y| ^ 2 * k (x - y)) :=
    hF.lintegral_prod_left
  rw [lintegral_eq_zero_iff hmeasI] at hint
  have hAe : u =ᵐ[volume.restrict (Ω + S)] 0 := by
    filter_upwards [hint, ae_restrict_mem hA.measurableSet] with y hy hyA
    obtain ⟨ω, hω, s, hs, hys⟩ := hyA
    have hpos := OMA.P_mo_428672.inner_pos Ω k hΩ hk0 hkm hsymm y ω s hω hs hys
    have e : (∫⁻ x in Ω, ENNReal.ofReal (|u y| ^ 2 * k (x - y))) =
        ENNReal.ofReal (|u y| ^ 2) * ∫⁻ x in Ω, ENNReal.ofReal (k (x - y)) := by
      rw [← lintegral_const_mul]
      · congr 1
        funext x
        rw [ENNReal.ofReal_mul (by positivity)]
      · exact ENNReal.measurable_ofReal.comp (hkm.comp (measurable_id.sub_const y))
    simp only [Pi.zero_apply] at hy ⊢
    rw [e, mul_eq_zero] at hy
    rcases hy with hy | hy
    · rw [ENNReal.ofReal_eq_zero] at hy
      have : |u y| ^ 2 = 0 := le_antisymm hy (by positivity)
      simpa using this
    · exact absurd hy hpos
  rw [← Measure.restrict_add_restrict_compl (μ := volume) hA.measurableSet]
  exact ae_add_measure_iff.2 ⟨hAe, hout⟩
