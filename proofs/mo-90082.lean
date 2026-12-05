import OMAStatements.S_mo_90082
import Mathlib
open MeasureTheory Filter OMA.S_mo_90082
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_90082.main := by
  intro X m μ _ ℱ f hf hpos a b hab
  have he (n : ℕ) : eLpNorm (f n) 1 μ = ENNReal.ofReal (∫ x, f 0 x ∂μ) := by
    have hi := hf.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
    simp only [setIntegral_univ] at hi
    rw [hi, eLpNorm_one_eq_lintegral_enorm, ofReal_integral_eq_lintegral_ofReal (hf.integrable n) (hpos n)]
    apply lintegral_congr_ae
    filter_upwards [hpos n] with x hx
    exact Real.enorm_eq_ofReal hx
  have hc := hf.submartingale.ae_tendsto_limitProcess (R := Real.toNNReal (∫ x, f 0 x ∂μ)) (fun n => (he n).le)
  suffices h : ∀ᵐ x ∂μ, x ∉ oscillations f a b by simpa using ae_iff.mp h
  filter_upwards [hc] with x hx
  intro h
  rcases h with ⟨hh, hl⟩
  by_cases hc' : ℱ.limitProcess f μ x < b
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually (gt_mem_nhds hc'))
    obtain ⟨r, hr, hb⟩ := hh N
    exact (not_lt_of_ge hb) (hN r hr)
  · have hd : a < ℱ.limitProcess f μ x := lt_of_lt_of_le hab (le_of_not_gt hc')
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually (lt_mem_nhds hd))
    obtain ⟨r, hr, ha⟩ := hl N
    exact (not_lt_of_ge ha) (hN r hr)
