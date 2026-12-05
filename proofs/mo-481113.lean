import OMAStatements.S_mo_481113
import Mathlib
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_481113.main := by
  intro T E Ω _ _ _ _ _ _ μ _ P _ X φ g l _ _ _ hφ hg _ _ _ U Z R hU hZ hR hb hdom hX hc
  let b := fun u => ∫ t, R u t * φ t ∂μ
  let c := ∫ t, g t * φ t ∂μ
  let F : E × ℝ → ℝ := fun p => b p.1 + c * p.2
  have hF : Measurable F := (hb.comp measurable_fst).add (measurable_const.mul measurable_snd)
  have hid : (fun ω => ∫ t, X ω t * φ t ∂μ) = F ∘ (fun ω => (U ω, Z ω)) := by
    funext ω
    change (∫ t, X ω t * φ t ∂μ) = b (U ω) + c * Z ω
    have h1 : Integrable (fun t => R (U ω) t * φ t) μ := ((hR (U ω)).mul hφ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun t => g t * φ t) μ := (hg.mul hφ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ = ∫ t, R (U ω) t * φ t + Z ω * (g t * φ t) ∂μ := by
        apply integral_congr_ae
        filter_upwards with t
        rw [hX]; ring
      _ = _ := by rw [integral_add h1 (h2.const_mul (Z ω)), integral_const_mul]; dsimp [b,c]; ring
  rw [hid, ← Measure.map_map hF (hU.prodMk hZ)]
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hzero
  rw [Measure.map_apply hF hA]
  apply hdom
  rw [Measure.prod_apply (hF hA)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards with u
  change volume ((fun x : ℝ => c * x) ⁻¹' ((fun y : ℝ => b u + y) ⁻¹' A)) = 0
  rw [Real.volume_preimage_mul_left hc, (measurePreserving_add_left volume (b u)).measure_preimage hA.nullMeasurableSet, hzero, mul_zero]
