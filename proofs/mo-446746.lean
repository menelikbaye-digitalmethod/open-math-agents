import OMAStatements.S_mo_446746

open MeasureTheory Set Filter
open OMA.S_mo_446746

namespace RoughLoss

private theorem nonattainment : StrictMono jumpLoss ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) 1, fit s < fit t := by
  constructor
  · intro a b hab
    unfold jumpLoss
    split_ifs <;> linarith
  · intro t ht
    obtain ⟨ht0,ht1⟩ := ht
    by_cases h : t = 0
    · subst t
      exact ⟨1/2, by constructor <;> norm_num, by norm_num [fit,jumpLoss]⟩
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
      refine ⟨t/2, ⟨by linarith, by linarith⟩, ?_⟩
      unfold fit jumpLoss
      split_ifs <;> linarith

private def tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ) (t : ℝ) := P.real {z | t ≤ f z}

private theorem tail_int {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → ℝ) (M : ℝ) :
    IntegrableOn (tail P f) (Ioc 0 M) := by
  apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
  · apply (Measurable.ennreal_toReal (Antitone.measurable ?_)).aestronglyMeasurable
    exact fun _ _ h ↦ measure_mono (fun _ hz ↦ h.trans hz)
  · apply Eventually.of_forall
    intro t
    simp only [tail, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    apply measureReal_le_one

theorem result : type_of% @OMA.S_mo_446746.main := by
  refine ⟨nonattainment, ?_⟩
  intro Ω Θ _ P Q _ _ e ℓ M δ η he hℓ hM hb hδ
  have diff (θ : Θ) : |risk P e ℓ θ - risk Q e ℓ θ| ≤ M * δ := by
    let f := fun z ↦ ℓ (e θ z)
    have layer (μ : Measure Ω) [IsProbabilityMeasure μ] :
        risk μ e ℓ θ = ∫ t in Ioc 0 M, tail μ f t := by
      have hi : Integrable f μ := Integrable.of_bound
        (hℓ.measurable.comp (he θ)).aestronglyMeasurable M (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hb θ z).1]; exact (hb θ z).2)
      exact hi.integral_eq_integral_Ioc_meas_le (.of_forall fun z ↦ (hb θ z).1)
        (.of_forall fun z ↦ (hb θ z).2)
    rw [layer P, layer Q, ← integral_sub (tail_int P f M) (tail_int Q f M)]
    calc
      _ ≤ ∫ t in Ioc 0 M, ‖tail P f t - tail Q f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioc (0:ℝ) M, δ := by
        apply integral_mono ((tail_int P f M).sub (tail_int Q f M)).norm (by simp)
        intro t
        exact hδ θ {u | t ≤ ℓ u} (fun a b hab ha ↦ ha.trans (hℓ hab))
      _ = _ := by simp [Real.volume_real_Ioc_of_le hM]
  refine ⟨diff, ?_⟩
  intro u v huv
  linarith [(abs_le.mp (diff u)).2, (abs_le.mp (diff v)).1]

end RoughLoss

theorem OMA.solution : type_of% @OMA.S_mo_446746.main := RoughLoss.result
