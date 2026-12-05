import OMAStatements.S_mo_241862

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_241862.main := by
  intro Ω mΩ P Q hP X hX t ht Y hY Pt Qt PY QY hAC hDensity
  let mPrefix := MeasurableSpace.comap Y inferInstance
  obtain ⟨f, hf, hfDensity⟩ := hDensity
  have : Pt.HaveLebesgueDecomposition Qt := by
    rw [← hfDensity]
    exact Measure.haveLebesgueDecomposition_withDensity Qt hf
  have hPt := Measure.withDensity_rnDeriv_eq Pt Qt hAC
  obtain ⟨g, hg, hFactor⟩ :=
    (Measure.measurable_rnDeriv Pt Qt).exists_eq_measurable_comp
  have hYtrim : Measurable[mPrefix] Y := Measurable.of_comap_le le_rfl
  have hMapP : @Measure.map _ _ mPrefix _ Y Pt = PY := map_trim_comap hY
  have hMapQ : @Measure.map _ _ mPrefix _ Y Qt = QY := map_trim_comap hY
  have hPathDensity : QY.withDensity g = PY := by
    ext1 B hB
    rw [withDensity_apply _ hB, ← hMapQ, @setLIntegral_map _ _ mPrefix _ Qt g Y B hB hg hYtrim,
      ← hMapP, Measure.map_apply hYtrim hB, ← hPt,
      withDensity_apply _ (hYtrim hB), hFactor]
    rfl
  have hPathAC : PY ≪ QY :=
    hPathDensity ▸ withDensity_absolutelyContinuous QY g
  have : PY.HaveLebesgueDecomposition QY := by
    rw [← hPathDensity]
    exact Measure.haveLebesgueDecomposition_withDensity QY hg
  have hPY := Measure.withDensity_rnDeriv_eq PY QY hPathAC
  have hFinite : (∫⁻ y, g y ∂QY) ≠ ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply g MeasurableSet.univ, hPathDensity]
    exact measure_ne_top PY _
  have hUnique : g =ᵐ[QY] PY.rnDeriv QY :=
    (withDensity_eq_iff hg.aemeasurable (Measure.measurable_rnDeriv PY QY).aemeasurable
      hFinite).mp (hPathDensity.trans hPY.symm)
  refine ⟨fun B hB ↦ ⟨Measure.map_apply hY hB, Measure.map_apply hY hB⟩, hPathAC, hPY, ?_⟩
  rw [hFactor]
  exact ae_of_ae_map hY.aemeasurable hUnique
