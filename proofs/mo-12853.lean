import OMAStatements.S_mo_12853
import Mathlib

open MeasureTheory OMA.S_mo_12853
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_12853.main) := by
  intro h
  let u (a : ℝ) : ℝ → ℝ≥0∞ := (Set.Icc a (a + 1)).indicator 1
  have ud (a : ℝ) : IsDensity (u a) := ⟨measurable_one.indicator measurableSet_Icc,
    by simp [u, lintegral_indicator measurableSet_Icc]⟩
  obtain ⟨μ, -, h1, h2, h3⟩ := h (u 1) (u 1) (u 3) (ud 1) (ud 1) (ud 3)
  let I := Set.Icc (1 : ℝ) (1 + 1)
  have us (a : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
      volume.withDensity (u a) s = volume (s ∩ Set.Icc a (a + 1)) := by
    simp [u, withDensity_indicator_one measurableSet_Icc, hs]
  have z1 : μ (Prod.fst ⁻¹' Iᶜ) = 0 := by
    rw [← Measure.map_apply measurable_fst measurableSet_Icc.compl, h1, us 1 measurableSet_Icc.compl]; simp
  have z2 : μ (Prod.snd ⁻¹' Iᶜ) = 0 := by
    rw [← Measure.map_apply measurable_snd measurableSet_Icc.compl, h2, us 1 measurableSet_Icc.compl]; simp
  have m1 : μ ((fun p : ℝ × ℝ => p.1 / p.2) ⁻¹' Set.Icc 3 (3 + 1)) = 1 := by
    rw [← Measure.map_apply (f := fun p : ℝ × ℝ => p.1 / p.2) (measurable_fst.div measurable_snd) measurableSet_Icc, h3, us 3 measurableSet_Icc]; simp
  refine one_ne_zero (m1.symm.trans (measure_mono_null (fun p hp => ?_) (measure_union_null z1 z2)))
  by_contra hc
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not, I, Set.mem_Icc] at hc
  linarith [(le_div_iff₀ (by linarith : (0 : ℝ) < p.2)).1 hp.1]
