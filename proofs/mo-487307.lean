import OMAStatements.S_mo_487307
import Mathlib

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_487307.main := by
  let _ : MeasurableSpace Bool := ⊥
  let μ : Measure Bool := Measure.dirac false
  let _ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have measurableMap (f : Bool → Bool) : Measurable f := by
    intro s hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · simpa only [preimage_empty] using (MeasurableSet.empty : MeasurableSet (∅ : Set Bool))
    · simpa only [preimage_univ] using (MeasurableSet.univ : MeasurableSet (univ : Set Bool))
  let T : Bool ≃ᵐ Bool :=
    { toEquiv := Equiv.swap false true
      measurable_toFun := measurableMap _
      measurable_invFun := measurableMap _ }
  have fixedPoints : {b : Bool | T b = b} = ∅ := by
    ext b
    change (Equiv.swap false true b = b) ↔ False
    cases b <;> decide
  refine ⟨Bool, ⊥, μ, T, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨F, _, hmeas, hsep⟩ := h.countably_separated.exists_countable_separating
    have heq : (false : Bool) = true := hsep false (by simp) true (by simp) (by
      intro s hs
      rcases MeasurableSpace.measurableSet_bot_iff.mp (hmeas s hs) with rfl | rfl <;> simp)
    cases heq
  · intro s hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;>
      simp only [preimage_empty, preimage_univ]
  · rw [fixedPoints]
    exact MeasurableSet.empty
  · rw [fixedPoints, measure_empty]
  · let f : Lp ℂ ∞ μ := Lp.const ∞ μ 1
    have hf : f ≠ 0 := by
      have hnorm : ‖f‖ = 1 := by
        change ‖Lp.const ∞ μ (1 : ℂ)‖ = 1
        rw [Lp.norm_const ∞ μ (1 : ℂ) (by simp)]
        simp
      apply norm_ne_zero_iff.mp
      rw [hnorm]
      exact one_ne_zero
    refine ⟨f, hf, fun g ↦ ?_⟩
    have hgMeasurable : Measurable (g : Bool → ℂ) := (Lp.stronglyMeasurable g).measurable
    obtain ⟨c, hg⟩ := eq_const_of_measurable_bot hgMeasurable
    apply Filter.Eventually.of_forall
    intro b
    change f b * g b = g (T.symm b) * f b
    rw [congr_fun hg b, congr_fun hg (T.symm b), mul_comm]
