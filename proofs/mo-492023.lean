import OMAStatements.S_mo_492023

open OMA.S_mo_492023
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace MonotoneSingularControlProof

private theorem from_left (f : ℝ → ℝ) (hf : Monotone f)
    (hleft : ∀ t, ContinuousWithinAt f (Iic t) t) :
    Function.leftLim (through f hf) = f ∧
      (∀ s t : ℝ, s ≤ t →
        ((through f hf).measure (Ico s t)).toReal = f t - f s ∧
        ((through f hf).measure (Icc s t)).toReal = through f hf t - f s) ∧
      (∀ s : ℝ, ((through f hf).measure {s}).toReal = through f hf s - f s) := by
  have hback : Function.leftLim (through f hf) = f := by
    funext t
    exact (leftLim_rightLim (hf.tendsto_leftLim t)).trans (hleft t).leftLim_eq
  refine ⟨hback, ?_, ?_⟩
  · intro s t hst
    have hthrough : f s ≤ through f hf t := hf.le_rightLim hst
    rw [StieltjesFunction.measure_Ico, StieltjesFunction.measure_Icc, hback]
    exact ⟨ENNReal.toReal_ofReal (sub_nonneg.mpr (hf hst)),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hthrough)⟩
  · intro s
    rw [StieltjesFunction.measure_singleton, hback]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr (hf.le_rightLim le_rfl))

private theorem from_right (g : StieltjesFunction ℝ) :
    (∀ t : ℝ, ContinuousWithinAt (Function.leftLim g) (Iic t) t) ∧
      through (Function.leftLim g) g.mono.leftLim = g := by
  refine ⟨fun t => continuousWithinAt_leftLim_Iic (g.mono.tendsto_leftLim t), ?_⟩
  ext t
  exact (rightLim_leftLim (g.mono.tendsto_rightLim t)).trans (g.rightLim_eq t)

private theorem baseline_unchanged (g : StieltjesFunction ℝ) (baseline : ℝ) :
    (g + StieltjesFunction.const ℝ baseline).measure = g.measure := by
  simp

private theorem adapted_left {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ m)
    (X : ℝ → Ω → ℝ) (hX : Adapted 𝓕 X) (hmono : ∀ ω, Monotone fun t => X t ω) :
    Adapted 𝓕 (fun t ω => Function.leftLim (fun u => X u ω) t) := by
  intro t
  obtain ⟨seq, _, hbelow, hseq⟩ := exists_seq_strictMono_tendsto_nhdsWithin t
  refine @measurable_of_tendsto_metrizable Ω ℝ (𝓕 t) _ _ _ _ (fun n => X (seq n)) _ ?_ ?_
  · exact fun n => (hX (seq n)).mono (𝓕.mono (hbelow n).le) le_rfl
  · rw [tendsto_pi_nhds]
    exact fun ω => ((hmono ω).tendsto_leftLim t).comp hseq

private theorem adapted_right {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ m)
    [𝓕.IsRightContinuous] (X : ℝ → Ω → ℝ) (hX : Adapted 𝓕 X)
    (hmono : ∀ ω, Monotone fun t => X t ω) :
    Adapted 𝓕 (fun t ω => Function.rightLim (fun u => X u ω) t) := by
  intro t
  rw [← Filtration.IsRightContinuous.eq (𝓕 := 𝓕), 𝓕.rightCont_eq t, measurable_iff_comap_le]
  refine le_iInf₂ fun u htu => measurable_iff_comap_le.mp ?_
  obtain ⟨seq, _, hbetween, hseq⟩ := exists_seq_strictAnti_tendsto' htu
  have hseq' : Tendsto seq atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_mono_right (range_subset_iff.2 fun n => (hbetween n).1)
      (tendsto_nhdsWithin_range.2 hseq)
  refine @measurable_of_tendsto_metrizable Ω ℝ (𝓕 u) _ _ _ _ (fun n => X (seq n)) _ ?_ ?_
  · exact fun n => (hX (seq n)).mono (𝓕.mono (hbetween n).2.le) le_rfl
  · rw [tendsto_pi_nhds]
    exact fun ω => ((hmono ω).tendsto_rightLim t).comp hseq'

private noncomputable def delayedRevelation : Filtration ℝ (⊤ : MeasurableSpace Bool) where
  seq t := if 0 < t then ⊤ else ⊥
  mono' := by
    intro s t hst
    by_cases hs : 0 < s
    · simp [hs, hs.trans_le hst]
    · simp [hs]
  le' _ := le_top

private noncomputable def delayedAction (t : ℝ) (ω : Bool) : ℝ :=
  if 0 < t then (if ω then 1 else 0) else 0

private theorem example_adapted : Adapted delayedRevelation delayedAction := by
  intro t
  change Measurable[if 0 < t then ⊤ else ⊥] (delayedAction t)
  by_cases ht : 0 < t
  · rw [if_pos ht]
    exact measurable_from_top
  · have heq : delayedAction t = fun _ : Bool => (0 : ℝ) := by
      funext ω
      exact if_neg ht
    rw [if_neg ht, heq]
    exact measurable_const

private theorem example_mono (ω : Bool) : Monotone (fun t => delayedAction t ω) := by
  intro s t hst
  by_cases hs : 0 < s
  · simp [delayedAction, hs, hs.trans_le hst]
  · rcases ω <;> by_cases ht : 0 < t <;> simp [delayedAction, hs, ht]

private theorem example_left (ω : Bool) (t : ℝ) :
    ContinuousWithinAt (fun u => delayedAction u ω) (Iic t) t := by
  by_cases ht : 0 < t
  · refine (continuousWithinAt_const (b := if ω then (1 : ℝ) else 0)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with u hu
      exact if_pos hu
    · exact if_pos ht
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_mem ?_ (mem_Iic.mpr le_rfl)
    intro u hu
    exact if_neg (fun huu => ht (huu.trans_le hu))

private theorem example_right_zero (ω : Bool) :
    Function.rightLim (fun u => delayedAction u ω) 0 = (if ω then 1 else 0) := by
  apply rightLim_eq_of_tendsto
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with u hu
  exact (if_pos hu).symm

private theorem example_not_adapted :
    ¬ Adapted delayedRevelation (fun t ω => Function.rightLim (fun u => delayedAction u ω) t) := by
  intro h
  let s : Set Bool := (fun ω => Function.rightLim (fun u => delayedAction u ω) 0) ⁻¹' {1}
  have hs : MeasurableSet[⊥] s := by
    have h0 : MeasurableSet[if 0 < (0 : ℝ) then ⊤ else ⊥] s :=
      (h 0) (measurableSet_singleton (1 : ℝ))
    rw [if_neg (lt_irrefl (0 : ℝ))] at h0
    exact h0
  have htrue : true ∈ s := by simp [s, example_right_zero]
  have hfalse : false ∉ s := by simp [s, example_right_zero]
  rcases MeasurableSpace.measurableSet_bot_iff.mp hs with hempty | huniv
  · simp [hempty] at htrue
  · simp [huniv] at hfalse

end MonotoneSingularControlProof

theorem OMA.solution : type_of% @OMA.S_mo_492023.main :=
  by
  open MonotoneSingularControlProof in
  exact ⟨from_left, from_right, baseline_unchanged, adapted_left, adapted_right,
    ⟨delayedRevelation, delayedAction, example_adapted, example_mono, example_left,
      example_not_adapted⟩⟩
