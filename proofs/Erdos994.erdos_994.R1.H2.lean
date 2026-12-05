import OMAReductions.R_Erdos994_erdos_994_R1

-- Credit: @steveDOTdigital
/-! The decreasing tail unions retain the uniform mass bound, while their intersection has measure zero. -/

open Filter MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos994_erdos_994_R1.H2 := by
  intro B hB hmeas mass vanish
  let U (n : ℕ) := ⋃ j ≥ n, B j
  have anti : Antitone U := fun _ _ h => iUnion₂_subset fun j hj =>
    subset_iUnion₂ (s := fun j (_ : _ ≤ j) => B j) j (h.trans hj)
  have low : (2 : ℝ≥0∞)⁻¹ ≤ volume (⋂ n, U n) := by
    rw [anti.measure_iInter (fun n => (MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => hmeas j).nullMeasurableSet) ⟨0, ne_top_of_le_ne_top
        (by simp [Real.volume_Ioo]) (measure_mono (iUnion₂_subset fun j _ => hB j))⟩]
    refine le_iInf fun n => (mass n).trans (measure_mono ?_)
    exact subset_iUnion₂ (s := fun j (_ : n ≤ j) => B j) n le_rfl
  have null : volume (⋂ n, U n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [vanish] with x h hx
    exact (frequently_atTop.2 fun N => by simpa using mem_iUnion₂.1 (mem_iInter.1 hx N)) h
  rw [null] at low
  norm_num at low
