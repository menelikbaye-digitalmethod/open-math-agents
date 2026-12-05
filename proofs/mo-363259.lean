import OMAStatements.S_mo_363259

open MeasureTheory OMA.S_mo_363259 in
theorem OMA.solution : type_of% @OMA.S_mo_363259.main := by
  intro m n k r eps hn hk hkn hr hr1 heps μ hm
  split
  · rw [← hm,Measure.map_apply (measurable_pi_apply _) Metric.isClosed_closedBall.measurableSet]
    apply measure_mono
    intro z hz x hx
    have hnorm : ‖z ⟨0,hn⟩‖ ≤ eps-r := by simpa [Metric.mem_closedBall,dist_zero_right] using hz
    exact ⟨{⟨0,hn⟩},by simp,by simpa using hk,by simpa using (norm_sub_le (z ⟨0,hn⟩) x).trans (by linarith)⟩
  · exact bot_le
