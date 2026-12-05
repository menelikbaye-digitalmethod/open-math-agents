import OMAReductions.R_oeis_a144812_R1

/-!
A concrete integer with exactly central digit sum in every base from 2 to 10.
Credit: @mariebks. The 60-bit integer is (2^30-1) * 735525100.
-/

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a144812_R1.H1 := by
  unfold OMA.R_oeis_a144812_R1.H1 OMA.S_oeis_a144812.IdealThrough
  refine ⟨by decide, ?_⟩
  intro b hb hB
  interval_cases b <;> decide +kernel
