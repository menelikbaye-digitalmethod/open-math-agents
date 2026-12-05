import OMAReductions.R_oeis_a392116_R1_H2_R1
import Mathlib


/-! Each `k ≤ 17` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a392116_R1_H2_R1.H1 := by
  intro k h0 hN
  interval_cases k
  · refine ⟨113, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨1669, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨1327, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨15683, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨35617, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨89689, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨404597, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨461717, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨1100977, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨1388483, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨492113, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨6752623, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨6958667, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨11981443, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨4652353, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨20285099, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
  · refine ⟨52721113, by norm_num, by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩
    interval_cases q <;> norm_num
