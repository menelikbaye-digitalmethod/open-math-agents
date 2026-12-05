import OMAReductions.R_OeisA219023_conjecture_4_R1_H2_R1
import Mathlib


/-! Each `n ≤ 20030` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA219023_conjecture_4_R1_H2_R1.H1 := by
  intro n h0 hN
  interval_cases n
  · refine ⟨20347, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨22271, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20509, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20021, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20177, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20107, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20663, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23117, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20641, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20129, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20771, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨21211, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20357, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20849, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨21193, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20627, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20051, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20857, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20149, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20063, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20089, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20551, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨22697, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20029, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20479, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20507, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20323, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20177, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20759, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20233, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
