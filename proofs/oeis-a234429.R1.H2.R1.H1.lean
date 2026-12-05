import OMAReductions.R_oeis_a234429_R1_H2_R1
import Mathlib

open OMA.S_oeis_a234429
/-! Each `m ≤ 112` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a234429_R1_H2_R1.H1 := by
  intro m h0 h1 hN
  interval_cases m <;> try omega
  · exact ⟨7, by norm_num, by decide +kernel⟩
  · exact ⟨43, by norm_num, by decide +kernel⟩
  · exact ⟨83, by norm_num, by decide +kernel⟩
  · exact ⟨313, by norm_num, by decide +kernel⟩
  · exact ⟨1667, by norm_num, by decide +kernel⟩
  · exact ⟨6833, by norm_num, by decide +kernel⟩
  · exact ⟨22133, by norm_num, by decide +kernel⟩
  · exact ⟨89417, by norm_num, by decide +kernel⟩
  · exact ⟨191833, by norm_num, by decide +kernel⟩
  · exact ⟨1728583, by norm_num, by decide +kernel⟩
  · exact ⟨3143167, by norm_num, by decide +kernel⟩
  · exact ⟨13747687, by norm_num, by decide +kernel⟩
