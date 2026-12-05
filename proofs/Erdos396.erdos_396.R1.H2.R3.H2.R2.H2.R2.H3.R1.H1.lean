import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1
import Mathlib
-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R2.H3.R1
-- Credit: @weed1231

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1.H1 := by
  intro p m hp
  congr 1
  ext j
  simp only [mem_filter, mem_Ico, mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, hc⟩
    have hle : p ^ j ≤ 2 * m := le_trans hc (by have := Nat.mod_le m (p ^ j); omega)
    exact ⟨⟨h1, Nat.le_log_of_pow_le hp hle⟩, hc⟩
  · rintro ⟨⟨h1, _⟩, hc⟩
    have hle : p ^ j ≤ 2 * m := le_trans hc (by have := Nat.mod_le m (p ^ j); omega)
    have hj : j < p ^ j := Nat.lt_pow_self hp
    exact ⟨⟨h1, by omega⟩, hc⟩
