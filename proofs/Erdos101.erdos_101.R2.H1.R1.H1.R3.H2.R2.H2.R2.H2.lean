import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2.H2 := by
  intro I f k hk
  have hconst : ∑ i ∈ I, k = I.card * k := Finset.sum_const_nat (fun _ _ => rfl)
  have hle : ∑ i ∈ I, k ≤ ∑ i ∈ I, f i := Finset.sum_le_sum hk
  rw [hconst, Nat.mul_comm] at hle
  exact hle
