import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1

/-!
# Step Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H1

`IsUnitaryPerfect n` includes `0 < n`, and the unitary-divisor product formula
`∏_{p ∣ n} (1 + p ^ e_p) = 2 n` is `ucnt1052_formula` of reduction Erdos1052.erdos_1052.R3.H2.R2.
-/

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1.H1 :=
  fun n h => ⟨h.2, OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n h⟩
