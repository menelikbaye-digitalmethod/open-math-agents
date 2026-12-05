import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3_H3_R1

/-!
# The natural-floor criterion for a nonnegative real bound

`n ≤ ⌊x⌋₊` is exactly `(n : ℝ) ≤ x` when `x ≥ 0`.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3_H3_R1.H1 := by
  intro n x hx
  exact (Nat.le_floor_iff hx).symm
