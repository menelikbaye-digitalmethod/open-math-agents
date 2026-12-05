import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1_H1_R1

-- Credit: @eltociear
-- For x ≥ 0, n ≤ ⌊x⌋₊ ↔ (n : ℝ) ≤ x is Mathlib's Nat.le_floor_iff.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1_H1_R1.H1 := fun _ _ hx => (Nat.le_floor_iff hx).symm
