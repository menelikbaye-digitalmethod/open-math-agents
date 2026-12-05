import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R2.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R2.H3.R3
-- Credit: @MrSeizy
-- H1 := ∀ (I : Finset ℕ) (f : ℕ → ℕ) (M : ℕ), (∀ i ∈ I, f i ≤ M) → ∑ i ∈ I, f i ≤ M * I.card

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3.H1 := by
  intro I f M hf
  calc
    ∑ i ∈ I, f i ≤ ∑ _i ∈ I, M := Finset.sum_le_sum fun i hi => hf i hi
    _ = M * I.card := by simp [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]

