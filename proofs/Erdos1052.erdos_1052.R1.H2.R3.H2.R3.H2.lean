import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3

/-!
# Step Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H2

Split off the factor at `p` on both sides: `1 + p ^ e p` divides the left side, hence `2 ^ (a + 1) * (p ^ e p * ∏_{q ≠ p} q ^ e q)`; as `1 + p ^ e p` is coprime to `p ^ e p`, it divides `2 ^ (a + 1) * ∏_{q ≠ p} q ^ e q`.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R3
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3.H2 := by
  intro a P e h p hp
  have hsplit : ∏ q ∈ P, q ^ e q = p ^ e p * ∏ q ∈ P.erase p, q ^ e q :=
    (Finset.mul_prod_erase P (fun q => q ^ e q) hp).symm
  have hsplit1 : ∏ q ∈ P, (1 + q ^ e q) = (1 + p ^ e p) * ∏ q ∈ P.erase p, (1 + q ^ e q) :=
    (Finset.mul_prod_erase P (fun q => 1 + q ^ e q) hp).symm
  have hdvd : 1 + p ^ e p ∣ 2 ^ (a + 1) * ∏ q ∈ P, q ^ e q := by
    rw [← h, hsplit1]
    exact (dvd_mul_right _ _).mul_left _
  have hdvd' : 1 + p ^ e p ∣ p ^ e p * (2 ^ (a + 1) * ∏ q ∈ P.erase p, q ^ e q) := by
    have e2 : 2 ^ (a + 1) * ∏ q ∈ P, q ^ e q =
        p ^ e p * (2 ^ (a + 1) * ∏ q ∈ P.erase p, q ^ e q) := by
      rw [hsplit]; ring
    rwa [e2] at hdvd
  have hcop : Nat.Coprime (1 + p ^ e p) (p ^ e p) :=
    Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
  exact hcop.dvd_of_dvd_mul_left hdvd'
