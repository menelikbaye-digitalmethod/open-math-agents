import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1

/-!
# Step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R1.H3

Let `o` be the odd part of `p + 1`. It divides `p + 1`, hence the left side, hence
`2 ^ (a+1-k) * (d * ∏_T q)`; being odd, it divides `d * ∏_T q`. Split `∏_T q` into the primes dividing
`p + 1` and the rest; every prime `q ∈ T` with `q ∤ p + 1` is coprime to `o ∣ p + 1`, so `o` divides
`d * ∏_{q ∈ T, q ∣ p+1} q`.
-/

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R1
-- Credit: @SulkBash

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1.H3 := by
  rintro d k a T ⟨-, hT, heq⟩ p hp
  have hodvd : ordCompl[2] (p + 1) ∣ p + 1 := Nat.ordCompl_dvd (p + 1) 2
  have hdvdP : p + 1 ∣ ∏ q ∈ T, (1 + q) := by
    rw [add_comm]
    exact dvd_prod_of_mem (fun q => 1 + q) hp
  have ho2 : ordCompl[2] (p + 1) ∣ 2 ^ (a + 1 - k) * (d * ∏ q ∈ T, q) := by
    have h := hodvd.trans (hdvdP.mul_left (2 ^ a + 1))
    rw [heq, mul_assoc] at h
    exact h
  have hcop2 : Nat.Coprime (ordCompl[2] (p + 1)) (2 ^ (a + 1 - k)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_ordCompl Nat.prime_two (by omega)).symm
  have h1 : ordCompl[2] (p + 1) ∣ d * ∏ q ∈ T, q := hcop2.dvd_of_dvd_mul_left ho2
  rw [← prod_filter_mul_prod_filter_not T (fun q => q ∣ p + 1), ← mul_assoc] at h1
  have hcopP2 : Nat.Coprime (ordCompl[2] (p + 1))
      (∏ q ∈ T.filter (fun q => ¬ q ∣ p + 1), q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hqT, hqn⟩ := mem_filter.mp hq
    apply Nat.Coprime.symm
    rw [(hT q hqT).1.coprime_iff_not_dvd]
    exact fun h => hqn (h.trans hodvd)
  exact hcopP2.dvd_of_dvd_mul_right h1
