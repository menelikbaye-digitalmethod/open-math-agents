import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3
-- Credit: @SulkBash, original ternary budget proof.
open Finset
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3.H3 := by
  intro m e P hP h3 E
  let T := P.filter (fun p => 3 ∣ p+1)
  have hT : 3^T.card ∣ ∏ p ∈ T, (p+1) := by
    rw [← prod_const]
    exact prod_dvd_prod_of_dvd _ _ (fun p hp => (mem_filter.mp hp).2)
  have h := hT.trans (prod_dvd_prod_of_subset T P _ (filter_subset _ _))
  have hd := dvd_mul_of_dvd_right h ((2^m+1)*(1+3^e))
  rw [E, show 2^(m+1)*3^e*(∏ p ∈ P,p) = 3^e*(2^(m+1)*∏ p ∈ P,p) by ring] at hd
  have hc : Nat.Coprime 3 (2^(m+1)*∏ p ∈ P,p) :=
    ((by decide : Nat.Coprime 3 2).pow_right _).mul_right
      (Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes Nat.prime_three (hP p hp).1).2 fun h => h3 (by simpa [h] using hp))
  exact (Nat.pow_dvd_pow_iff_le_right (by decide)).1 ((hc.pow_left _).dvd_of_dvd_mul_right hd)
