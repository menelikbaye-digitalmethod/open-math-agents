import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H2_R2.H2 := by
  intro c a S hc ha b u h
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact (Nat.not_odd_zero) hc
  have hc2 : ¬ 2 ∣ c := by
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hc
  have hb0 : b ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) hc0
  have hfac : b.factorization 2 = a := by
    show (2 ^ a * c).factorization 2 = a
    rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hc2, add_zero]
  have h2mem : 2 ∈ b.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hb0⟩
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hdu : 2 ^ a + 1 ∣ u := by
    have h1 : 1 + 2 ^ b.factorization 2 ∣ u :=
      Finset.dvd_prod_of_mem (fun p => 1 + p ^ b.factorization p) h2mem
    rw [hfac, add_comm] at h1
    exact h1
  have hord : (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ ∏ q ∈ S, (1 + q) :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun q _ => Nat.ordCompl_dvd _ _)
  have hX : (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣
      2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by
    have h3 := mul_dvd_mul hdu hord
    rw [h] at h3
    have e : 2 * b * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by
      show 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ q ∈ S, q)
      ring
    rw [e] at h3
    exact h3
  have hodd : Odd (2 ^ a + 1) := (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
  have hcop : Nat.Coprime ((2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q))) (2 ^ (a + 1)) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.mul_left
    · exact Nat.coprime_two_right.mpr hodd
    · apply Nat.Coprime.prod_left
      intro q _
      exact (Nat.coprime_ordCompl Nat.prime_two (by omega)).symm
  exact hcop.dvd_of_dvd_mul_left hX
