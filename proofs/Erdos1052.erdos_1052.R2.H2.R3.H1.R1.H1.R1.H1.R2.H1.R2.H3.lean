import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R2.H3: the hypothesis is the same as that of step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R3.H2.R2.H3; its proof, adapted.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R2.H3 := by
  intro c a S hcodd ha hS heq
  have hc0 : c ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hcodd
  have h2notc : ¬ 2 ∣ c := by
    intro h2; obtain ⟨k, rfl⟩ := hcodd; omega
  have h2dvd_b : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hSodd : ∀ p ∈ S, p ≠ 2 ∧ p % 2 = 1 := by
    intro p hp
    obtain ⟨hpp, hnd⟩ := hS p hp
    have hp2 : p ≠ 2 := fun h => hnd (h ▸ h2dvd_b)
    exact ⟨hp2, hpp.eq_two_or_odd.resolve_left hp2⟩
  have hu_ne : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hS1_ne : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hSp_ne : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hb_ne : 2 * (2 ^ a * c) ≠ 0 := by positivity
  have hv_eq := congrArg (fun m => m.factorization 2) heq
  rw [Nat.factorization_mul hu_ne hS1_ne, Finsupp.add_apply,
      Nat.factorization_mul hb_ne hSp_ne, Finsupp.add_apply] at hv_eq
  have hSp_fac2 : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    exact Nat.factorization_eq_zero_of_not_dvd (fun h2p => (hSodd p hp).1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).mp h2p).symm)
  have hc_fac2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2notc
  have hb_fac2 : (2 * (2 ^ a * c)).factorization 2 = a + 1 := by
    have hrw : 2 * (2 ^ a * c) = 2 ^ (a + 1) * c := by rw [pow_succ', mul_assoc]
    rw [hrw, Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, hc_fac2, add_zero]
  have hsum_le : ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 := by
    have hprod_fac : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
      rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
    omega
  have hge1 : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 := by
    intro p hp
    have hodd := (hSodd p hp).2
    have h2d : 2 ∣ 1 + p := Nat.dvd_of_mod_eq_zero (by omega)
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2d
  have hu_fac2 : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)).factorization 2 =
      ∑ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
  have hsub_pf : c.primeFactors ⊆ (2 ^ a * c).primeFactors := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    exact Nat.mem_primeFactors.mpr ⟨hqp, dvd_mul_of_dvd_right hqd _, by positivity⟩
  have hq_ge1 : ∀ q ∈ c.primeFactors, 1 ≤ (1 + q ^ (2 ^ a * c).factorization q).factorization 2 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h => h2notc (h ▸ hqd)
    have hqodd : Odd q := ⟨q / 2, by have := hqp.eq_two_or_odd.resolve_left hq2; omega⟩
    have hpow_odd : Odd (q ^ (2 ^ a * c).factorization q) := hqodd.pow
    have h2d : 2 ∣ 1 + q ^ (2 ^ a * c).factorization q := by
      obtain ⟨k, hk⟩ := hpow_odd
      exact ⟨k + 1, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2d
  have hc_le_u : c.primeFactors.card ≤
      (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)).factorization 2 := by
    rw [hu_fac2]
    calc c.primeFactors.card
        = ∑ _q ∈ c.primeFactors, 1 := by simp
      _ ≤ ∑ q ∈ c.primeFactors, (1 + q ^ (2 ^ a * c).factorization q).factorization 2 :=
          Finset.sum_le_sum hq_ge1
      _ ≤ ∑ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q).factorization 2 :=
          Finset.sum_le_sum_of_subset hsub_pf
  have hS_le : S.card ≤ (∏ p ∈ S, (1 + p)).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
    calc S.card = ∑ _p ∈ S, 1 := by simp
      _ ≤ ∑ p ∈ S, (1 + p).factorization 2 := Finset.sum_le_sum hge1
  omega
