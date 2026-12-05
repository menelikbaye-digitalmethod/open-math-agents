import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R4
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4.H1 := by
  intro n hn S _hS
  let T := ((n.primeFactors.erase 2) \ S).filter
    (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)
  have hT_mem : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∣ n := by
    intro p hp
    have h1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
    obtain ⟨hpne2, hpf⟩ := Finset.mem_erase.mp h1
    exact ⟨Nat.prime_of_mem_primeFactors hpf, hpne2, Nat.dvd_of_mem_primeFactors hpf⟩
  have hprod_dvd_n : (∏ p ∈ T, p) ∣ n := by
    have aux : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime ∧ p ∣ n) → (∏ p ∈ U, p) ∣ n := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro _; simp
      | insert p u hpu ih =>
        intro hU
        rw [Finset.prod_insert hpu]
        have hp := hU p (Finset.mem_insert_self p u)
        have hu := ih fun q hq => hU q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ u, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp.1 (hU q (Finset.mem_insert_of_mem hq)).1).mpr
              (fun h => hpu (h ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd hp.2 hu
    exact aux T fun p hp => ⟨(hT_mem p hp).1, (hT_mem p hp).2.2⟩
  have h2a_dvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.ordProj_dvd n 2
  have hmul : 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n :=
    Nat.mul_div_cancel' h2a_dvd
  have hdiv_pos : 0 < n / 2 ^ padicValNat 2 n :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; exact hn.2.ne' hmul.symm
  have hcop : Nat.Coprime (∏ p ∈ T, p) (2 ^ padicValNat 2 n) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.prod_left
    intro p hp
    exact (Nat.coprime_primes (hT_mem p hp).1 Nat.prime_two).mpr (hT_mem p hp).2.1
  have hprod_dvd_odd : (∏ p ∈ T, p) ∣ n / 2 ^ padicValNat 2 n :=
    hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hprod_dvd_n)
  have h3le : 3 ^ T.card ≤ ∏ p ∈ T, p := by
    rw [show 3 ^ T.card = ∏ _p ∈ T, 3 from (Finset.prod_const 3).symm]
    refine Finset.prod_le_prod' fun p hp => ?_
    have := (hT_mem p hp).1.two_le
    have := (hT_mem p hp).2.1
    omega
  exact h3le.trans (Nat.le_of_dvd hdiv_pos hprod_dvd_odd)
