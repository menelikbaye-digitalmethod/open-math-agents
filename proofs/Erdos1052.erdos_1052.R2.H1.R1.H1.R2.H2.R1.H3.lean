import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H3: gcd(c, N) is the product over primes p of c of p^min(v_p c, v_p N); with N = (2^a+1)/F, F = x+1, x = 2^(2^v2(a)), 2^a+1 = x^m+1 for the odd part m of a: lifting the exponent gives v_p(N) = v_p(m) for p dividing F, and v_p(N) = v_p(2^a+1) otherwise.

namespace OMA.P_Erdos1052_gcdformula

theorem gcd_eq_prod (c N : ℕ) (hc : c ≠ 0) (hN : N ≠ 0) :
    Nat.gcd c N = ∏ p ∈ c.primeFactors, p ^ min (c.factorization p) (N.factorization p) := by
  have hg : Nat.gcd c N ≠ 0 := Nat.gcd_ne_zero_left hc
  have h1 := Nat.factorization_prod_pow_eq_self hg
  rw [Nat.factorization_gcd hc hN] at h1
  have hsub : (c.factorization ⊓ N.factorization).support ⊆ c.primeFactors := by
    intro p hp
    rw [Finsupp.mem_support_iff, Finsupp.inf_apply] at hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h0
    rw [h0] at hp
    simp at hp
  rw [Finsupp.prod_of_support_subset _ hsub _ (fun i _ => pow_zero i)] at h1
  rw [← h1]
  apply Finset.prod_congr rfl
  intro p _
  rw [Finsupp.inf_apply]

theorem step : ∀ a c : ℕ, 0 < a → 0 < c →
  let F := 2^(2^a.factorization 2)+1
  Nat.gcd c ((2^a+1) / F) =
    (∏ p ∈ c.primeFactors.filter (fun p => p ∣ F),
        p ^ min (c.factorization p) ((ordCompl[2] a).factorization p)) *
    (∏ p ∈ c.primeFactors.filter (fun p => ¬ p ∣ F),
        p ^ min (c.factorization p) ((2^a+1).factorization p)) := by
  intro a c ha hc F
  have hFdef : F = 2^(2^a.factorization 2)+1 := rfl
  clear_value F
  obtain ⟨m, hm⟩ : ∃ m, m = ordCompl[2] a := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨x, hx⟩ : ∃ x, x = 2^(2^a.factorization 2) := ⟨_, rfl⟩
  have hFx : F = x + 1 := by rw [hFdef, hx]
  have ham : 2^(a.factorization 2) * m = a := by
    rw [hm]
    exact Nat.ordProj_mul_ordCompl_eq_self a 2
  have hmodd : Odd m := by
    have hcop : Nat.Coprime 2 m := by
      rw [hm]
      exact Nat.coprime_ordCompl Nat.prime_two ha.ne'
    exact Nat.Coprime.odd_of_left hcop
  have hax : 2^a + 1 = x^m + 1^m := by
    conv_lhs => rw [← ham]
    rw [hx, pow_mul, one_pow]
  have hFdvd : F ∣ 2^a + 1 := by
    rw [hax, hFx]
    exact Odd.nat_add_dvd_pow_add_pow x 1 hmodd
  have hN : (2^a+1) / F ≠ 0 := by
    obtain ⟨k, hk⟩ := hFdvd
    have hFpos : 0 < F := by rw [hFx]; omega
    rw [hk, Nat.mul_div_cancel_left k hFpos]
    rintro rfl
    simp at hk
  have hxe : 2 ∣ x := by
    rw [hx]
    exact dvd_pow_self 2 (pow_ne_zero _ (by norm_num))
  have Nfac : ∀ p, ((2^a+1) / F).factorization p = (2^a+1).factorization p - F.factorization p := by
    intro p
    rw [Nat.factorization_div hFdvd, Finsupp.tsub_apply]
  have val2 : ∀ p, ¬ p ∣ F → ((2^a+1) / F).factorization p = (2^a+1).factorization p := by
    intro p h
    rw [Nfac, Nat.factorization_eq_zero_of_not_dvd h, Nat.sub_zero]
  have val1 : ∀ p, p.Prime → p ∣ F → ((2^a+1) / F).factorization p = m.factorization p := by
    intro p hp hpF
    haveI : Fact p.Prime := ⟨hp⟩
    rw [hFx] at hpF
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h1 := (Nat.dvd_add_right hxe).mp hpF
      omega
    have hpx : ¬ p ∣ x := by
      intro h
      rw [hx] at h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    have hl := padicValNat.pow_add_pow (p := p) (x := x) (y := 1) (hp.odd_of_ne_two hp2) hpF hpx hmodd
    rw [Nfac, Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp, hax, hFx, hl]
    omega
  refine (gcd_eq_prod c _ hc.ne' hN).trans
    ((Finset.prod_filter_mul_prod_filter_not c.primeFactors (fun p => p ∣ F) _).symm.trans ?_)
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hpc, hpF⟩ := Finset.mem_filter.mp hp
    rw [val1 p (Nat.prime_of_mem_primeFactors hpc) hpF]
  · apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hpc, hpF⟩ := Finset.mem_filter.mp hp
    rw [val2 p hpF]

end OMA.P_Erdos1052_gcdformula

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H3 :=
  OMA.P_Erdos1052_gcdformula.step
