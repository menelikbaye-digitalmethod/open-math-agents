import OMAReductions.R_oeis_a340088_R1

open OMA.S_oeis_a340088 OMA.R_oeis_a340088_R1



theorem OMA.solution : OMA.R_oeis_a340088_R1.H1 := by
  intro n hcard ha
  obtain ⟨p, hpf⟩ := Finset.card_eq_one.mp hcard
  have hpmem : p ∈ n.primeFactors := by rw [hpf]; exact Finset.mem_singleton_self p
  have hp := Nat.prime_of_mem_primeFactors hpmem
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hpmem).2.2
  have hn : n = p ^ n.factorization p := by
    have h := Nat.factorization_prod_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton] at h
    exact h.symm
  have he : n.factorization p ≠ 0 := by
    have := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpmem)
    omega
  set e := n.factorization p with hedef
  have hbit : e.testBit e.log2 = true := Nat.testBit_log2 he
  have h2b : 2 ^ e.log2 ≤ e := Nat.log2_self_le he
  have hlt : e < 2 ^ (e.log2 + 1) := Nat.lt_log2_self
  have hd1 : p ^ (2 ^ e.log2) - 1 ∣ iphi n := by
    unfold iphi
    rw [hpf, Finset.prod_singleton]
    have hfac : (if (n.factorization p).testBit e.log2 then p ^ (2 ^ e.log2) - 1 else 1) =
        p ^ (2 ^ e.log2) - 1 := if_pos hbit
    have hlog : e.log2 < 2 ^ e.log2 := Nat.lt_two_pow_self
    rw [← hfac]
    exact Finset.dvd_prod_of_mem
      (fun i => if (n.factorization p).testBit i then p ^ (2 ^ i) - 1 else 1)
      (Finset.mem_range.2 (show e.log2 < e + 1 by omega))
  have hd2 : iphi n ∣ n - 1 := iphi_dvd_of_a n ha
  have hd : p ^ (2 ^ e.log2) - 1 ∣ p ^ e - 1 := by
    rw [← hn]
    exact hd1.trans hd2
  have hg := Nat.pow_sub_one_gcd_pow_sub_one p (2 ^ e.log2) e
  rw [Nat.gcd_eq_left hd] at hg
  have h1 : 1 ≤ p ^ (2 ^ e.log2) := Nat.one_le_pow _ _ hp.pos
  have h2 : 1 ≤ p ^ Nat.gcd (2 ^ e.log2) e := Nat.one_le_pow _ _ hp.pos
  have hg' : p ^ (2 ^ e.log2) = p ^ Nat.gcd (2 ^ e.log2) e := by omega
  have hg'' := Nat.pow_right_injective hp.two_le hg'
  have hdvd : 2 ^ e.log2 ∣ e := by
    rw [hg'']
    exact Nat.gcd_dvd_right _ _
  obtain ⟨c, hc⟩ := hdvd
  have hc2 : c < 2 := by
    have : 2 ^ e.log2 * c < 2 ^ e.log2 * 2 := by rw [← hc, ← pow_succ]; exact hlt
    exact Nat.lt_of_mul_lt_mul_left this
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact he hc
  have hc1 : c = 1 := by omega
  rw [hc1, mul_one] at hc
  exact ⟨p, e.log2, hp, hn.trans (congrArg (fun t => p ^ t) hc)⟩

