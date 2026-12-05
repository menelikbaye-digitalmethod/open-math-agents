import OMAReductions.R_oeis_a023887_R1

theorem OMA.solution : OMA.R_oeis_a023887_R1.H1 := by
  intro n hn hprime
  by_contra hne
  push Not at hne
  have hn1 : n ≠ 1 := by
    rintro rfl
    exact hne 2 0 Nat.prime_two (by norm_num)
  set p := n.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime hn1
  set a := p ^ n.factorization p with ha
  set b := n / a with hb
  have hab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : Nat.Coprime a b := Nat.coprime_ordCompl hpp hn.ne' |>.pow_left _
  have hb1 : b ≠ 1 := by
    intro h1
    have hna : a = n := by have := hab; rw [h1, mul_one] at this; exact this
    exact hne p (n.factorization p) hpp hna.symm
  have hb0 : b ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hab; omega
  have hapos : 1 < a := by
    have : 0 < n.factorization p :=
      (Nat.Prime.factorization_pos_of_dvd hpp hn.ne' (Nat.minFac_dvd n))
    exact Nat.one_lt_pow this.ne' hpp.one_lt
  have hmul : ArithmeticFunction.sigma n n =
      ArithmeticFunction.sigma n a * ArithmeticFunction.sigma n b := by
    rw [← hab]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hgt : ∀ m : ℕ, 1 < m → 1 < ArithmeticFunction.sigma n m := by
    intro m hm
    rw [ArithmeticFunction.sigma_apply]
    have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.2 (by omega)
    have hm' : m ∈ m.divisors := Nat.mem_divisors_self m (by omega)
    have hne1 : (1 : ℕ) ≠ m := by omega
    calc 1 < 1 ^ n + m ^ n := by
          have : 0 < m ^ n := pow_pos (by omega) n
          simp; omega
      _ = ∑ d ∈ {1, m}, d ^ n := by rw [Finset.sum_pair hne1]
      _ ≤ ∑ d ∈ m.divisors, d ^ n := by
          apply Finset.sum_le_sum_of_subset
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  rw [hmul] at hprime
  have := Nat.prime_mul_iff.1 hprime
  rcases this with ⟨_, h⟩ | ⟨_, h⟩
  · have := hgt b (Nat.lt_of_le_of_ne (Nat.one_le_iff_ne_zero.2 hb0) (Ne.symm hb1)); omega
  · have := hgt a hapos; omega
