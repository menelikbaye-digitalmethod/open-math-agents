import OMAReductions.R_oeis_a249903_R2

-- Step oeis-a249903.R2.H1: hypothesis H1 of reduction oeis-a249903.R2
-- Credit: @loopstudioapp
-- Split n = p^k * m with p = minFac n and m coprime to p. If m > 1, sigma is multiplicative and both
-- factors sigma(p^k), sigma(m) exceed 1, so sigma(n) is not prime. Hence m = 1 and n = p^k.

theorem sigma_ne_one {m : ℕ} (hm : 1 < m) : ArithmeticFunction.sigma 1 m ≠ 1 := by
  have h : m ≤ ArithmeticFunction.sigma 1 m := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (fun d _ => Nat.zero_le d) (Nat.mem_divisors_self m (by omega))
  omega

theorem OMA.solution : OMA.R_oeis_a249903_R2.H1 := by
  intro n hprime
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · exact absurd hprime Nat.not_prime_zero
    · exact ⟨2, 0, Nat.prime_two, by norm_num⟩
  set p := n.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  set k := n.factorization p
  set m := n / p ^ k with hmdef
  have hsplit : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp (by omega)).pow_left k
  by_cases hm1 : m = 1
  · exact ⟨p, k, hp, by rw [← hsplit, hm1, mul_one]⟩
  · exfalso
    have hm0 : 0 < m := Nat.div_pos (Nat.ordProj_le p (by omega)) (pow_pos hp.pos k)
    have hmgt : 1 < m := by omega
    have hk : 1 ≤ k := by
      have hdvd : p ∣ n := Nat.minFac_dvd n
      exact (hp.dvd_iff_one_le_factorization (by omega)).mp hdvd
    have hpk : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
    have hmul : ArithmeticFunction.sigma 1 n =
        ArithmeticFunction.sigma 1 (p ^ k) * ArithmeticFunction.sigma 1 m := by
      rw [← hsplit]
      exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    rw [hmul, Nat.prime_mul_iff] at hprime
    rcases hprime with ⟨_, h⟩ | ⟨_, h⟩
    · exact sigma_ne_one hmgt h
    · exact sigma_ne_one hpk h
