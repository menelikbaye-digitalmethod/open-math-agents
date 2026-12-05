import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2.H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2.H1 := by
  intro n hn ha4
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
    exact hsum
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hpos.ne'⟩
  have hfac := congrArg (fun m : ℕ => m.factorization 2) hprod
  rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, ← Finset.add_sum_erase _ _ h2mem] at hfac
  have h2odd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hd
    have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd
    omega
  have h2zero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h2odd
  rw [h2zero, zero_add] at hfac
  refine ⟨by omega, fun p hp => ?_⟩
  have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have h2dvd : 2 ∣ 1 + p ^ n.factorization p := by
    have ho : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    rw [add_comm]
    exact even_iff_two_dvd.mp ho.add_one
  exact Nat.prime_two.factorization_pos_of_dvd (by omega) h2dvd
