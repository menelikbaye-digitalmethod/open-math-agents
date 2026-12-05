import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1

-- Direct proof of Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3.H2.R1.H1
-- Credit: @tsik2011-dev

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1 (odd_part_balance_of_pos)

private lemma pow_two_mul_add_one_mod_four {p m : ℕ} (hp4 : p % 4 = 3) :
    (1 + p ^ (2 * m + 1)) % 4 = 0 := by
  have hp2 : (p ^ 2) % 4 = 1 := by
    rw [sq, Nat.mul_mod, hp4]
  have hpm : (p ^ 2) ^ m % 4 = 1 := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih, hp2]
  rw [pow_add, pow_mul, pow_one, Nat.add_mod, Nat.mul_mod, hpm, hp4]

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1.H1 := by
  intro n hn ha1
  obtain ⟨_, _, hbal⟩ := odd_part_balance_of_pos hn ha1
  set Q := n.primeFactors.erase 2
  set a := padicValNat 2 n
  have h2a_odd : ¬ 2 ∣ 2 ^ a + 1 := by
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    intro h
    have : 2 ∣ 1 := (Nat.dvd_add_iff_right h2).mpr h
    omega
  have h2Q : ¬ 2 ∣ ∏ p ∈ Q, p ^ n.factorization p := by
    intro h
    obtain ⟨p, hpQ, h2p⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpQ)
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp (Nat.prime_two.dvd_of_dvd_pow h2p)
    exact (Finset.ne_of_mem_erase hpQ) heq.symm
  have hprod1_ne0 : (∏ p ∈ Q, (1 + p ^ n.factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hprodQ_ne0 : (∏ p ∈ Q, p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).ne_zero
  have hsum : ∑ p ∈ Q, (1 + p ^ n.factorization p).factorization 2 = a + 1 := by
    have hval := congrArg (fun x : ℕ => x.factorization 2) hbal
    rw [Nat.factorization_mul (by positivity) hprod1_ne0,
      Nat.factorization_mul (by positivity) hprodQ_ne0,
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h2a_odd,
      Nat.factorization_eq_zero_of_not_dvd h2Q,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply] at hval
    omega
  refine ⟨hsum, ?_⟩
  let P4 : ℕ → Prop := fun p => p % 4 = 3 ∧ Odd (n.factorization p)
  classical
  have hge1 : ∀ p ∈ Q, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hpQ
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpQ)
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hpQ
    obtain ⟨k, hk⟩ := (hpp.odd_of_ne_two hp2).pow (n := n.factorization p)
    have hd2 : 2 ^ 1 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hd2
  have hge2 : ∀ p ∈ Q.filter P4, 2 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hpF
    obtain ⟨hpQ, hp4, m, hm⟩ := Finset.mem_filter.mp hpF
    have hmod := pow_two_mul_add_one_mod_four (m := m) hp4
    rw [← hm] at hmod
    have hd4 : 2 ^ 2 ∣ 1 + p ^ n.factorization p :=
      (show 2 ^ 2 = 4 by norm_num) ▸ Nat.dvd_of_mod_eq_zero hmod
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hd4
  have h1_sum : 2 * (Q.filter P4).card ≤
      ∑ p ∈ Q.filter P4, (1 + p ^ n.factorization p).factorization 2 := by
    calc 2 * (Q.filter P4).card
        = ∑ _p ∈ Q.filter P4, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ Q.filter P4, (1 + p ^ n.factorization p).factorization 2 :=
          Finset.sum_le_sum hge2
  have h2_sum : (Q.filter (fun p => ¬ P4 p)).card ≤
      ∑ p ∈ Q.filter (fun p => ¬ P4 p), (1 + p ^ n.factorization p).factorization 2 := by
    calc (Q.filter (fun p => ¬ P4 p)).card
        = ∑ _p ∈ Q.filter (fun p => ¬ P4 p), 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ p ∈ Q.filter (fun p => ¬ P4 p), (1 + p ^ n.factorization p).factorization 2 :=
          Finset.sum_le_sum fun p hp => hge1 p (Finset.mem_filter.mp hp).1
  have hsplit_sum := Finset.sum_filter_add_sum_filter_not Q P4
    (fun p => (1 + p ^ n.factorization p).factorization 2)
  have hsplit_card := Finset.card_filter_add_card_filter_not P4 (s := Q)
  change Q.card + (Q.filter P4).card ≤ a + 1
  calc Q.card + (Q.filter P4).card
      = ((Q.filter P4).card + (Q.filter (fun p => ¬ P4 p)).card) + (Q.filter P4).card := by
          rw [← hsplit_card]
    _ = 2 * (Q.filter P4).card + (Q.filter (fun p => ¬ P4 p)).card := by ring
    _ ≤ (∑ p ∈ Q.filter P4, (1 + p ^ n.factorization p).factorization 2) +
          (∑ p ∈ Q.filter (fun p => ¬ P4 p), (1 + p ^ n.factorization p).factorization 2) :=
        add_le_add h1_sum h2_sum
    _ = ∑ p ∈ Q, (1 + p ^ n.factorization p).factorization 2 := hsplit_sum
    _ = a + 1 := hsum
