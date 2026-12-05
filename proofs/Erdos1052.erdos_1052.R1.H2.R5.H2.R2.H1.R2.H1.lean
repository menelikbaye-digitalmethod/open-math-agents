import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R2.H1 := by
  intro n hn hv
  let f (q : ℕ) := 1 + q ^ n.factorization q
  have hf (q : ℕ) : f q ≠ 0 := by dsimp [f]; omega
  have hprod : ∏ q ∈ n.primeFactors, f q = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hsum := congrArg (fun m : ℕ => m.factorization 3) hprod
  change (∏ q ∈ n.primeFactors, f q).factorization 3 = (2 * n).factorization 3 at hsum
  rw [Nat.factorization_prod (fun q _ => hf q), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), hv, zero_add] at hsum
  change (n.primeFactors.filter fun q => 3 ∣ f q).card = 1
  rw [Finset.card_filter, ← hsum]
  apply Finset.sum_congr rfl
  intro q hq
  have hle := Finset.single_le_sum (f := fun p => (f p).factorization 3)
    (fun p _ => Nat.zero_le _) hq
  rw [hsum] at hle
  split_ifs with hd
  · have := (Nat.prime_three.dvd_iff_one_le_factorization (hf q)).mp hd
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
