import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1
-- Credit: @weed1231
-- Kummer's theorem (Mathlib: Nat.factorization_choose') counts the positions j at which
-- p ^ j ≤ n % p ^ j + n % p ^ j, and at each such position the quotient difference is at least 1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1.H1 := by
  intro p n hp
  have hlog : Nat.log p (n + n) < n + n + 1 := by
    have := Nat.log_le_self p (n + n)
    omega
  have hfac : (Nat.centralBinom n).factorization p =
      ((Finset.Ico 1 (2 * n + 1)).filter fun i => p ^ i ≤ n % p ^ i + n % p ^ i).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp hlog
  rw [hfac, Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hc
  · have hq : 0 < p ^ j := pow_pos hp.pos j
    have hdm := Nat.div_add_mod n (p ^ j)
    have hmul : (2 * (n / p ^ j) + 1) * p ^ j ≤ 2 * n := by nlinarith
    have hdiv := (Nat.le_div_iff_mul_le hq).mpr hmul
    omega
  · exact Nat.zero_le _
