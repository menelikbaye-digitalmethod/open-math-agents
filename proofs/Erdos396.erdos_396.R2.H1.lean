import OMAReductions.R_Erdos396_erdos_396_R2

-- Credit: @SulkBash.
-- Credit: @uchiha-asha
-- A large factorial power forces the numerator's successor to have enough valuation.
open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2.H1 := by
  intro k B hB _
  let e := (k + 1)^2
  let M := B.factorial ^ e
  have he : k + 1 ≤ e := by dsimp [e]; nlinarith
  have htwo : k+1 < 2^(k+1) := Nat.lt_two_pow_self
  have hM : k + 1 < M := htwo.trans_le
    ((Nat.pow_le_pow_right (by decide) he).trans
      (Nat.pow_le_pow_left (hB.trans (Nat.self_le_factorial B)) _))
  refine ⟨M, hM, fun p hp h => hp.dvd_factorial.mp (hp.dvd_of_dvd_pow h), ?_⟩
  intro t p hp hpB n
  have hMt : M ≤ M * (t+1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hd : p ^ e ∣ n + 1 := by
    rw [show n + 1 = M * (t + 1) by omega]
    exact (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hpB) e).mul_right _
  have hne (i) (hi : i ∈ range (k+1)) : n-i ≠ 0 := by
    have := mem_range.mp hi
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply hne]
  apply Nat.le_trans (m := ∑ i ∈ range (k+1), k)
  · apply sum_le_sum
    intro i hi
    by_contra! h
    have := mem_range.mp hi
    have hs := Nat.dvd_sub ((pow_dvd_pow p he).trans hd)
      ((hp.pow_dvd_iff_le_factorization (hne i hi)).2 h)
    rw [show n+1-(n-i) = i+1 by dsimp [n]; omega] at hs
    have := Nat.le_of_dvd (Nat.succ_pos i) hs
    have := Nat.pow_le_pow_left hp.two_le (k+1)
    omega
  · have := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
      (hd.trans (Nat.succ_dvd_centralBinom n))
    simp only [sum_const, card_range, smul_eq_mul]
    dsimp [e] at this
    nlinarith
