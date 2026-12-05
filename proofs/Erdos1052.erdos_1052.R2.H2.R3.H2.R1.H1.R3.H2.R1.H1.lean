import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R1

/-! Modular non-congruence to `1` for the reduced odd part of `1 + q` modulo a proper divisor candidate `m < q`. -/
-- Credit: @sn31122

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R1.H1 := by
  intro q m t hq hm1 hmq h2t hEq
  set v := (1 + q).factorization 2
  have hfact : 2 ^ v * ordCompl[2] (1 + q) = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hv : 2 ^ v = (2 ^ t) ^ (v / t) * 2 ^ (v % t) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have h2t' : 2 ^ t % m = 1 % m := h2t
  have hpow_mod : ∀ k : ℕ, (2 ^ t) ^ k % m = 1 % m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih, h2t', ← Nat.mul_mod, one_mul]
  have h1q_mod : (1 + q) % m = 1 := by
    rw [← hfact]
    nth_rw 1 [hv]
    rw [mul_assoc, Nat.mul_mod, hpow_mod (v / t), ← Nat.mul_mod, one_mul, hEq]
  have hqm : q % m = 0 := by
    have hadd : (1 + q) % m = (1 % m + q % m) % m := Nat.add_mod 1 q m
    rw [h1q_mod, Nat.mod_eq_of_lt hm1] at hadd
    have hlt : q % m < m := Nat.mod_lt q (by omega)
    by_cases hlt1 : 1 + q % m < m
    · rw [Nat.mod_eq_of_lt hlt1] at hadd
      omega
    · have heq : 1 + q % m = m := by omega
      rw [heq, Nat.mod_self] at hadd
      omega
  have hdvd : m ∣ q := Nat.dvd_of_mod_eq_zero hqm
  rcases hq.eq_one_or_self_of_dvd m hdvd with h1 | h2 <;> omega
