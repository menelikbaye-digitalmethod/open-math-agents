import OMAStatements.S_mo_484064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484064.main := by
  intro p hp
  have hp2 := hp.two_le
  set n := 2 ^ p - 1 with hn
  have hn1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  -- every prime factor of n is at least p
  have hq : ∀ q ∈ n.primeFactorsList, p ≤ q := by
    intro q hqm
    have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hqm
    have hqd : q ∣ n := Nat.dvd_of_mem_primeFactorsList hqm
    have := Fact.mk hqp
    have hpow : (2 : ZMod q) ^ p = 1 := by
      have h0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hqd
      rw [Nat.cast_sub hn1] at h0
      push_cast at h0
      linear_combination h0
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro h
      rw [h, zero_pow hp.ne_zero] at hpow
      exact zero_ne_one hpow
    have hord : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one hpow
    rcases hp.eq_one_or_self_of_dvd _ hord with h | h
    · rw [orderOf_eq_one_iff] at h
      have : ((1 : ℕ) : ZMod q) = ((2 : ℕ) : ZMod q) := by push_cast; rw [h]
      rw [ZMod.natCast_eq_natCast_iff'] at this
      have hq2 := hqp.two_le
      rcases Nat.lt_or_ge 2 q with h' | h'
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h'] at this
        omega
      · have : q = 2 := by omega
        subst this
        have : ¬ 2 ∣ n := by
          rw [hn, Nat.dvd_sub_iff_right hn1 (dvd_pow_self 2 hp.ne_zero)]
          norm_num
        exact absurd hqd this
    · have := ZMod.orderOf_dvd_card_sub_one h2ne
      rw [h] at this
      have hq2 := hqp.two_le
      have := Nat.le_of_dvd (by omega) this
      omega
  have hprod : p ^ n.primeFactorsList.length ≤ n := by
    have hn0 : n ≠ 0 := by
      have : 2 ^ 1 < 2 ^ p := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    calc p ^ n.primeFactorsList.length
        ≤ n.primeFactorsList.prod := by
          have key : ∀ l : List ℕ, (∀ q ∈ l, p ≤ q) → p ^ l.length ≤ l.prod := by
            intro l
            induction l with
            | nil => simp
            | cons a l ih =>
              intro hl
              rw [List.length_cons, pow_succ, List.prod_cons, mul_comm]
              exact Nat.mul_le_mul (hl a (by simp)) (ih (fun q hq' => hl q (by simp [hq'])))
          exact key _ hq
      _ = n := Nat.prod_primeFactorsList hn0
  have hcard : (ArithmeticFunction.cardFactors n : ℕ) = n.primeFactorsList.length :=
    ArithmeticFunction.cardFactors_apply
  rw [hcard]
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp2)
  rw [le_div_iff₀ hlogp]
  set k := n.primeFactorsList.length
  have hnlt : (n : ℝ) < 2 ^ p := by
    have : n < 2 ^ p := by omega
    exact_mod_cast this
  have hpk : ((p : ℝ)) ^ k ≤ n := by exact_mod_cast hprod
  have hnpos : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  have := Real.log_le_log hnpos hpk
  rw [Real.log_pow] at this
  have h2 := Real.log_lt_log (by linarith) hnlt
  rw [Real.log_pow] at h2
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  nlinarith
