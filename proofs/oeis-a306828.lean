import OMAStatements.S_oeis_a306828

open OMA.S_oeis_a306828

/-- The smaller of two positive naturals with equal odd part divides the larger. -/
private theorem dvd_of_le_of_od_eq {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (h : od a = od b) : a ∣ b := by
  have ha_split : 2 ^ a.factorization 2 * od a = a :=
    Nat.ordProj_mul_ordCompl_eq_self a 2
  have hb_split : 2 ^ b.factorization 2 * od a = b := by
    rw [h]
    exact Nat.ordProj_mul_ordCompl_eq_self b 2
  have hpow := le_of_mul_le_mul_right (ha_split.trans_le (hab.trans_eq hb_split.symm))
    (Nat.ordCompl_pos 2 ha.ne')
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
  rw [← ha_split, ← hb_split]
  exact mul_dvd_mul (Nat.pow_dvd_pow 2 hexp) dvd_rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a306828.main := by
  intro lehmer m hm h
  have := Nat.totient_lt m hm.1
  exact lehmer m hm (dvd_of_le_of_od_eq (Nat.totient_pos.2 (by omega)) (by omega) h)
