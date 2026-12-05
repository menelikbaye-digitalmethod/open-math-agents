import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro p m r h
  by_cases hp : p = 0
  · subst hp
    have : 0 ^ (r + 1) = 0 := Nat.zero_pow (by omega)
    rw [this, Nat.mod_zero]
    exact Nat.zero_le _
  · have hpos : 0 < p := Nat.pos_of_ne_zero hp
    have hpow : 0 < p ^ (r + 1) := Nat.pow_pos hpos
    have hr : 0 < p ^ r := Nat.pow_pos hpos
    set t := m % p ^ (r + 1) with ht_def
    have ht_lt : t < p ^ (r + 1) := Nat.mod_lt _ hpow
    have hsplit : m / p ^ r = p * (m / p ^ (r + 1)) + t / p ^ r := by
      have hm0 : m = p ^ (r + 1) * (m / p ^ (r + 1)) + t := by
        simpa [ht_def] using (Nat.div_add_mod m (p ^ (r + 1))).symm
      have hm : m = p ^ r * (p * (m / p ^ (r + 1))) + t := by
        calc
          m = p ^ (r + 1) * (m / p ^ (r + 1)) + t := hm0
          _ = (p ^ r * p) * (m / p ^ (r + 1)) + t := by rw [pow_succ]
          _ = p ^ r * (p * (m / p ^ (r + 1))) + t := by rw [mul_assoc]
      conv_lhs => rw [hm]
      rw [Nat.mul_add_div hr]
    have hb_lt : t / p ^ r < p := by
      have : t < p ^ r * p := by simpa [pow_succ] using ht_lt
      exact Nat.div_lt_of_lt_mul this
    have hb : (m / p ^ r) % p = t / p ^ r := by
      rw [hsplit, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt]
    have hdigit : p ≤ 2 * (t / p ^ r) := by simpa [hb] using h
    calc
      p ^ (r + 1) = p * p ^ r := by rw [pow_succ']
      _ ≤ 2 * (t / p ^ r) * p ^ r := Nat.mul_le_mul_right _ hdigit
      _ = 2 * ((t / p ^ r) * p ^ r) := by rw [mul_assoc]
      _ ≤ 2 * t := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
