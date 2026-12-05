import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3.H3 := by
  intro p m r hp hdigit
  have hp0 : 0 < p := hp.pos
  set q := m / p ^ r
  set s := m % p ^ r
  have hm : m = p ^ r * q + s := (Nat.div_add_mod m (p ^ r)).symm
  have hs : s < p ^ r := Nat.mod_lt m (Nat.pow_pos hp0)
  set b := q % p
  set a := q / p
  have hq : q = p * a + b := (Nat.div_add_mod q p).symm
  have hb : b < p := Nat.mod_lt q hp0
  have hsum : p ^ r * b + s < p ^ (r + 1) := by
    calc
      p ^ r * b + s < p ^ r * b + p ^ r := Nat.add_lt_add_left hs _
      _ = p ^ r * (b + 1) := by ring
      _ ≤ p ^ r * p := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hb)
      _ = p ^ (r + 1) := by rw [Nat.pow_succ]
  have hmod : m % p ^ (r + 1) = p ^ r * b + s := by
    have hrepr : m = p ^ (r + 1) * a + (p ^ r * b + s) := by
      calc
        m = p ^ r * q + s := hm
        _ = p ^ r * (p * a + b) + s := by rw [hq]
        _ = p ^ r * (p * a) + (p ^ r * b + s) := by rw [Nat.mul_add, Nat.add_assoc]
        _ = (p ^ r * p) * a + (p ^ r * b + s) := by rw [Nat.mul_assoc]
        _ = p ^ (r + 1) * a + (p ^ r * b + s) := by rw [Nat.pow_succ]
    rw [hrepr, Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hsum
  calc
    p ^ (r + 1) = p ^ r * p := by rw [Nat.pow_succ]
    _ ≤ p ^ r * (2 * b) := Nat.mul_le_mul_left _ hdigit
    _ = 2 * (p ^ r * b) := by ring
    _ ≤ 2 * (p ^ r * b + s) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ s)
    _ = 2 * (m % p ^ (r + 1)) := by rw [hmod]
