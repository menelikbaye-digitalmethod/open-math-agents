import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R2.H1 := by
  intro p m j
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · intro _
    exact ⟨0, Nat.zero_le _⟩
  · induction j with
    | zero =>
      simp [Nat.mod_one]
    | succ j ih =>
      intro h
      by_cases hd : p ≤ 2 * (m / p ^ j % p)
      · exact ⟨j, hd⟩
      · apply ih
        have ha : 0 < p ^ j := pow_pos hp j
        have hma : m % p ^ j < p ^ j := Nat.mod_lt m ha
        have hqp : m / p ^ j % p < p := Nat.mod_lt (m / p ^ j) hp
        have hlt : m % p ^ j + p ^ j * (m / p ^ j % p) < p ^ j * p := by
          have hqp1 : m / p ^ j % p + 1 ≤ p := hqp
          nlinarith
        have heq : m = m % p ^ j + p ^ j * (m / p ^ j % p) + p ^ j * p * (m / p ^ j / p) := by
          have h1 := (Nat.div_add_mod m (p ^ j)).symm
          have h2 := (Nat.div_add_mod (m / p ^ j) p).symm
          calc m = p ^ j * (m / p ^ j) + m % p ^ j := h1
            _ = p ^ j * (p * (m / p ^ j / p) + m / p ^ j % p) + m % p ^ j := by rw [← h2]
            _ = m % p ^ j + p ^ j * (m / p ^ j % p) + p ^ j * p * (m / p ^ j / p) := by ring
        have hdecomp : m % p ^ (j + 1) = m % p ^ j + p ^ j * (m / p ^ j % p) := by
          rw [pow_succ]
          conv_lhs => rw [heq]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        have hd1 : 2 * (m / p ^ j % p) + 1 ≤ p := by omega
        have hpj : p ^ (j + 1) = p ^ j * p := pow_succ p j
        nlinarith
