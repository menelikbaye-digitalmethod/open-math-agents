import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R3
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R3.H3

For `a ≥ 1` the number `2 ^ a + 1` is odd, so neither prime `p` nor `r` can be `2`; both are at least `3`.
Since `p * r` divides the positive number `2 ^ a + 1`, `p * r ≤ 2 ^ a + 1`, and as `p ≠ r` the smaller
prime `m` satisfies `m * m < p * r`, which gives `m ^ 2 < 2 ^ a + 1`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R3.H3 := by
  intro a p r ha hp hr hpr hdvd
  have hodd : ¬ 2 ∣ 2 ^ a + 1 := by
    rw [Nat.dvd_add_right (dvd_pow_self 2 (by omega : a ≠ 0))]
    norm_num
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases Nat.lt_or_ge p 3 with h | h
    · have : p = 2 := by omega
      subst this
      exact absurd (dvd_trans (dvd_mul_right 2 r) hdvd) hodd
    · exact h
  have hr3 : 3 ≤ r := by
    have h2 := hr.two_le
    rcases Nat.lt_or_ge r 3 with h | h
    · have : r = 2 := by omega
      subst this
      exact absurd (dvd_trans (dvd_mul_left 2 p) hdvd) hodd
    · exact h
  have hle : p * r ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hdvd
  refine ⟨le_min hp3 hr3, ?_⟩
  rcases Nat.lt_or_gt_of_ne hpr with h | h
  · rw [min_eq_left h.le, sq]
    calc p * p < p * r := Nat.mul_lt_mul_of_pos_left h (by omega)
      _ ≤ 2 ^ a + 1 := hle
  · rw [min_eq_right h.le, sq]
    calc r * r < p * r := Nat.mul_lt_mul_of_pos_right h (by omega)
      _ ≤ 2 ^ a + 1 := hle
