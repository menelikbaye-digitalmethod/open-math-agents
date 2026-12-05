import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R3.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R3.H2.R3
-- Updated for the rewritten parent statement.

open scoped BigOperators
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R3.H3 := by
  intro a p r ha hp hr hpr hd
  have hodd : Odd (2 ^ a + 1) := by
    have : Even (2 ^ a) := (Nat.even_pow' (by omega)).mpr even_two
    exact this.add_one
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr ((dvd_mul_right 2 r).trans hd))
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr ((dvd_mul_left 2 p).trans hd))
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hle : p * r ≤ 2 ^ a + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd
  refine ⟨le_min hp3 hr3, ?_⟩
  rcases le_total p r with h | h
  · rw [min_eq_left h]
    have : p < r := lt_of_le_of_ne h hpr
    calc p ^ 2 = p * p := sq p
      _ < p * r := Nat.mul_lt_mul_of_pos_left this (by omega)
      _ ≤ _ := hle
  · rw [min_eq_right h]
    have : r < p := lt_of_le_of_ne h (Ne.symm hpr)
    calc r ^ 2 = r * r := sq r
      _ < p * r := Nat.mul_lt_mul_of_pos_right this (by omega)
      _ ≤ _ := hle
