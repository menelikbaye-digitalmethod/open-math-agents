import OMAReductions.R_oeis_a379061_R1
import Mathlib

/-!
# Proof of `oeis-a379061.R1.H1`

Proves that the four integer `1 / (m + 1)` bounds imply the four real `ε`-form
`limsup` and `liminf` statements for `OEIS A379061`.
-/

open Filter

theorem OMA.solution : OMA.R_oeis_a379061_R1.H1 := by
  rintro ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    filter_upwards [h1 m, eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hreal :
        ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ ((m : ℝ) + 2) * (n : ℝ) := by
      exact_mod_cast hn
    have hdiv : (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) ≤ 1 + 1 / ((m : ℝ) + 1) := by
      rw [div_le_iff₀ hn_pos]
      have hmul :
          ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤
            ((m : ℝ) + 1) * ((1 + 1 / ((m : ℝ) + 1)) * (n : ℝ)) := by
        have heq : ((m : ℝ) + 1) * ((1 + 1 / ((m : ℝ) + 1)) * (n : ℝ)) = ((m : ℝ) + 2) * (n : ℝ) := by
          field_simp [hm1_pos.ne']
          ring
        linarith
      exact le_of_mul_le_mul_left hmul hm1_pos
    linarith
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ((h2 m).and_eventually (eventually_gt_atTop 0)).mono ?_
    rintro n ⟨hn, hn0⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hreal :
        (m : ℝ) * (n : ℝ) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hn
    have hdiv : 1 - 1 / ((m : ℝ) + 1) ≤ (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have hmul :
          ((m : ℝ) + 1) * ((1 - 1 / ((m : ℝ) + 1)) * (n : ℝ)) ≤
            ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
        have heq : ((m : ℝ) + 1) * ((1 - 1 / ((m : ℝ) + 1)) * (n : ℝ)) = (m : ℝ) * (n : ℝ) := by
          field_simp [hm1_pos.ne']
          ring
        linarith
      exact le_of_mul_le_mul_left hmul hm1_pos
    linarith
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    filter_upwards [h3 m, eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hreal :
        -(((m : ℝ) + 2) * (n : ℝ)) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hn
    have hdiv : -1 - 1 / ((m : ℝ) + 1) ≤ (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have hmul :
          ((m : ℝ) + 1) * ((-1 - 1 / ((m : ℝ) + 1)) * (n : ℝ)) ≤
            ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
        have heq :
            ((m : ℝ) + 1) * ((-1 - 1 / ((m : ℝ) + 1)) * (n : ℝ)) = -(((m : ℝ) + 2) * (n : ℝ)) := by
          field_simp [hm1_pos.ne']
          ring
        linarith
      exact le_of_mul_le_mul_left hmul hm1_pos
    linarith
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ((h4 m).and_eventually (eventually_gt_atTop 0)).mono ?_
    rintro n ⟨hn, hn0⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hreal :
        ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ -((m : ℝ) * (n : ℝ)) := by
      exact_mod_cast hn
    have hdiv : (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) ≤ -1 + 1 / ((m : ℝ) + 1) := by
      rw [div_le_iff₀ hn_pos]
      have hmul :
          ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤
            ((m : ℝ) + 1) * ((-1 + 1 / ((m : ℝ) + 1)) * (n : ℝ)) := by
        have heq :
            ((m : ℝ) + 1) * ((-1 + 1 / ((m : ℝ) + 1)) * (n : ℝ)) = -((m : ℝ) * (n : ℝ)) := by
          field_simp [hm1_pos.ne']
          ring
        linarith
      exact le_of_mul_le_mul_left hmul hm1_pos
    linarith
