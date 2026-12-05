import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R3.H3.
Original proof: @futurum-dev, PR #43865.
Reuse the already imported ancestor's `Erdos1052C7.prod_one_add_mul_le`:
when |S| >= 21, the product of (1 + 24/z) is at most 2101/2097,
so the product of (1 + 5/z) is at most 1 + (5/24)(4/2097) < 2501/2500.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3.H3 := by
  intro S hz hprod hbig
  by_contra hcon
  have hk : (21 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast (by omega : 21 ≤ S.card)
  have hle : ∏ z ∈ S, (1 + 24 / (z : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    apply Finset.prod_le_prod (fun z _ => by positivity)
    intro z h
    have h1 : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hz z h
    have hzpos : (0 : ℚ) < z := by linarith
    have hd : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    rw [le_div_iff₀ hd]
    have h2 : 24 / (z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 24 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hzpos]
      nlinarith
    linarith
  have hscaled := prod_one_add_mul_le S (fun z => 24 / (z : ℚ)) (5 / 24)
    (by norm_num) (by norm_num) (fun z _ => by positivity)
  norm_num [← mul_div_assoc] at hscaled
  linarith
