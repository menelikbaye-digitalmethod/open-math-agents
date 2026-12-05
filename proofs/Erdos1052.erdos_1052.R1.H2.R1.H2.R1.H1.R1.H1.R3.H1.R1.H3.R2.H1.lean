import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R2
-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H3.R2
-- Credit: @muhuuh
-- With p2 = 9113387193240421672340993 and v_p2(n) % 16 = 8, p2^8 + 1 divides 2n, and 241 divides
-- p2^8 + 1. As 241 < 1500 it is a simple prime of n, so 1 + 241 = 2 * 11^2 divides 2n and 11 divides n,
-- which the small-prime whitelist forbids. So the hypotheses of H1 are contradictory.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R2.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _hns S hSdef hSb hprod _h4 _h3 _h5 _h7 _h19 _hN _h16 _h64 _h31 hwl _h223 _h32 _h65537
    _he65537 _hz1 hz2 _hev1 _hev2 _he1 he2
  exfalso
  have pp2 : Nat.Prime 9113387193240421672340993 := ((hSdef _).1 hz2).1
  have d2 : 9113387193240421672340993 ∣ n :=
    dvd_trans (dvd_pow_self _ two_ne_zero) ((hSdef _).1 hz2).2.2
  have c : n.factorization 9113387193240421672340993 % (2 * 8) = 8 := by omega
  have h241 : 241 ∣ n := kdiv hn pp2 d2 c (by norm_num) (by norm_num)
  have h242 : 1 + 241 ∣ 2 * n := chain n 241 hn S hSdef hSb hprod (by norm_num) (by norm_num)
    (by norm_num) h241
  have h121 : 121 ∣ n :=
    Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) (by simpa using h242)
  have h11 : 11 ∣ n := dvd_trans (by norm_num) h121
  exact wl n 11 hwl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h11
