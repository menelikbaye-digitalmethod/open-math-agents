import OMAStatements.S_mo_483306
import Mathlib
open OMA.S_mo_483306

theorem OMA.solution : type_of% @OMA.S_mo_483306.main := by
 intro c hc h
 classical
 let z : Mode := (0,0)
 let u : Mode → ℂ := fun k => if k = z then 1 else 0
 have hu : Memℓp u 2 := by
   apply memℓp_gen
   apply summable_of_ne_finset_zero (s := {z})
   intro k hk
   simp_all [u]
 let a := -Real.pi/c
 let b := -(2*Real.pi)/c
 have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr Real.pi_ne_zero) hc.ne'
 have hb : b ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)) hc.ne'
 have H := h u hu a b ha hb
 rw [tsum_eq_single z, tsum_eq_single z] at H
 · have hz : lap z = 0 := by norm_num [lap,z]
   simp only [hz,add_zero,zero_add,one_pow,div_one] at H
   have e1 : -(a*c) = Real.pi := by dsimp [a]; field_simp
   have e2 : -(b*c) = 2*Real.pi := by dsimp [b]; field_simp
   have hq : diff c a b u z ≠ 0 := by
     simp [diff,hz,q,e1,e2,Complex.exp_pi_mul_I,Complex.exp_two_pi_mul_I,u,ha]
     norm_num
   have hp : 0 < ‖diff c a b u z‖^2 := by positivity
   have hd : 1 < (1+c)^2 := by nlinarith [sq_nonneg c]
   have := (le_div_iff₀ (by positivity : 0 < (1+c)^2)).mp H
   nlinarith [mul_pos hp (sub_pos.mpr hd)]
 · intro k hk; simp [diff,u,hk]
 · intro k hk; simp [diff,u,hk]
