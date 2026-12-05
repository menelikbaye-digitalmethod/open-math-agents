import OMAStatements.S_mo_195304
import Mathlib
open OMA.S_mo_195304 Real MeasureTheory Set
open scoped ContDiff
noncomputable section
private def c (i : ℕ) (x : ℝ) := cos (w i*x)
private def e (i : ℕ) (t : ℝ) := exp (-(w i)^2*t)
private lemma endc (i : ℕ) : c i 1 = 0 := by
  unfold c w
  rw [mul_one, show ((i:ℝ)+1/2)*π = i*π+π/2 by ring, cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]
private lemma J (n : ℤ) : (∫ x in (0:ℝ)..1, cos ((n*π)*x)) = if n=0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · rw [intervalIntegral.integral_comp_mul_left cos (mul_ne_zero (by exact_mod_cast h) pi_ne_zero), integral_cos]; simp [sin_int_mul_pi]
private lemma orth (n m : ℕ) : (∫ x in (0:ℝ)..1, 2*c n x*c m x) = if n=m then 1 else 0 := by
  have h (x : ℝ) : 2*c n x*c m x = cos (((((n:ℤ)-m:ℤ):ℝ)*π)*x) + cos (((((n:ℤ)+m+1:ℤ):ℝ)*π)*x) := by
    unfold c w; rw [two_mul_cos_mul_cos]; push_cast; congr 2 <;> ring
  simp_rw [h]; rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), J, J]; split_ifs <;> first | omega | norm_num
private lemma es (t : ℝ) (ht : 0<t) : Summable (fun n => e n t) := by
  unfold e; simp_rw [show ∀ n, -(w n)^2*t = -t*(w n)^2 by intro; ring]; apply summable_exp_nat_mul_of_ge (by linarith); intro n; unfold w; have hn : 0 ≤ (n:ℝ) := by positivity
  have h : (n:ℝ)+1 ≤ ((n:ℝ)+1/2)*π := by nlinarith [pi_gt_three, mul_nonneg hn (sub_nonneg.mpr pi_gt_three.le)]
  nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ (n:ℝ)+1) h, sq_nonneg (n:ℝ)]
private lemma bound (n : ℕ) (x y t : ℝ) : ‖2*c n x*c n y*e n t‖ ≤ 2*e n t := by
  unfold c e; simp only [Real.norm_eq_abs,abs_mul,abs_exp,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc _ ≤ 2*1*1*exp (-(w n)^2*t) := by gcongr <;> apply abs_cos_le_one
       _ = _ := by ring
private lemma cg (x t : ℝ) (ht : 0<t) : Continuous (fun y => G x y t) := by
  unfold G; apply continuous_tsum (u := fun n => 2*e n t) (fun n => by fun_prop) ((es t ht).mul_left 2); exact fun n y => bound n x y t
private lemma proj (x t : ℝ) (ht : 0<t) (m : ℕ) : (∫ y in (0:ℝ)..1, G x y t*c m y) = c m x*e m t := by
  let F := fun (n : ℕ) (y : ℝ) => (c n x*e n t)*(2*c n y*c m y)
  have eq (y : ℝ) : G x y t*c m y = ∑' n, F n y := by
    unfold G; rw [← tsum_mul_right]; congr 1; funext n; dsimp [F,c,e]; ring
  have hi (n : ℕ) : Continuous (F n) := by dsimp [F,c]; fun_prop
  have hb (n : ℕ) (y : ℝ) : ‖F n y‖ ≤ 2*e n t := by
    dsimp [F,c,e]; simp only [Real.norm_eq_abs, abs_mul, abs_exp, abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc _ ≤ (1 * exp (-(w n)^2*t)) * (2*1*1) := by gcongr <;> apply abs_cos_le_one
         _ = _ := by ring
  simp_rw [eq]; rw [intervalIntegral.integral_of_le (by norm_num), ← integral_tsum_of_summable_integral_norm (fun n => (hi n).integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  · rw [tsum_eq_single m]
    · rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]; dsimp [F]; rw [intervalIntegral.integral_const_mul,orth]; simp
    · intro n hn; rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]; dsimp [F]; rw [intervalIntegral.integral_const_mul,orth]; simp [hn]
  · apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _ ((es t ht).mul_left 2); intro n
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    calc _ ≤ ∫ _y in (0:ℝ)..1, 2*e n t := intervalIntegral.integral_mono (by norm_num) ((hi n).norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (hb n)
         _ = _ := by simp
private lemma cm (n : ℕ) : ContDiff ℝ ∞ (c n) := by unfold c; fun_prop
private lemma meanC (n : ℕ) : (∫ y in (0:ℝ)..1, c n y) = (w n)⁻¹ * sin (w n) := by unfold c; rw [intervalIntegral.integral_comp_mul_left cos (by unfold w; positivity : w n ≠ 0),integral_cos]; simp
private lemma moments (a b : ℝ) : (∫ y in (0:ℝ)..1, a*c 0 y + b*c 1 y) = (a-b/3)* (2/π) := by
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold c; fun_prop) (by apply Continuous.intervalIntegrable; unfold c; fun_prop), intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, meanC,meanC]; unfold w; push_cast; rw [show ((0:ℝ)+1/2)*π=π/2 by ring,show ((1:ℝ)+1/2)*π=π/2+π by ring,sin_add_pi,sin_pi_div_two]; field_simp; ring
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195304.main) := by
  intro H
  let f := fun x => 1*c 0 x + 3*c 1 x
  let u := fun x t => e 0 t*c 0 x + (3*e 1 t)*c 1 x
  have hd (n : ℕ) : HasDerivAt (c n) 0 0 := by
    have h : HasDerivAt (fun x : ℝ => w n*x) (w n) 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_mul (w n)
    have hv := (Real.hasDerivAt_cos (w n*0)).comp 0 h
    simp only [mul_zero,sin_zero,neg_zero,zero_mul] at hv
    exact hv
  have df : deriv f 0 = 0 := by
    have hv := (((hd 0).const_mul 1).add ((hd 1).const_mul 3)).deriv
    simp only [mul_zero,add_zero] at hv
    exact hv
  have h := H (fun _ => 0) (fun _ => 0) (fun _ => 1) f 0 u contDiff_const contDiff_const contDiff_const ((contDiff_const.mul (cm 0)).add (contDiff_const.mul (cm 1))) (by simpa using df) (by simpa [f,endc] using (moments 1 3).symm) (by
    intro x hx t ht; rcases ht.eq_or_lt with h | ht
    · subst t; simp [u,F,f,e]
    have hz (s : ℝ) : G x 1 s = 0 := by unfold G; simp only [show ∀ n, cos (w n*1)=0 from endc,mul_zero,zero_mul,tsum_zero]
    simp [F,ht.ne',hz]; dsimp [u,f]; simp_rw [one_mul,mul_add,show ∀ (y:ℝ), G x y t*(3*c 1 y)=3*(G x y t*c 1 y) by intro; ring]; rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,proj x t ht,proj x t ht]
    · ring
    · exact ((cg x t ht).mul (cm 0).continuous).intervalIntegrable _ _
    · exact (continuous_const.mul ((cg x t ht).mul (cm 1).continuous)).intervalIntegrable _ _)
  have hr := h.2.2.2 1 (by norm_num)
  simp only [u,endc,mul_zero,add_zero,one_mul,moments] at hr
  have hh : e 1 1 < e 0 1 := by unfold e w; apply exp_lt_exp.mpr; norm_num; nlinarith [sq_pos_of_pos pi_pos]
  field_simp at hr; linarith
