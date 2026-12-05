import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2
import Mathlib

-- Credit: @ZJU-LAPUTA
-- Bound the inner logarithm by a rational Padé approximant, integrate, and bound its endpoints.
open Finset Real Set Filter MeasureTheory
open scoped BigOperators Topology
namespace TwinPrimeAngularIntegral

private noncomputable def angularDensity (s : ℝ) : ℝ :=
  log ((3-5*s)/2)/(s*(1-s))

private noncomputable def padeLogGap (y : ℝ) : ℝ :=
  (4/3:ℝ)*(y-1)/(y+1)+(y-1/y)/6-log y

private theorem hasDerivAt_padeLogGap {y : ℝ} (hy : 1 ≤ y) :
    HasDerivAt padeLogGap ((y-1)^4/(6*y^2*(y+1)^2)) y := by
  have hy0 : 0 < y := by linarith
  have hyp : 0 < y+1 := by linarith
  have hquot := (((hasDerivAt_id y).sub_const 1).const_mul (4/3:ℝ)).div
    ((hasDerivAt_id y).add_const 1) hyp.ne'
  have hinv := (hasDerivAt_const y (1:ℝ)).div (hasDerivAt_id y) hy0.ne'
  have hlin := ((hasDerivAt_id y).sub hinv).div_const 6
  have h := (hquot.add hlin).sub (Real.hasDerivAt_log hy0.ne')
  convert h using 1 <;> try rfl
  simp only [id_eq]
  field_simp [hy0.ne',hyp.ne']
  ring

/-- A rational upper approximation with an everywhere nonnegative derivative
error on `[1,∞)`. -/
theorem log_le_pade_upper {y : ℝ} (hy : 1 ≤ y) :
    log y ≤ (4/3:ℝ)*(y-1)/(y+1)+(y-1/y)/6 := by
  have hd : ∀ t ∈ Icc (1:ℝ) y,
      HasDerivAt padeLogGap ((t-1)^4/(6*t^2*(t+1)^2)) t :=
    fun t ht => hasDerivAt_padeLogGap ht.1
  have hm : MonotoneOn padeLogGap (Icc (1:ℝ) y) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t _ => by positivity)
  have h := hm (show (1:ℝ) ∈ Icc 1 y from ⟨le_rfl,hy⟩)
    (show y ∈ Icc 1 y from ⟨hy,le_rfl⟩) hy
  have hz : padeLogGap 1 = 0 := by norm_num [padeLogGap]
  rw [hz] at h
  exact sub_nonneg.mp h

private noncomputable def innerPadeMajor (s : ℝ) : ℝ :=
  73/(180*s)+4/(15*(1-s))-25/(18*(3-5*s))-16/(15*(1-s)^2)

private noncomputable def innerPadePrimitive (s : ℝ) : ℝ :=
  (73/180:ℝ)*log (10*s)+(4/15:ℝ)*log ((9/10:ℝ)/(1-s))-
    (5/18:ℝ)*log ((5/2:ℝ)/(3-5*s))-16/(15*(1-s))+32/27

private theorem density_le_innerPadeMajor {s : ℝ}
    (hs : s ∈ Icc (1/10:ℝ) (1/5)) :
    angularDensity s ≤ innerPadeMajor s := by
  have hs0 : 0 < s := by linarith [hs.1]
  have h1 : 0 < 1-s := by linarith [hs.2]
  have h3 : 0 < 3-5*s := by linarith [hs.2]
  have hy : 1 ≤ (3-5*s)/2 := by linarith [hs.2]
  have hyp : 0 < (3-5*s)/2+1 := by linarith
  have hl := log_le_pade_upper hy
  unfold angularDensity innerPadeMajor
  calc
    _ ≤ ((4/3:ℝ)*((3-5*s)/2-1)/((3-5*s)/2+1)+
        ((3-5*s)/2-1/((3-5*s)/2))/6)/(s*(1-s)) :=
      div_le_div_of_nonneg_right hl (mul_pos hs0 h1).le
    _ = _ := by
      field_simp [hs0.ne',h1.ne',h3.ne',hyp.ne']
      ring

private theorem hasDerivAt_innerPadePrimitive {s : ℝ}
    (hs : s ∈ Icc (1/10:ℝ) (1/5)) :
    HasDerivAt innerPadePrimitive (innerPadeMajor s) s := by
  have hs0 : 0 < s := by linarith [hs.1]
  have h1 : 0 < 1-s := by linarith [hs.2]
  have h3 : 0 < 3-5*s := by linarith [hs.2]
  have hd1 := (hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)
  have hd3 := (hasDerivAt_const s (3:ℝ)).sub ((hasDerivAt_id s).const_mul (5:ℝ))
  have hl1 := (((hasDerivAt_id s).const_mul (10:ℝ)).log
    (by positivity : 10*s ≠ 0)).const_mul (73/180:ℝ)
  have hl2 := (((hasDerivAt_const s (9/10:ℝ)).div hd1 h1.ne').log
    (by positivity : (9/10:ℝ)/(1-s) ≠ 0)).const_mul (4/15:ℝ)
  have hl3 := (((hasDerivAt_const s (5/2:ℝ)).div hd3 h3.ne').log
    (by positivity : (5/2:ℝ)/(3-5*s) ≠ 0)).const_mul (5/18:ℝ)
  have hr := (hasDerivAt_const s (16:ℝ)).div (hd1.const_mul (15:ℝ))
    (by positivity : 15*(1-s) ≠ 0)
  have h := (((hl1.add hl2).sub hl3).sub hr).add_const (32/27:ℝ)
  convert h using 1 <;> try rfl
  unfold innerPadeMajor
  simp only [Pi.sub_apply,Pi.div_apply,id_eq]
  field_simp [hs0.ne',h1.ne',h3.ne']
  ring

private theorem log_two_split :
    log (2:ℝ) = log (8/7:ℝ)+log (7/6:ℝ)+log (6/5:ℝ)+log (5/4:ℝ) := by
  have h1 := Real.log_mul (by norm_num : (8/7:ℝ) ≠ 0) (by norm_num : (7/6:ℝ) ≠ 0)
  have h2 := Real.log_mul (by norm_num : (4/3:ℝ) ≠ 0) (by norm_num : (6/5:ℝ) ≠ 0)
  have h3 := Real.log_mul (by norm_num : (8/5:ℝ) ≠ 0) (by norm_num : (5/4:ℝ) ≠ 0)
  norm_num at h1 h2 h3
  linarith only [h1,h2,h3]

/-- Every coefficient is nonnegative after the repeated log(5/4) is combined. -/
private theorem innerPade_endpoint_bound :
    (73/180:ℝ)*log 2+(4/15:ℝ)*log (9/8:ℝ)-
      (5/18:ℝ)*log (5/4:ℝ)-4/27 ≤ 677419051/6616209600 := by
  have hu1 := log_le_pade_upper (y := (8/7:ℝ)) (by norm_num)
  have hu2 := log_le_pade_upper (y := (7/6:ℝ)) (by norm_num)
  have hu3 := log_le_pade_upper (y := (6/5:ℝ)) (by norm_num)
  have hu4 := log_le_pade_upper (y := (5/4:ℝ)) (by norm_num)
  have hu5 := log_le_pade_upper (y := (9/8:ℝ)) (by norm_num)
  calc
    _ = (73/180:ℝ)*(log (8/7:ℝ)+log (7/6:ℝ)+log (6/5:ℝ))+
        (23/180:ℝ)*log (5/4:ℝ)+(4/15:ℝ)*log (9/8:ℝ)-4/27 := by
      rw [log_two_split]
      ring
    _ ≤ _ := by
      norm_num at hu1 hu2 hu3 hu4 hu5 ⊢
      linarith only [hu1,hu2,hu3,hu4,hu5]

/-- A completely rational, independently checked inner-Padé angular bound. -/
theorem angular_integral_bound_tighter :
    (∫ s in (1/10:ℝ)..(1/5:ℝ), angularDensity s) ≤ 677419051/6616209600 := by
  have hab : (1/10:ℝ) ≤ 1/5 := by norm_num
  have hcont : ContinuousOn angularDensity (uIcc (1/10:ℝ) (1/5)) := by
    rw [uIcc_of_le hab]
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have h1 : 0 < 1-s := by linarith [hs.2]
    have h3 : 0 < 3-5*s := by linarith [hs.2]
    apply ContinuousAt.continuousWithinAt
    unfold angularDensity
    fun_prop (disch := positivity)
  have hmcont : ContinuousOn innerPadeMajor (uIcc (1/10:ℝ) (1/5)) := by
    rw [uIcc_of_le hab]
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have h1 : 0 < 1-s := by linarith [hs.2]
    have h3 : 0 < 3-5*s := by linarith [hs.2]
    apply ContinuousAt.continuousWithinAt
    unfold innerPadeMajor
    fun_prop (disch := positivity)
  have hd : ∀ s ∈ uIcc (1/10:ℝ) (1/5),
      HasDerivAt innerPadePrimitive (innerPadeMajor s) s := by
    rw [uIcc_of_le hab]
    exact fun s hs => hasDerivAt_innerPadePrimitive hs
  have hmaj := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hmcont.intervalIntegrable
  calc
    _ ≤ ∫ s in (1/10:ℝ)..(1/5:ℝ), innerPadeMajor s :=
      intervalIntegral.integral_mono_on hab hcont.intervalIntegrable hmcont.intervalIntegrable
        (fun _ hs => density_le_innerPadeMajor hs)
    _ = innerPadePrimitive (1/5)-innerPadePrimitive (1/10) := hmaj
    _ = (73/180:ℝ)*log 2+(4/15:ℝ)*log (9/8:ℝ)-
        (5/18:ℝ)*log (5/4:ℝ)-4/27 := by norm_num [innerPadePrimitive] <;> ring
    _ ≤ 677419051/6616209600 := innerPade_endpoint_bound

end TwinPrimeAngularIntegral

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R2.H2 := by
  exact TwinPrimeAngularIntegral.angular_integral_bound_tighter
