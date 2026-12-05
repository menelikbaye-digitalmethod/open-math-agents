import OMAStatements.S_mo_247840
import Mathlib
open MeasureTheory Set OMA.S_mo_247840
private lemma amp (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (1/c^2)*(1/a^(3/4:ℝ)/b^(3/4:ℝ)) = c/(a*c^2)^(3/4:ℝ)/(b*c^2)^(3/4:ℝ) := by
  rw [Real.mul_rpow ha.le (sq_nonneg c), Real.mul_rpow hb.le (sq_nonneg c)]
  have h : (c^2)^(3/4:ℝ) * (c^2)^(3/4:ℝ) = c^3 := by
    rw [← Real.rpow_add (by positivity : 0 < c^2), ← Real.rpow_natCast_mul hc.le]
    norm_num
  have hn : (c^2)^(3/4:ℝ) ≠ 0 := by positivity
  have h1 : a^(3/4:ℝ) ≠ 0 := by positivity
  have h2 : b^(3/4:ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination h
private lemma pointwise (d e p q l t y : ℝ) (hd : 0 < d) (he : 0 < e) (hc : 0 < Real.cos t) : |1/Real.cos t^2| • kernel d e p q l (Real.tan t) y = compactKernel d e p q l t y := by
  let c := Real.cos t
  let s := Real.sin t
  let a := d+(s/c)^2+y^2
  let b := e+(s/c-p)^2+(y-q)^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hc' : 0 < c := hc
  have A : (d+y^2)*c^2+s^2 = a*c^2 := by dsimp [a]; field_simp; ring
  have D : (e+(y-q)^2)*c^2+(s-p*c)^2 = b*c^2 := by dsimp [b]; field_simp; ring
  have H : Real.sqrt a-Real.sqrt b = ((d+y^2-e-(y-q)^2-p^2)*c+2*p*s)/(Real.sqrt (a*c^2)+Real.sqrt (b*c^2)) := by
    rw [Real.sqrt_mul ha.le, Real.sqrt_mul hb.le, Real.sqrt_sq hc'.le]
    apply (eq_div_iff (by positivity)).2
    calc
      _ = (a-b)*c := by nlinarith only [congrArg (fun z : ℝ => z*c) (Real.sq_sqrt ha.le), congrArg (fun z : ℝ => z*c) (Real.sq_sqrt hb.le)]
      _ = _ := by dsimp [a,b]; field_simp; ring
  unfold kernel compactKernel
  rw [Real.tan_eq_sin_div_cos]
  change |1/c^2| • (((1/a^(3/4:ℝ)/b^(3/4:ℝ):ℝ):ℂ)*_) = _
  rw [abs_of_pos (by positivity : 0 < 1/c^2), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, amp a b c ha hb hc']
  change _ = ((c/((d+y^2)*c^2+s^2)^(3/4:ℝ)/((e+(y-q)^2)*c^2+(s-p*c)^2)^(3/4:ℝ):ℝ):ℂ)*_
  rw [A,D,H]
theorem OMA.solution : type_of% @OMA.S_mo_247840.main := by
  intro d e p q l B hd he hp hq hl hB
  apply intervalIntegral.integral_congr
  intro y hy
  dsimp only
  let S := Ioo (-(Real.pi/2)) (Real.pi/2)
  have hS : Real.tan '' S = univ := by
    apply eq_univ_of_forall
    intro x
    exact ⟨Real.arctan x, ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩, Real.tan_arctan x⟩
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi/2), integral_Ioc_eq_integral_Ioo]
  have h := integral_image_eq_integral_abs_deriv_smul (s := S) measurableSet_Ioo (fun t ht => (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo ht).ne').hasDerivWithinAt) Real.injOn_tan (fun x => kernel d e p q l x y)
  rw [hS, setIntegral_univ] at h
  rw [h]
  exact setIntegral_congr_fun measurableSet_Ioo (fun t ht => pointwise d e p q l t y hd he (Real.cos_pos_of_mem_Ioo ht))
