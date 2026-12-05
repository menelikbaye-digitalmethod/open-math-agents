import OMAStatements.S_mo_391045

open Real intervalIntegral

private theorem mode (k : ℤ) (b : ℝ) :
    (∫ t in (0:ℝ)..2*π, cos (k*t+b)) = if k=0 then 2*π*cos b else 0 := by
  split_ifs with h
  · simp [h]
  · rw [integral_comp_mul_add cos (Int.cast_ne_zero.mpr h),integral_cos,
      add_comm ((k:ℝ)*(2*π)),sin_add_int_mul_two_pi]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_391045.main := by
  intro u lo hi
  let a := arccos u
  change (∫ t in (0:ℝ)..2*π, cos t^3*cos (t-a)^3) = _
  have decomp (t : ℝ) : cos t^3*cos (t-a)^3 =
      (cos (3*a)+9*cos a+cos ((6:ℤ)*t+(-3*a))+3*cos ((2:ℤ)*t+a)+
      3*cos ((4:ℤ)*t+(-a))+3*cos ((-2:ℤ)*t+(3*a))+
      3*cos ((4:ℤ)*t+(-3*a))+9*cos ((2:ℤ)*t+(-a)))/32 := by
    have h (x y : ℝ) := two_mul_cos_mul_cos x y
    have h1 := h (3*t) (3*(t-a))
    have h2 := h (3*t) (t-a)
    have h3 := h t (3*(t-a))
    have h4 := h t (t-a)
    calc
      _ = (cos (3*t)+3*cos t)*(cos (3*(t-a))+3*cos (t-a))/16 := by rw [cos_three_mul, cos_three_mul]; ring
      _ = _ := by
        push_cast
        ring_nf at h1 h2 h3 h4 ⊢
        linear_combination h1/32+3*h2/32+3*h3/32+9*h4/32
  simp_rw [decomp]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [integral_div,integral_add,integral_const_mul,mode,integral_const]
  norm_num [cos_three_mul,a,cos_arccos lo hi]
  ring
