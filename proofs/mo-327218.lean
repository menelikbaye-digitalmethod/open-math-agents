import OMAStatements.S_mo_327218

open OMA.S_mo_327218 Polynomial intervalIntegral MeasureTheory

private theorem weight_eval (a b : ℝ) (ha : -1 < a) (hb : -1 < b) (F : Polynomial ℂ) :
    weighted a b F = gammaSum a b F := by
  let c : ℂ := ((2:ℝ)^a * (2:ℝ)^b : ℝ)
  let kernel (k : ℕ) (t : ℝ) := (t : ℂ)^((b:ℂ)+k) * (1-(t:ℂ))^(a:ℂ)
  have hb' (k : ℕ) : 0 < ((b:ℂ)+k+1).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha' : 0 < ((a:ℂ)+1).re := by simpa using (by linarith : 0 < a + 1)
  have hint (k : ℕ) : IntervalIntegrable (kernel k) volume 0 1 := by
    simpa [kernel] using Complex.betaIntegral_convergent (hb' k) ha'
  have hval (k : ℕ) : (∫ t in (0:ℝ)..1, kernel k t) =
      Complex.Gamma ((b:ℂ)+k+1) * Complex.Gamma ((a:ℂ)+1) /
      Complex.Gamma (((b:ℂ)+k+1)+((a:ℂ)+1)) := by
    simpa [Complex.betaIntegral, kernel] using Complex.betaIntegral_eq_Gamma_mul_div _ _ (hb' k) ha'
  let f := fun x : ℝ => (((1-x)^a * (1+x)^b : ℝ) : ℂ) * F.eval (((x+1)/2 : ℝ) : ℂ)
  have tr := intervalIntegral.smul_integral_comp_mul_sub (a:=0) (b:=1) f 2 1
  change (∫ x in (-1:ℝ)..1, f x) = _
  norm_num only [mul_zero, zero_sub, mul_one, Nat.reduceSub, show (2:ℝ)-1=1 by norm_num] at tr
  rw [← tr]
  have he : (∫ t in (0:ℝ)..1, f (2*t-1)) =
      ∫ t in (0:ℝ)..1, c * ∑ k ∈ F.support, F.coeff k * kernel k t := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    rw [Set.uIoo_of_lt (by norm_num)] at ht
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    dsimp [f, c]
    rw [show 1-(2*t-1) = 2*(1-t) by ring, show 1+(2*t-1) = 2*t by ring,
      show (2*t-1+1)/2 = t by ring]
    rw [Real.mul_rpow (by norm_num) (by linarith [ht.2] : 0 ≤ 1-t),
      Real.mul_rpow (by norm_num) ht.1.le, F.eval_eq_sum]
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow (by linarith [ht.2] : 0 ≤ 1-t),
      Complex.ofReal_cpow ht.1.le, Complex.ofReal_sub, Complex.ofReal_one, Polynomial.sum,
      kernel, Complex.cpow_add _ _ ht0, Complex.cpow_natCast]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [he, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun k _ => (hint k).const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul, hval]
  simp [gammaSum, c, Complex.real_smul, mul_assoc, Complex.ofReal_mul]

theorem OMA.solution : type_of% @OMA.S_mo_327218.main := by
  intro a b ha hb n j hj
  exact ⟨weight_eval a b ha hb _, weight_eval a b ha hb _⟩
