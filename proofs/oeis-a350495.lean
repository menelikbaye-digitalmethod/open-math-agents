import OMAStatements.S_oeis_a350495

namespace Proof_S_oeis_a350495

open Filter Set MeasureTheory LaurentPolynomial
open scoped Topology

noncomputable def kernel (n : ℕ) (t : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, Real.cos ((k : ℝ)^2 * t)^2

lemma kernel_cont (n : ℕ) : Continuous (kernel n) := by
  unfold kernel
  fun_prop

noncomputable def circleEval (t : ℝ) : LaurentPolynomial ℤ →+* ℂ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
    (Units.mk0 (Complex.exp ((t : ℂ) * Complex.I)) (Complex.exp_ne_zero _))

lemma circleEval_T (t : ℝ) (k : ℤ) :
    circleEval t (T k) = Complex.exp (((k : ℝ) * t : ℝ) * Complex.I) := by
  rw [circleEval, eval₂_T, Units.val_zpow_eq_zpow_val]
  change Complex.exp ((t : ℂ) * Complex.I) ^ k = _
  rw [← Complex.exp_int_mul]
  push_cast
  rw [mul_assoc]

lemma circleEval_cont (p : LaurentPolynomial ℤ) :
    Continuous (fun t => circleEval t p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    have he : (fun t => circleEval t (f + g)) =
        (fun t => circleEval t f) + (fun t => circleEval t g) :=
      funext (fun t => map_add (circleEval t) f g)
    rw [he]
    exact hf.add hg
  | C_mul_T k r =>
    simp only [map_mul, circleEval, eval₂_C]
    change Continuous (fun t => (r : ℂ) * circleEval t (T k))
    simp_rw [circleEval_T]
    fun_prop

/-- Integrating a Laurent monomial around the circle selects its constant coefficient. -/
lemma integral_character (k : ℤ) :
    (∫ t in -Real.pi..Real.pi, Complex.exp (((k : ℝ) * t : ℝ) * Complex.I)) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [intervalIntegral.integral_const]
    ring
  · have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have he (t : ℝ) :
        Complex.exp (((k : ℝ) * t : ℝ) * Complex.I) =
          Complex.exp (((k : ℂ) * Complex.I) * t) := by push_cast; ring_nf
    simp_rw [he]
    rw [integral_exp_mul_complex hc, if_neg hk]
    have hsin : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi k
    have hp : Complex.exp ((k : ℂ) * Complex.I * (Real.pi : ℂ)) =
        Complex.exp ((k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      rw [show (k : ℂ) * Complex.I * (Real.pi : ℂ) =
        ((k : ℝ) * Real.pi : ℝ) * Complex.I by push_cast; ring]
      rw [show (k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) =
        ((-((k : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg, ← Complex.ofReal_sin, hsin]
      simp
    rw [hp, sub_self, zero_div]

lemma integral_circleEval (p : LaurentPolynomial ℤ) :
    (∫ t in -Real.pi..Real.pi, circleEval t p) =
      ((2 * Real.pi : ℝ) : ℂ) * (AddMonoidAlgebra.coeff p 0 : ℂ) := by
  induction p using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add]
    rw [intervalIntegral.integral_add ((circleEval_cont f).intervalIntegrable _ _)
      ((circleEval_cont g).intervalIntegrable _ _), hf, hg]
    change _ = _ * (((AddMonoidAlgebra.coeff f 0 + AddMonoidAlgebra.coeff g 0 : ℤ) : ℂ))
    push_cast
    ring
  | C_mul_T k r =>
    have he (t : ℝ) : circleEval t (C r * T k) =
        (r : ℂ) * Complex.exp (((k : ℝ) * t : ℝ) * Complex.I) := by
      rw [map_mul, circleEval_T]
      simp [circleEval]
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul, integral_character, ← single_eq_C_mul_T]
    change _ = _ * ((Finsupp.single k r 0 : ℤ) : ℂ)
    rw [Finsupp.single_apply]
    split_ifs <;> simp_all [mul_comm]

lemma circleEval_pair (t : ℝ) (k : ℤ) :
    circleEval t (T k + T (-k)) = (2 : ℂ) * (Real.cos ((k : ℝ) * t) : ℂ) := by
  rw [map_add, circleEval_T, circleEval_T]
  rw [show ((((-k : ℤ) : ℝ) * t : ℝ) : ℂ) = -(((k : ℝ) * t : ℝ) : ℂ) by
    push_cast; ring]
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
  ring

lemma circleEval_poly (n : ℕ) (t : ℝ) :
    circleEval t (OMA.S_oeis_a350495.P n) =
      (((4 : ℝ)^n * kernel n t : ℝ) : ℂ) := by
  simp only [OMA.S_oeis_a350495.P, kernel, map_prod, map_pow, circleEval_pair, Int.cast_pow,
    Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
  simp [show (2 : ℂ)^2 = 4 by norm_num]

lemma kernel_periodic (n : ℕ) : Function.Periodic (kernel n) Real.pi := by
  intro t
  unfold kernel
  apply Finset.prod_congr rfl
  intro k _
  rw [show (k : ℝ)^2 * (t + Real.pi) = (k : ℝ)^2 * t + ((k^2 : ℕ) : ℝ) * Real.pi by
    push_cast; ring, Real.cos_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm (k^2) 2,
    pow_mul]
  norm_num

/-- The squared cosine factors have period π, so one period suffices for coefficient extraction. -/
lemma coefficient_integral (n : ℕ) :
    (OMA.S_oeis_a350495.a n : ℝ) =
      (4 : ℝ)^n / Real.pi * ∫ t in -(Real.pi / 2)..(Real.pi / 2), kernel n t := by
  have hc := integral_circleEval (OMA.S_oeis_a350495.P n)
  simp_rw [circleEval_poly] at hc
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul] at hc
  have hr := congrArg Complex.re hc
  simp only [Complex.ofReal_re, ← Complex.ofReal_intCast, ← Complex.ofReal_mul] at hr
  change (4 : ℝ)^n * (∫ t in -Real.pi..Real.pi, kernel n t) =
    2 * Real.pi * (OMA.S_oeis_a350495.a n : ℝ) at hr
  have hper := (kernel_periodic n).intervalIntegral_add_zsmul_eq 2 (-Real.pi)
    (fun a b => (kernel_cont n).intervalIntegrable a b)
  have hadd := (kernel_periodic n).intervalIntegral_add_eq (-Real.pi) (-(Real.pi / 2))
  rw [show -Real.pi + (2 : ℤ) • Real.pi = Real.pi by simp; ring,
    show -Real.pi + Real.pi = 0 by ring] at hper
  rw [show -Real.pi + Real.pi = 0 by ring,
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at hadd
  rw [hper, hadd, two_zsmul] at hr
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (ne_of_gt Real.pi_pos)).2
  linear_combination -hr / 2

noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) ^ ((5 : ℝ)/2)

lemma scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

lemma scale_sq (n : ℕ) : scale n ^ 2 = (n : ℝ)^5 := by
  rw [scale, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

lemma fourth_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ)^4) =
      (6*(n : ℝ)^5 + 15*(n : ℝ)^4 + 10*(n : ℝ)^3 - n)/30 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

noncomputable def moment (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, (k : ℝ)^4) / (n : ℝ)^5

lemma moment_limit : Tendsto moment atTop (𝓝 (1/5)) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let f (z : ℝ) : ℝ := (6 + 15*z + 10*z^2 - z^4)/30
  have hf : Continuous f := by unfold f; fun_prop
  have hh : Tendsto (fun n : ℕ => f ((n : ℝ)⁻¹)) atTop (𝓝 (f 0)) :=
    (hf.continuousAt (x := 0)).tendsto.comp hi
  have h0 : f 0 = 1/5 := by norm_num [f]
  rw [h0] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  dsimp [f, moment]
  rw [fourth_sum]
  field_simp

lemma product_error (s : Finset ℕ) (f g : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)| ≤ ∑ i ∈ s, |f i - g i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    let p := ∏ i ∈ s, f i
    let q := ∏ i ∈ s, g i
    have hp : |p| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg (fun i _ => (hf i).1))]
      exact Finset.prod_le_one (fun i _ => (hf i).1) (fun i _ => (hf i).2)
    have hga : |g a| ≤ 1 := by
      rw [abs_of_nonneg (hg a).1]
      exact (hg a).2
    change |f a * p - g a * q| ≤ _
    rw [show f a * p - g a * q = (f a - g a) * p + g a * (p - q) by ring]
    calc
      _ ≤ |(f a-g a)*p| + |g a*(p-q)| := abs_add_le _ _
      _ ≤ |f a - g a| + |p-q| := by
        simp only [abs_mul]
        simpa only [mul_one, one_mul] using add_le_add
          (mul_le_mul_of_nonneg_left hp (abs_nonneg (f a - g a)))
          (mul_le_mul_of_nonneg_right hga (abs_nonneg (p-q)))
      _ ≤ _ := add_le_add_right ih _

/-- Taylor bounds for sine and the exponential give a fourth-order error for one factor. -/
lemma cosine_error (y : ℝ) (hy : y^2 ≤ 1) :
    |Real.cos y ^ 2 - Real.exp (-y^2)| ≤ 2*y^4 := by
  have h₁ : |y^2 - Real.sin y ^ 2| ≤ y^4 / 3 := by
    rw [show y^2 - Real.sin y ^ 2 = (y - Real.sin y) * (y + Real.sin y) by ring, abs_mul]
    have hsum : |y + Real.sin y| ≤ 2*|y| :=
      (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_abs (x := y)])
    calc
      _ ≤ (|y|^3 / 6) * (2*|y|) :=
        mul_le_mul (Real.abs_sub_sin_le y) hsum (abs_nonneg _) (by positivity)
      _ = _ := by rw [show |y|^3 / 6 * (2*|y|) = (|y|^2)^2 / 3 by ring, sq_abs]; ring
  have hy' : |-y^2| ≤ 1 := by simpa [abs_of_nonneg (sq_nonneg y)] using hy
  have h₂ := Real.exp_bound (n := 2) hy' (by decide)
  norm_num [Finset.sum_range_succ, abs_of_nonneg (sq_nonneg y)] at h₂
  have he : 1 - y^2 = 1 + -(y^2) := by ring
  have hl : |Real.exp (-y^2) - (1 - y^2)| ≤ y^4 := by
    rw [he]
    nlinarith only [h₂, pow_nonneg (sq_nonneg y) 2]
  have htr := abs_sub_le (Real.cos y ^ 2) (1-y^2) (Real.exp (-y^2))
  rw [abs_sub_comm (1-y^2), show Real.cos y ^ 2 - (1-y^2) = y^2 - Real.sin y ^ 2 by
    linarith only [Real.sin_sq_add_cos_sq y]] at htr
  nlinarith only [htr, h₁, hl, pow_nonneg (sq_nonneg y) 2]

lemma angle_sq_le (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) (x : ℝ) :
    ((k : ℝ)^2 * (x / scale n))^2 ≤ x^2/n := by
  have hr : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  rw [mul_pow, div_pow, scale_sq]
  calc
    _ ≤ (n : ℝ)^4 * (x^2/(n : ℝ)^5) := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg k) hk' 4)
        (by positivity)
    _ = _ := by field_simp

lemma exponential_product (n : ℕ) (x : ℝ) :
    (∏ k ∈ Finset.Icc 1 n, Real.exp (-(((k : ℝ)^2*(x/scale n))^2))) =
      Real.exp (-moment n * x^2) := by
  rw [← Real.exp_sum]
  congr 1
  have he (k : ℕ) : -(((k : ℝ)^2*(x/scale n))^2) =
      (- (x^2/(n : ℝ)^5)) * (k : ℝ)^4 := by
    rw [mul_pow, div_pow, scale_sq]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  unfold moment
  ring

/-- The total Taylor error tends to zero, and the fourth moment gives the Gaussian exponent. -/
lemma kernel_limit (x : ℝ) :
    Tendsto (fun n => kernel n (x / scale n)) atTop (𝓝 (Real.exp (-(1/5) * x^2))) := by
  have hexp : Tendsto (fun n => Real.exp (-moment n * x^2)) atTop
      (𝓝 (Real.exp (-(1/5) * x^2))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (moment_limit.neg.mul_const _)
  apply hexp.congr_dist
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => (2*x^4) / n) atTop (𝓝 0) := by
    simpa only [← div_eq_mul_inv, mul_zero] using hi.const_mul (2*x^4)
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hz
  have hx : ∀ᶠ n : ℕ in atTop, x^2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x^2))
  filter_upwards [hx, eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have hp : (0 : ℝ) < n := by exact_mod_cast hn'
  let y (k : ℕ) := (k : ℝ)^2 * (x / scale n)
  have he := product_error (Finset.Icc 1 n) (fun k => Real.cos (y k)^2)
    (fun k => Real.exp (-(y k)^2)) (fun _ => ⟨sq_nonneg _, Real.cos_sq_le_one _⟩)
    (fun _ => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩)
  rw [Real.dist_eq, abs_sub_comm, ← exponential_product]
  apply he.trans
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 n, 2*(x^2/n)^2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hb : y k ^ 2 ≤ x^2/n := angle_sq_le n k hn' (Finset.mem_Icc.mp hk).2 x
      have h1 : y k ^ 2 ≤ 1 := hb.trans ((div_le_iff₀ hp).2 (by simpa using hn))
      have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg (y k)) hb 2)
        (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [← pow_mul] using (cosine_error (y k) h1).trans (by simpa only [← pow_mul] using h4)
    _ = _ := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp

noncomputable def energy (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, Real.sin ((k : ℝ)^2 * t)^2

lemma energy_neg (n : ℕ) (t : ℝ) : energy n (-t) = energy n t := by
  simp [energy, Real.sin_neg]

lemma energy_abs (n : ℕ) (t : ℝ) : energy n |t| = energy n t := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, energy_neg]

lemma sin_sq_lower {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    x^2 / 4 ≤ Real.sin x ^ 2 := by
  have hp : (1/2 : ℝ) ≤ 2 / Real.pi :=
    (le_div_iff₀ Real.pi_pos).2 (by linarith [Real.pi_lt_four])
  have ha : |x| / 2 ≤ |Real.sin x| := by
    calc
      |x| / 2 = (1/2 : ℝ) * |x| := by ring
      _ ≤ (2 / Real.pi) * |x| := mul_le_mul_of_nonneg_right hp (abs_nonneg _)
      _ ≤ _ := Real.mul_abs_le_abs_sin hx
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ |x| / 2) ha 2
  rw [div_pow, sq_abs, sq_abs] at hs
  norm_num at hs ⊢
  exact hs

lemma abs_sin_add_le (x y : ℝ) :
    |Real.sin (x + y)| ≤ |Real.sin x| + |Real.sin y| := by
  rw [Real.sin_add]
  calc
    _ ≤ |Real.sin x * Real.cos y| + |Real.cos x * Real.sin y| := abs_add_le _ _
    _ ≤ _ := by
      simp only [abs_mul]
      have h₁ := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y) (abs_nonneg (Real.sin x))
      have h₂ := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one x) (abs_nonneg (Real.sin y))
      simpa only [mul_one, one_mul] using add_le_add h₁ h₂

lemma sin_second_difference (a b c : ℝ) :
    Real.sin (a + c - 2*b)^2 ≤
      6 * (Real.sin a^2 + Real.sin b^2 + Real.sin c^2) := by
  have h₁ := abs_sin_add_le (a + c) (-(2*b))
  have h₂ := abs_sin_add_le a c
  have h₃ := abs_sin_add_le b b
  rw [← two_mul b] at h₃
  simp only [← sub_eq_add_neg, Real.sin_neg, abs_neg] at h₁
  have hh : |Real.sin (a+c-2*b)| ≤ |Real.sin a| + 2 * |Real.sin b| + |Real.sin c| := by
    linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  have ha := sq_abs (Real.sin a)
  have hb := sq_abs (Real.sin b)
  have hc := sq_abs (Real.sin c)
  rw [sq_abs] at hs
  nlinarith only [hs, ha, hb, hc, sq_nonneg (|Real.sin a| - |Real.sin c|),
    sq_nonneg (2*|Real.sin a| - |Real.sin b|),
    sq_nonneg (2*|Real.sin c| - |Real.sin b|)]

lemma sum_energy_le (n m : ℕ) (f : ℕ → ℕ) (hf : Function.Injective f)
    (hmem : ∀ k ∈ Finset.Icc 1 m, f k ∈ Finset.Icc 1 n) (t : ℝ) :
    (∑ k ∈ Finset.Icc 1 m, Real.sin ((f k : ℝ)^2 * t)^2) ≤ energy n t := by
  let g (k : ℕ) : ℝ := Real.sin ((k : ℝ)^2 * t)^2
  change (∑ k ∈ Finset.Icc 1 m, g (f k)) ≤ ∑ k ∈ Finset.Icc 1 n, g k
  rw [← Finset.sum_image (f := g) (fun _ _ _ _ h => hf h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      exact hmem j hj)
    (fun _ _ _ => sq_nonneg _)

/-- The second difference of k² at step h is 2h². Averaging the resulting sine bound controls it by the energy. -/
lemma second_difference_energy (n h : ℕ) (hh : h ≤ n/4) (t : ℝ) :
    (n/2 : ℕ) * Real.sin (2*(h : ℝ)^2*t)^2 ≤ 18 * energy n t := by
  have hs (j : ℕ) (hj : j ≤ 2) :
      (∑ k ∈ Finset.Icc 1 (n/2), Real.sin (((k + j*h : ℕ) : ℝ)^2*t)^2)
        ≤ energy n t := by
    apply sum_energy_le (f := fun k => k + j*h)
    · intro a b hEq
      change a + j*h = b + j*h at hEq
      omega
    · intro k hk
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
      have hjh := Nat.mul_le_mul_right h hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hv : (∑ k ∈ Finset.Icc 1 (n/2), Real.sin (2*(h : ℝ)^2*t)^2) ≤
      ∑ k ∈ Finset.Icc 1 (n/2), 6 * (Real.sin ((k : ℝ)^2*t)^2 +
        Real.sin (((k + 1*h : ℕ) : ℝ)^2*t)^2 +
        Real.sin (((k + 2*h : ℕ) : ℝ)^2*t)^2) := by
    apply Finset.sum_le_sum
    intro k _
    have he : (k : ℝ)^2*t + ((↑(k + 2*h) : ℝ)^2*t) -
        2*((↑(k + 1*h) : ℝ)^2*t) = 2*(h : ℝ)^2*t := by push_cast; ring
    rw [← he]
    exact sin_second_difference _ _ _
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hv
  rw [← Finset.mul_sum] at hv
  simp only [Finset.sum_add_distrib] at hv
  have h₀ := hs 0 (by decide)
  simp only [zero_mul, add_zero] at h₀
  linarith only [hv, h₀, hs 1 (by decide), hs 2 (by decide)]

/-- Find a step where the phase first crosses a fixed threshold. Consecutive positive squares grow by a factor of at most four. -/
lemma select_frequency (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ Real.pi/4) (m : ℕ)
    (hm : (1/1024 : ℝ) ≤ 2*(m : ℝ)^2*d) :
    ∃ h : ℕ, h ≤ m ∧ (1/1024 : ℝ) ≤ 2*(h : ℝ)^2*d ∧
      2*(h : ℝ)^2*d ≤ Real.pi/2 := by
  induction m with
  | zero => norm_num at hm
  | succ m ih =>
    by_cases hp : (1/1024 : ℝ) ≤ 2*(m : ℝ)^2*d
    · obtain ⟨h, h₁, h₂, h₃⟩ := ih hp
      exact ⟨h, by omega, h₂, h₃⟩
    · refine ⟨m+1, le_rfl, hm, ?_⟩
      cases m with
      | zero => norm_num; linarith
      | succ m =>
        push_cast at hp ⊢
        have hsq : ((m : ℝ) + 1 + 1)^2 ≤ 4*((m : ℝ)+1)^2 := by
          nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]
        have := mul_le_mul_of_nonneg_right hsq hd
        linarith [Real.pi_gt_three]

lemma odd_near_endpoint (t d : ℝ) (h : t = Real.pi/2-d) (j : ℕ)
    (hd : 0 ≤ d) (hd' : ((2*j+1 : ℕ) : ℝ)^2*d ≤ 1) :
    1/4 ≤ Real.sin (((2*j+1 : ℕ) : ℝ)^2*t)^2 := by
  let z : ℝ := ((2*j+1 : ℕ) : ℝ)^2*d
  have hz : 0 ≤ z := by dsimp [z]; positivity
  change z ≤ 1 at hd'
  have he : ((2*j+1 : ℕ) : ℝ)^2*t =
      (Real.pi/2-z) + ((2*j*j+2*j : ℕ) : ℝ)*Real.pi := by
    rw [h]
    dsimp [z]
    push_cast
    ring
  rw [he, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub, mul_pow, ← pow_mul,
    mul_comm (2*j*j+2*j) 2, pow_mul]
  norm_num
  have hc : (1/2 : ℝ) ≤ Real.cos z := by
    have hzsq := pow_le_pow_left₀ hz hd' 2
    rw [one_pow] at hzsq
    linarith [Real.one_sub_sq_div_two_le_cos (x := z)]
  nlinarith [sq_nonneg (Real.cos z - 1/2)]

/-- Away from zero, a quadratic difference supplies a uniform bound unless the phase is close to π/2. Odd indices supply the bound near π/2. -/
lemma minor_energy_nonneg (n : ℕ) (hn : 8 ≤ n) (t : ℝ) (ht₀ : 0 ≤ t)
    (htπ : t ≤ Real.pi/2) (ht : 1 < t*(n : ℝ)^2) :
    (n : ℝ)/400000000 ≤ energy n t := by
  let d := min t (Real.pi/2-t)
  have hd : 0 ≤ d := le_min ht₀ (by linarith)
  have hd' : d ≤ Real.pi/4 := by
    dsimp [d]
    by_cases h : t ≤ Real.pi/2-t
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right (le_of_not_ge h)]; linarith
  by_cases hm : (1/1024 : ℝ) ≤ 2*((n/4 : ℕ) : ℝ)^2*d
  · obtain ⟨h, hh, h₁, h₂⟩ := select_frequency d hd hd' (n/4) hm
    have ha : Real.sin (2*(h : ℝ)^2*t)^2 = Real.sin (2*(h : ℝ)^2*d)^2 := by
      dsimp only [d]
      by_cases he : t ≤ Real.pi/2-t
      · rw [min_eq_left he]
      · rw [min_eq_right (le_of_not_ge he)]
        have heq : 2*(h : ℝ)^2*t =
            ((h^2 : ℕ) : ℝ)*Real.pi - 2*(h : ℝ)^2*(Real.pi/2-t) := by
          push_cast
          ring
        rw [heq, Real.sin_nat_mul_pi_sub, neg_sq, mul_pow, ← pow_mul,
          mul_comm (h^2) 2, pow_mul]
        norm_num
    have hl : (1 / 4194304 : ℝ) ≤ Real.sin (2*(h : ℝ)^2*t)^2 := by
      rw [ha]
      have hpos : 0 ≤ 2*(h : ℝ)^2*d := by positivity
      have hh' := sin_sq_lower (by rwa [abs_of_nonneg hpos])
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/1024) h₁ 2
      norm_num at hsq
      linarith
    have hc : (n : ℝ) ≤ 4 * ((n/2 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 4*(n/2) by omega)
    have hb := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (n/2))
    linarith only [hc, hb, second_difference_energy n h hh t]
  · have hnq : (n : ℝ) ≤ 8*((n/4 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 8*(n/4) by omega)
    have hs : (n : ℝ)^2 ≤ 64*((n/4 : ℕ) : ℝ)^2 := by
      simpa only [mul_pow, show (8 : ℝ)^2 = 64 by norm_num] using
        pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) hnq 2
    have hdn : d*(n : ℝ)^2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hs hd
      push Not at hm
      nlinarith only [this, hm]
    have hnear : t = Real.pi/2-d := by
      by_cases he : t ≤ Real.pi/2-t
      · have : d = t := min_eq_left he
        rw [this] at hdn
        linarith
      · have : d = Real.pi/2-t := min_eq_right (le_of_not_ge he)
        rw [this]; ring
    have hj (k : ℕ) (hk : k ∈ Finset.Icc 1 (n/4)) : 2*k+1 ≤ n := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    have low : (∑ k ∈ Finset.Icc 1 (n/4), (1/4 : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 (n/4), Real.sin (((2*k+1 : ℕ) : ℝ)^2*t)^2 := by
      apply Finset.sum_le_sum
      intro k hk
      apply odd_near_endpoint t d hnear k hd
      have hh : ((2*k+1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj k hk
      have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (2*k+1)) hh 2
      exact (mul_le_mul_of_nonneg_right hs hd).trans (by simpa [mul_comm] using hdn)
    have high := sum_energy_le n (n/4) (fun k => 2*k+1)
      (by intro a b he; change 2*a+1 = 2*b+1 at he; omega)
      (fun k hk => Finset.mem_Icc.mpr ⟨by omega, hj k hk⟩) t
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at low
    linarith only [low, high, hnq]

lemma minor_energy (n : ℕ) (hn : 8 ≤ n) (t : ℝ)
    (htπ : |t| ≤ Real.pi/2) (ht : 1 < |t| *(n : ℝ)^2) :
    (n : ℝ)/400000000 ≤ energy n t := by
  rw [← energy_abs]
  exact minor_energy_nonneg n hn |t| (abs_nonneg _) htπ ht

lemma kernel_le_exp (n : ℕ) (t : ℝ) : kernel n t ≤ Real.exp (-energy n t) := by
  unfold kernel energy
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
  intro k _
  have h := Real.add_one_le_exp (-(Real.sin ((k : ℝ)^2*t)^2))
  linarith only [h, Real.sin_sq_add_cos_sq ((k : ℝ)^2*t)]

lemma major_energy (n : ℕ) (x : ℝ)
    (hx : |x / scale n| * (n : ℝ)^2 ≤ 1) :
    moment n * x^2 / 4 ≤ energy n (x / scale n) := by
  have he (k : ℕ) : ((k : ℝ)^2 * (x / scale n))^2 / 4 =
      (x^2 / (n : ℝ)^5 / 4) * (k : ℝ)^4 := by
    rw [mul_pow, div_pow, scale_sq]
    ring
  have hs : (∑ k ∈ Finset.Icc 1 n, ((k : ℝ)^2 * (x / scale n))^2 / 4) =
      moment n * x^2 / 4 := by
    simp_rw [he]
    rw [← Finset.mul_sum]
    unfold moment
    ring
  rw [← hs]
  apply Finset.sum_le_sum
  intro k hk
  apply sin_sq_lower
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  have hn := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hk' 2
  calc
    |(k : ℝ)^2 * (x / scale n)| = |x / scale n| * (k : ℝ)^2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (k : ℝ)), mul_comm]
    _ ≤ |x / scale n| * (n : ℝ)^2 := mul_le_mul_of_nonneg_left hn (abs_nonneg _)
    _ ≤ 1 := hx
    _ ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]

noncomputable def rescaled (n : ℕ) (x : ℝ) : ℝ :=
  (Ioc (-(Real.pi/2) * scale n) ((Real.pi/2) * scale n)).indicator
    (fun y => kernel n (y / scale n)) x

lemma rescaled_measurable (n : ℕ) : Measurable (rescaled n) := by
  unfold rescaled
  have hc : Continuous (fun y => kernel n (y / scale n)) :=
    (kernel_cont n).comp (continuous_id.div_const _)
  exact hc.measurable.indicator measurableSet_Ioc

lemma rescaled_limit (x : ℝ) :
    Tendsto (fun n => rescaled n x) atTop (𝓝 (Real.exp (-(1/5) * x^2))) := by
  have hs : Tendsto scale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5/2)).comp tendsto_natCast_atTop_atTop
  have hx : ∀ᶠ n in atTop, |x| + 1 ≤ scale n :=
    hs.eventually (eventually_ge_atTop _)
  apply (kernel_limit x).congr'
  filter_upwards [hx] with n hn
  symm
  unfold rescaled
  apply Set.indicator_of_mem
  have hp : (0 : ℝ) < scale n := by linarith [abs_nonneg x]
  have hb : scale n ≤ (Real.pi/2) * scale n := by
    have hπ : (1 : ℝ) ≤ Real.pi/2 := by linarith [Real.pi_gt_three]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ hp.le
  exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

lemma rescaled_integral (n : ℕ) (hn : 0 < n) :
    (∫ x, rescaled n x) =
      scale n * (∫ t in -(Real.pi/2)..(Real.pi/2), kernel n t) := by
  have hp := scale_pos hn
  have hab : -(Real.pi/2) * scale n ≤ (Real.pi/2) * scale n := by
    gcongr
    linarith [Real.pi_pos]
  unfold rescaled
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_div (kernel n) hp.ne', smul_eq_mul,
    mul_div_cancel_right₀ _ hp.ne', mul_div_cancel_right₀ _ hp.ne']

/-- A Gaussian dominates near zero. On the rest of the rescaled interval, exponential decay gives an integrable inverse-quadratic bound. -/
lemma rescaled_integral_limit :
    Tendsto (fun n => ∫ x, rescaled n x) atTop (𝓝 (Real.sqrt (Real.pi / (1/5)))) := by
  rw [← integral_gaussian (1/5)]
  let bound (x : ℝ) := Real.exp (-(1/40) * x^2) + 5 * (1 + x^2)⁻¹
  apply tendsto_integral_filter_of_dominated_convergence (μ := volume) bound
  · exact Eventually.of_forall (fun n => (rescaled_measurable n).aestronglyMeasurable)
  · have hm : ∀ᶠ n in atTop, (1/10 : ℝ) ≤ moment n :=
      (moment_limit.eventually (Ioi_mem_nhds (by norm_num : (1/10 : ℝ) < 1/5))).mono
        (fun _ h => le_of_lt h)
    have hdecay : Tendsto (fun n : ℕ => (n : ℝ)^5 *
        Real.exp (-(1/400000000) * (n : ℝ))) atTop (𝓝 0) := by
      have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 (1/400000000)
        (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [Function.comp_def, ← Real.rpow_natCast, Nat.cast_ofNat] using h
    have hd : ∀ᶠ n : ℕ in atTop,
        (n : ℝ)^5 * Real.exp (-(1/400000000) * (n : ℝ)) ≤ 1 :=
      (hdecay.eventually (Iio_mem_nhds zero_lt_one)).mono (fun _ h => le_of_lt h)
    filter_upwards [eventually_ge_atTop (8 : ℕ), hm, hd] with n hn hm hd
    apply ae_of_all
    intro x
    unfold rescaled
    by_cases hx : x ∈ Ioc (-(Real.pi/2) * scale n) ((Real.pi/2) * scale n)
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg]
      swap
      · exact Finset.prod_nonneg (fun _ _ => sq_nonneg _)
      have hn' : 0 < n := by omega
      have hp := scale_pos hn'
      have hr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have ht : |x / scale n| ≤ Real.pi/2 := by
        rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
        exact ⟨by linarith [hx.1], hx.2⟩
      by_cases hsmall : |x / scale n| * (n : ℝ)^2 ≤ 1
      · have hmajor := major_energy n x hsmall
        have hmx := mul_le_mul_of_nonneg_right hm (sq_nonneg x)
        calc
          _ ≤ Real.exp (-energy n (x / scale n)) := kernel_le_exp _ _
          _ ≤ Real.exp (-(1/40) * x^2) := Real.exp_le_exp.mpr (by linarith only [hmajor, hmx])
          _ ≤ bound x := by
            dsimp [bound]
            exact le_add_of_nonneg_right (by positivity)
      · have hminor := minor_energy n hn (x / scale n) ht (lt_of_not_ge hsmall)
        have hx' : |x| ≤ (Real.pi/2) * scale n := by
          rwa [abs_div, abs_of_pos hp, div_le_iff₀ hp] at ht
        have hπ : (Real.pi/2)^2 ≤ 4 := by
          have hπ' : Real.pi/2 ≤ 2 := by linarith [Real.pi_lt_four]
          have h := pow_le_pow_left₀ (by positivity : 0 ≤ Real.pi/2) hπ' 2
          norm_num at h ⊢
          exact h
        have hxs := pow_le_pow_left₀ (abs_nonneg x) hx' 2
        rw [sq_abs, mul_pow, scale_sq] at hxs
        have hnr : (0 : ℝ) < n := by exact_mod_cast hn'
        have hn5 : (1 : ℝ) ≤ (n : ℝ)^5 := one_le_pow₀ hr
        have hm' : 1+x^2 ≤ 5*(n : ℝ)^5 := by
          have h := mul_le_mul_of_nonneg_right hπ (by positivity : 0 ≤ (n : ℝ)^5)
          linarith only [hxs, hn5, h]
        calc
          _ ≤ Real.exp (-energy n (x / scale n)) := kernel_le_exp _ _
          _ ≤ Real.exp (-(1/400000000) * (n : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith only [hminor])
          _ ≤ 1 / (n : ℝ)^5 :=
            (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hd)
          _ ≤ 5 / (1+x^2) :=
            (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa only [one_mul] using hm')
          _ ≤ bound x := by
            dsimp [bound]
            rw [div_eq_mul_inv]
            exact le_add_of_nonneg_left (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem hx, norm_zero]
      dsimp [bound]
      positivity
  · exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/40)).add
      (integrable_inv_one_add_sq.const_mul 5)
  · exact ae_of_all _ rescaled_limit

lemma gaussian_value : Real.sqrt (Real.pi / (1/5)) = Real.sqrt 5 * Real.sqrt Real.pi := by
  rw [show Real.pi / (1/5) = 5 * Real.pi by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]

lemma ratio_eq (n : ℕ) (hn : 0 < n) :
    (OMA.S_oeis_a350495.a n : ℝ) /
        (Real.sqrt 5 * (4 : ℝ)^n / (Real.sqrt Real.pi * scale n)) =
      (∫ x, rescaled n x) / (Real.sqrt 5 * Real.sqrt Real.pi) := by
  have hs := (scale_pos hn).ne'
  have hπ := Real.pi_pos.ne'
  have hp := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have h4 : (4 : ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [coefficient_integral, rescaled_integral n hn]
  field_simp [hs, hπ, hp, h5, h4]
  linear_combination
    (∫ t in -(Real.pi/2)..(Real.pi/2), kernel n t) *
      (Real.sq_sqrt Real.pi_pos.le)

end Proof_S_oeis_a350495

open Filter Asymptotics
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a350495.main := by
  open Proof_S_oeis_a350495 in
  apply isEquivalent_of_tendsto_one
  have h := rescaled_integral_limit
  rw [gaussian_value] at h
  have hne : Real.sqrt 5 * Real.sqrt Real.pi ≠ 0 := by positivity
  have ht := h.div_const (Real.sqrt 5 * Real.sqrt Real.pi)
  rw [div_self hne] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (ratio_eq n hn).symm
