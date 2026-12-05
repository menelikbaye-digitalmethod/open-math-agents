import OMAStatements.S_mo_434077

open Complex Filter Set MeasureTheory
open scoped Topology
open OMA.S_mo_434077

/-- Coefficients of the even or odd Kummer odeSolution after substituting i*alpha*x^2/2. -/
private noncomputable def coefficient (α : ℝ) (u v : ℂ) : ℕ → ℂ
  | 0 => u
  | 1 => v
  | n+2 => ((I*(α:ℂ)*n - 1/4) / (((n:ℂ)+1)*(n+2))) * coefficient α u v n

private noncomputable def kummerEven (α x : ℝ) : ℂ := ∑' n, coefficient α 1 0 n * (x:ℂ)^n
private noncomputable def kummerOdd (α x : ℝ) : ℂ := ∑' n, coefficient α 0 1 n * (x:ℂ)^n

private theorem coeff_norm_step (α : ℝ) (u v : ℂ) (n : ℕ) :
    ‖coefficient α u v (n+2)‖ ≤ ‖coefficient α u v n‖ * ((|α|+1/4)/((n:ℝ)+2)) := by
  have hnum : ‖I*(α:ℂ)*(n:ℂ)-1/4‖ ≤ (|α|+1/4)*((n:ℝ)+1) := by
    calc
      _ ≤ ‖I*(α:ℂ)*(n:ℂ)‖ + ‖(1/4:ℂ)‖ := norm_sub_le _ _
      _ = |α| *(n:ℝ)+1/4 := by simp
      _ ≤ _ := by nlinarith [abs_nonneg α, Nat.cast_nonneg (α:=ℝ) n]
  rw [coefficient, norm_mul, norm_div, norm_mul]
  have h1 : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by exact_mod_cast (Complex.norm_natCast (n+1))
  have h2 : ‖(n:ℂ)+2‖ = (n:ℝ)+2 := by exact_mod_cast (Complex.norm_natCast (n+2))
  rw [h1,h2]
  calc
    _ ≤ (((|α|+1/4)*((n:ℝ)+1))/(((n:ℝ)+1)*((n:ℝ)+2))) * ‖coefficient α u v n‖ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum (by positivity)) (norm_nonneg _)
    _ = _ := by field_simp

private theorem coeff_summable (α : ℝ) (u v : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun n => ‖coefficient α u v n‖ * R^n) := by
  let w := fun n => ‖coefficient α u v n‖ * R^n
  let K := (|α|+1/4)*R^2
  have hw (n : ℕ) : 0 ≤ w n := mul_nonneg (norm_nonneg _) (pow_nonneg hR n)
  have hstep (n : ℕ) : w (n+2) ≤ (K/((n:ℝ)+2)) * w n := by
    dsimp [w,K]
    calc
      _ ≤ (‖coefficient α u v n‖ * ((|α|+1/4)/((n:ℝ)+2))) * R^(n+2) :=
        mul_le_mul_of_nonneg_right (coeff_norm_step α u v n) (pow_nonneg hR _)
      _ = _ := by rw [pow_add]; ring
  have hpar (j : ℕ) : Summable (fun k => w (2*k+j)) := by
    apply summable_of_ratio_norm_eventually_le (r := (1/2:ℝ)) (by norm_num)
    obtain ⟨M, hM⟩ := exists_nat_gt (2*K)
    apply eventually_atTop.2
    refine ⟨M, fun k hk => ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (hw _)]
    rw [show 2*(k+1)+j = 2*k+j+2 by omega]
    apply (hstep (2*k+j)).trans
    apply mul_le_mul_of_nonneg_right _ (hw _)
    apply (div_le_iff₀ (show 0 < (↑(2*k+j):ℝ)+2 by positivity)).2
    have hk' : (M : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) k, Nat.cast_nonneg (α:=ℝ) j]
  exact Summable.even_add_odd (by simpa using hpar 0) (hpar 1)

private def shifted (c : ℕ → ℂ) (n : ℕ) := c (n+1) * (n+1:ℂ)
private noncomputable def powerSum (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n, c n * z^n

private theorem nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    simp only [Nat.cast_succ, pow_succ]
    linarith

private theorem shift_summable {c : ℕ → ℂ}
    (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun n => ‖c n‖*R^n)) :
    ∀ R : ℝ, 0 ≤ R → Summable (fun n => ‖shifted c n‖*R^n) := by
  intro R hR
  let B := max R 1
  have hB : 0 ≤ B := hR.trans (le_max_left _ _)
  have h2B : 0 ≤ 2*B := by positivity
  have hs := (summable_nat_add_iff 1).2 (hc (2*B) h2B)
  apply hs.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hR _))
  intro n
  rw [shifted, norm_mul, show ‖(n+1:ℂ)‖ = (n:ℝ)+1 by exact_mod_cast Complex.norm_natCast (n+1)]
  have hnat : (n:ℝ)+1 ≤ 2^(n+1) := by simpa using nat_le_two_pow (n+1)
  have hpow : R^n ≤ B^(n+1) := by
    calc
      _ ≤ B^n := pow_le_pow_left₀ hR (le_max_left _ _) _
      _ = B^n*1 := by ring
      _ ≤ B^(n+1) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg hB _)
  rw [mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hnat hpow (pow_nonneg hR _) (by positivity)) (norm_nonneg _)

private theorem sum_summable {c : ℕ → ℂ}
    (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun n => ‖c n‖*R^n)) (z : ℂ) :
    Summable (fun n => c n*z^n) := by
  apply (hc ‖z‖ (norm_nonneg _)).of_norm_bounded
  intro n
  rw [norm_mul, norm_pow]

private theorem sum_zero (c : ℕ → ℂ) : powerSum c 0 = c 0 := by
  unfold powerSum
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp

private theorem deriv_powerSum {c : ℕ → ℂ} (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun n => ‖c n‖*R^n))
    (z : ℂ) : HasDerivAt (powerSum c) (powerSum (shifted c) z) z := by
  let R := ‖z‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg z]
  have hsum : Summable (fun n => ‖c n‖*(2*R)^n) := hc _ (by positivity)
  have hbound : ∀ n w, w ∈ Metric.ball (0:ℂ) R → ‖c n * (n:ℂ) * w^(n-1)‖ ≤ ‖c n‖*(2*R)^n := by
    intro n w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, mul_assoc, mul_pow]
    have hpow : ‖w‖^(n-1) ≤ R^n := (pow_le_pow_left₀ (norm_nonneg _) hw.le _).trans
      (pow_le_pow_right₀ hR1 (Nat.sub_le _ _))
    exact mul_le_mul_of_nonneg_left (mul_le_mul (nat_le_two_pow n) hpow (by positivity) (by positivity)) (norm_nonneg _)
  have hf (n : ℕ) (w : ℂ) : HasDerivAt (fun z => c n*z^n) (c n*(n:ℂ)*w^(n-1)) w := by
    simpa [mul_assoc] using (hasDerivAt_pow n w).const_mul (c n)
  have hz : z ∈ Metric.ball (0:ℂ) R := by simp [Metric.mem_ball, R]
  have h0 : (0:ℂ) ∈ Metric.ball (0:ℂ) R := Metric.mem_ball_self (by dsimp [R]; positivity)
  have h := hasDerivAt_tsum_of_isPreconnected hsum Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun n y _ => hf n y) hbound h0 (sum_summable hc 0) hz
  have hs : Summable (fun n => c n*(n:ℂ)*z^(n-1)) := hsum.of_norm_bounded fun n => hbound n z hz
  have he := hs.sum_add_tsum_nat_add 1
  simp [shifted, powerSum] at he ⊢
  rw [← he] at h
  exact h


private theorem weighted_summable {c : ℕ → ℂ}
    (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun n => ‖c n‖*R^n)) (z : ℂ) :
    Summable (fun n : ℕ => (n:ℂ)*c n*z^n) := by
  have hz : 0 ≤ ‖z‖ := norm_nonneg _
  apply (hc (2*‖z‖) (by positivity)).of_norm_bounded
  intro n
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, mul_pow]
  calc
    _ = ‖c n‖ * ((n:ℝ)*‖z‖^n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (nat_le_two_pow n) (pow_nonneg hz _)) (norm_nonneg _)

private theorem weighted_sum {c : ℕ → ℂ} (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun n => ‖c n‖*R^n)) (z : ℂ) :
    (∑' n : ℕ, (n:ℂ)*c n*z^n) = z * powerSum (shifted c) z := by
  have hs := (weighted_summable hc z).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add] at hs
  rw [← hs, powerSum, ← tsum_mul_left]
  congr 1
  funext n
  simp only [shifted, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private theorem shifted_twice (α : ℝ) (u v : ℂ) (n : ℕ) :
    shifted (shifted (coefficient α u v)) n = (I*(α:ℂ)*n - 1/4) * coefficient α u v n := by
  simp only [shifted, coefficient, Nat.cast_add, Nat.cast_one]
  have h1 : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have h2 : (n:ℂ)+2 ≠ 0 := by exact_mod_cast ((show n+2 ≠ 0 by omega))
  field_simp
  ring

private theorem equation (α : ℝ) (u v z : ℂ) :
    powerSum (shifted (shifted (coefficient α u v))) z =
      I*(α:ℂ)*z*powerSum (shifted (coefficient α u v)) z - powerSum (coefficient α u v) z/4 := by
  let c := coefficient α u v
  have hc : ∀ R : ℝ, 0 ≤ R → Summable (fun n => ‖c n‖*R^n) := fun _ hR => coeff_summable α u v hR
  have hin (n : ℕ) : shifted (shifted c) n * z^n =
      (I*(α:ℂ))*((n:ℂ)*c n*z^n) - (1/4)*(c n*z^n) := by
    rw [shifted_twice α u v n]
    ring
  change powerSum (shifted (shifted c)) z = _
  rw [powerSum]
  simp_rw [hin]
  rw [Summable.tsum_sub ((weighted_summable hc z).mul_left _) ((sum_summable hc z).mul_left _),
    tsum_mul_left, tsum_mul_left, weighted_sum hc]
  change I*(α:ℂ)*(z*powerSum (shifted c) z) - 1/4*powerSum c z =
    I*(α:ℂ)*z*powerSum (shifted c) z - powerSum c z/4
  ring

private noncomputable def odeSolution (α : ℝ) (u v : ℂ) (x : ℝ) : ℂ :=
  powerSum (coefficient α u v) x
private noncomputable def prime (α : ℝ) (u v : ℂ) (x : ℝ) : ℂ :=
  powerSum (shifted (coefficient α u v)) x

private theorem dsolution (α x : ℝ) (u v : ℂ) : HasDerivAt (odeSolution α u v) (prime α u v x) x := by
  exact (deriv_powerSum (fun _ hR => coeff_summable α u v hR) (x:ℂ)).comp_ofReal

private theorem dprime (α x : ℝ) (u v : ℂ) :
    HasDerivAt (prime α u v) (I*(α:ℂ)*(x:ℂ)*prime α u v x - odeSolution α u v x/4) x := by
  have h := (deriv_powerSum (shift_summable fun _ hR => coeff_summable α u v hR) (x:ℂ)).comp_ofReal
  rw [equation α u v] at h
  exact h

private theorem solution_zero (α : ℝ) (u v : ℂ) : odeSolution α u v 0 = u := by
  simp [odeSolution, sum_zero, coefficient]

private theorem prime_zero (α : ℝ) (u v : ℂ) : prime α u v 0 = v := by
  simp [prime, sum_zero, shifted, coefficient]


private noncomputable def phase (α x : ℝ) : ℂ := I*(α:ℂ)*(x:ℂ)^2/2

private theorem dphase (α x : ℝ) : HasDerivAt (phase α) (I*(α:ℂ)*(x:ℂ)) x := by
  convert (((hasDerivAt_pow 2 (x:ℂ)).const_mul (I*(α:ℂ)/2)).comp_ofReal) using 1
  · ext y
    unfold phase
    ring
  · simp
    ring

private noncomputable def wronskian (α x : ℝ) : ℂ :=
  odeSolution α 1 0 x * prime α 0 1 x - prime α 1 0 x * odeSolution α 0 1 x

private theorem dwronskian (α x : ℝ) :
    HasDerivAt (wronskian α) (I*(α:ℂ)*(x:ℂ)*wronskian α x) x := by
  have h := ((dsolution α x 1 0).mul (dprime α x 0 1)).sub
    ((dprime α x 1 0).mul (dsolution α x 0 1))
  have he : prime α 1 0 x * prime α 0 1 x + odeSolution α 1 0 x *
      (I*(α:ℂ)*(x:ℂ)*prime α 0 1 x - odeSolution α 0 1 x/4) -
      ((I*(α:ℂ)*(x:ℂ)*prime α 1 0 x - odeSolution α 1 0 x/4) * odeSolution α 0 1 x +
        prime α 1 0 x * prime α 0 1 x) = I*(α:ℂ)*(x:ℂ)*wronskian α x := by
    unfold wronskian
    ring
  rw [he] at h
  exact h

private theorem wronskian_eq (α s : ℝ) : wronskian α s = exp (phase α s) := by
  let W := fun x => exp (-phase α x) * wronskian α x
  have dW (x : ℝ) : HasDerivAt W 0 x := by
    have h := (dphase α x).neg.cexp.mul (dwronskian α x)
    have he : Complex.exp (-phase α x) * -(I*(α:ℂ)*(x:ℂ)) * wronskian α x +
        Complex.exp (-phase α x) * (I*(α:ℂ)*(x:ℂ)*wronskian α x) = 0 := by ring
    change HasDerivAt W (Complex.exp (-phase α x) * -(I*(α:ℂ)*(x:ℂ)) * wronskian α x +
      Complex.exp (-phase α x) * (I*(α:ℂ)*(x:ℂ)*wronskian α x)) x at h
    rwa [he] at h
  have he := is_const_of_deriv_eq_zero (fun x => (dW x).differentiableAt) (fun x => (dW x).deriv) s 0
  have h0 : W 0 = 1 := by simp [W, phase, wronskian, solution_zero, prime_zero]
  rw [h0] at he
  calc
    wronskian α s = exp (phase α s) * W s := by
      dsimp [W]
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = _ := by rw [he, mul_one]

private noncomputable def flux (α x : ℝ) : ℝ :=
  let U := odeSolution α 1 0 x
  let V := prime α 1 0 x
  U.re * V.im - U.im * V.re - (α/2)*x*(U.re^2+U.im^2)

private noncomputable def density (α x : ℝ) : ℝ :=
  (odeSolution α 1 0 x).re^2 + (odeSolution α 1 0 x).im^2

private theorem dflux (α x : ℝ) : HasDerivAt (flux α) (-(α/2)*density α x) x := by
  let U := odeSolution α 1 0 x
  let V := prime α 1 0 x
  have h1r : HasDerivAt (fun y => (odeSolution α 1 0 y).re) V.re x :=
    reCLM.hasFDerivAt.comp_hasDerivAt x (dsolution α x 1 0)
  have h1i : HasDerivAt (fun y => (odeSolution α 1 0 y).im) V.im x :=
    imCLM.hasFDerivAt.comp_hasDerivAt x (dsolution α x 1 0)
  have h2r : HasDerivAt (fun y => (prime α 1 0 y).re) (-α*x*V.im-U.re/4) x := by
    have h := reCLM.hasFDerivAt.comp_hasDerivAt x (dprime α x 1 0)
    change HasDerivAt (fun y => (prime α 1 0 y).re) (I*(α:ℂ)*(x:ℂ)*V - U/4).re x at h
    have he : (I*(α:ℂ)*(x:ℂ)*V - U/4).re = -α*x*V.im-U.re/4 := by
      rw [sub_re, show (4:ℂ) = ((4:ℝ):ℂ) by norm_num, div_ofReal_re]
      simp [mul_re, mul_im]
    rwa [he] at h
  have h2i : HasDerivAt (fun y => (prime α 1 0 y).im) (α*x*V.re-U.im/4) x := by
    have h := imCLM.hasFDerivAt.comp_hasDerivAt x (dprime α x 1 0)
    change HasDerivAt (fun y => (prime α 1 0 y).im) (I*(α:ℂ)*(x:ℂ)*V - U/4).im x at h
    have he : (I*(α:ℂ)*(x:ℂ)*V - U/4).im = α*x*V.re-U.im/4 := by
      rw [sub_im, show (4:ℂ) = ((4:ℝ):ℂ) by norm_num, div_ofReal_im]
      simp [mul_re, mul_im]
    rwa [he] at h
  have hl : HasDerivAt (fun y : ℝ => (α/2)*y) (α/2) x := by
    simpa using (hasDerivAt_id x).const_mul (α/2)
  let F' : ℝ := (V.re * V.im + U.re * (α*x*V.re-U.im/4)) -
    (V.im * V.re + U.im * (-α*x*V.im-U.re/4)) -
    ((α/2)*(U.re^2+U.im^2) + (α/2)*x*((2:ℕ)*U.re^(2-1)*V.re+(2:ℕ)*U.im^(2-1)*V.im))
  have h : HasDerivAt (flux α) F' x :=
    ((h1r.mul h2i).sub (h1i.mul h2r)).sub (hl.mul ((h1r.pow 2).add (h1i.pow 2)))
  have he : F' = -(α/2)*density α x := by
    simp only [F', density, show 2-1=1 by decide, pow_one, Nat.cast_ofNat]
    dsimp [U]
    ring
  rwa [he] at h

private theorem zero_free (α : ℝ) (hα : 0 < α) (s : ℝ) (hs : 0 ≤ s) : odeSolution α 1 0 s ≠ 0 := by
  obtain rfl | hs := hs.eq_or_lt
  · simp [solution_zero]
  intro hz
  have hU : Continuous (odeSolution α 1 0) := continuous_iff_continuousAt.2 (fun x => (dsolution α x 1 0).continuousAt)
  have hρ : Continuous (density α) := by
    unfold density
    exact (continuous_re.comp hU).pow 2 |>.add ((continuous_im.comp hU).pow 2)
  have hI := intervalIntegral.integral_pos hs hρ.continuousOn
    (fun x _ => by exact add_nonneg (sq_nonneg _) (sq_nonneg _))
    ⟨0, ⟨le_rfl, hs.le⟩, by norm_num [density, solution_zero]⟩
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dflux α x)
    ((hρ.const_mul (-(α/2))).intervalIntegrable 0 s)
  rw [intervalIntegral.integral_const_mul] at hft
  have h0 : flux α 0 = 0 := by simp [flux, solution_zero, prime_zero]
  have hS : flux α s = 0 := by simp [flux, hz]
  rw [hS, h0, sub_zero] at hft
  exact (mul_ne_zero (by linarith : -(α/2) ≠ 0) hI.ne') hft


private theorem ratio_formula (α s : ℝ) (hα : 0 < α) (hs : 0 ≤ s) :
    let g := fun x : ℝ => exp (I*(α:ℂ)*(x:ℂ)^2/2) / (kummerEven α x)^2
    (∀ x ∈ Icc 0 s, kummerEven α x ≠ 0) ∧ IntervalIntegrable g volume 0 s ∧
      kummerOdd α s / (2 * kummerEven α s) = (1/2:ℂ) * ∫ x in (0:ℝ)..s, g x := by
  let E := odeSolution α 1 0
  let O := odeSolution α 0 1
  let g := fun x => exp (phase α x) / (E x)^2
  have hE (x : ℝ) (hx : x ∈ Icc 0 s) : E x ≠ 0 := zero_free α hα x hx.1
  have hEc : Continuous E := continuous_iff_continuousAt.2 (fun x => (dsolution α x 1 0).continuousAt)
  have hphase : Continuous (phase α) := continuous_iff_continuousAt.2 (fun x => (dphase α x).continuousAt)
  have hg : IntervalIntegrable g volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs]
    exact (continuous_exp.comp hphase).continuousOn.div (hEc.continuousOn.pow 2)
      (fun x hx => pow_ne_zero 2 (hE x hx))
  have hQ (x : ℝ) (hx : x ∈ uIcc 0 s) : HasDerivAt (fun y => O y / E y) (g x) x := by
    rw [uIcc_of_le hs] at hx
    have h := (dsolution α x 0 1).div (dsolution α x 1 0) (hE x hx)
    have he : (prime α 0 1 x * E x - O x * prime α 1 0 x) / E x^2 = g x := by
      dsimp [g]
      rw [← wronskian_eq]
      unfold wronskian
      dsimp [E, O]
      congr 1
      ring
    change HasDerivAt (fun y => O y / E y) ((prime α 0 1 x * E x - O x * prime α 1 0 x) / E x^2) x at h
    rwa [he] at h
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hQ hg
  have hO0 : O 0 = 0 := solution_zero α 0 1
  rw [hO0, zero_div, sub_zero] at he
  change (∀ x ∈ Icc 0 s, E x ≠ 0) ∧ IntervalIntegrable g volume 0 s ∧
    O s / (2 * E s) = (1/2:ℂ) * ∫ x in (0:ℝ)..s, g x
  refine ⟨hE, hg, ?_⟩
  rw [he]
  field_simp [hE s ⟨hs, le_rfl⟩]


private theorem factor (α x : ℝ) (ha : α ≠ 0) (k e : ℕ) (he : e = 0 ∨ e = 1) :
    let n := 2*k+e
    ((I*(α:ℂ)*n - 1/4) / (((n:ℂ)+1)*(n+2))) * (x:ℂ)^2 =
      ((I/(8*(α:ℂ))+(e:ℂ)/2+k) * phase α x) / ((1/2+(e:ℂ)+k)*((k:ℂ)+1)) := by
  have haC : (α:ℂ) ≠ 0 := by exact_mod_cast ha
  have hn : (I/(8*(α:ℂ))+(e:ℂ)/2+k) * (I*(α:ℂ)/2) =
      (I*(α:ℂ)*((2*k+e:ℕ):ℂ)-1/4)/4 := by
    calc
      _ = Complex.I^2/(16:ℂ) + (I*(α:ℂ))*(2*(k:ℂ)+(e:ℂ))/4 := by field_simp [haC]; ring
      _ = _ := by rw [Complex.I_sq]; push_cast; ring
  have hd : (((2*k+e:ℕ):ℂ)+1)*(((2*k+e:ℕ):ℂ)+2) =
      4*((1/2+(e:ℂ)+k)*((k:ℂ)+1)) := by
    rcases he with rfl | rfl <;> push_cast <;> ring
  have hD : ((1/2+(e:ℂ)+k)*((k:ℂ)+1)) ≠ 0 := by
    have h : 0 < (1/2+(e:ℝ)+k)*((k:ℝ)+1) := by positivity
    have hh : (((1/2+(e:ℝ)+k)*((k:ℝ)+1):ℝ):ℂ) = ((1/2+(e:ℂ)+k)*((k:ℂ)+1)) := by push_cast; norm_num
    rw [← hh]
    exact_mod_cast h.ne'
  dsimp only
  rw [hd, show phase α x = (I*(α:ℂ)/2)*(x:ℂ)^2 by unfold phase; ring]
  rw [← mul_assoc (I/(8*(α:ℂ))+(e:ℂ)/2+k) (I*(α:ℂ)/2) ((x:ℂ)^2), hn]
  field_simp [hD]

private theorem parity_value (α x : ℝ) (ha : α ≠ 0) (u v : ℂ) (e : ℕ) (he : e = 0 ∨ e = 1)
    (k : ℕ) :
    coefficient α u v (2*k+e)*(x:ℂ)^(2*k+e) =
      (coefficient α u v e * (x:ℂ)^e) *
        kummerTerm (I/(8*(α:ℂ))+(e:ℂ)/2) (1/2+e) (phase α x) k := by
  induction k with
  | zero => simp [kummerTerm]
  | succ k ih =>
    have heq : 2*(k+1)+e = (2*k+e)+2 := by omega
    rw [heq, coefficient, pow_add]
    calc
      _ = (coefficient α u v (2*k+e)*(x:ℂ)^(2*k+e)) *
          ((((I*(α:ℂ)*((2*k+e:ℕ):ℂ)-1/4)/(((↑(2*k+e:ℕ):ℂ)+1)*((↑(2*k+e:ℕ):ℂ)+2))))*(x:ℂ)^2) := by ring
      _ = _ := by rw [ih, factor α x ha k e he, kummerTerm, mul_assoc]

private theorem split_kummer (α x : ℝ) (hα : 0 < α) (u v : ℂ) :
    odeSolution α u v x =
      u * kummer (I/(8*(α:ℂ))) (1/2) (phase α x) +
      (v*(x:ℂ)) * kummer (I/(8*(α:ℂ))+1/2) (3/2) (phase α x) := by
  let f := fun n => coefficient α u v n * (x:ℂ)^n
  have hs : Summable f := sum_summable (fun _ hR => coeff_summable α u v hR) (x:ℂ)
  have he : Summable (fun k => f (2*k)) := hs.comp_injective (fun a b h => by omega)
  have ho : Summable (fun k => f (2*k+1)) := hs.comp_injective (fun a b h => by omega)
  change (∑' n, f n) = _
  rw [← tsum_even_add_odd he ho]
  have heven (k : ℕ) : f (2*k) = u * kummerTerm (I/(8*(α:ℂ))) (1/2) (phase α x) k := by
    simpa [f, coefficient] using parity_value α x hα.ne' u v 0 (Or.inl rfl) k
  have hodd (k : ℕ) : f (2*k+1) =
      (v*(x:ℂ)) * kummerTerm (I/(8*(α:ℂ))+1/2) (3/2) (phase α x) k := by
    have hb : (1/2:ℂ)+1 = 3/2 := by norm_num
    have h := parity_value α x hα.ne' u v 1 (Or.inr rfl) k
    simp only [Nat.cast_one, pow_one, coefficient] at h
    rw [hb] at h
    exact h
  simp_rw [heven, hodd, tsum_mul_left, kummer]

theorem OMA.solution : type_of% @OMA.S_mo_434077.main := by
  intro α s hα hs
  have hE (x : ℝ) : kummerEven α x = kummer (I/(8*(α:ℂ))) (1/2) (phase α x) := by
    change odeSolution α 1 0 x = _
    simpa using split_kummer α x hα 1 0
  have hO (x : ℝ) : kummerOdd α x = (x:ℂ)*kummer (I/(8*(α:ℂ))+1/2) (3/2) (phase α x) := by
    change odeSolution α 0 1 x = _
    simpa using split_kummer α x hα 0 1
  have h := ratio_formula α s hα hs.le
  simp_rw [hE, hO] at h
  exact h
