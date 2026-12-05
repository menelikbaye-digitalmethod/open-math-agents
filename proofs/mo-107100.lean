import OMAStatements.S_mo_107100

open MeasureTheory Set Filter Complex
open scoped SchwartzMap ContDiff Topology

namespace Mo107100

open OMA.S_mo_107100

private noncomputable def gaussian (x : ℝ) : ℝ := Real.exp (-(x ^ 2))
private noncomputable def halfGaussian (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2)
private noncomputable def rootPi : ℝ := Real.sqrt Real.pi
private noncomputable def cis (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * I)
private noncomputable def packet (a : ℝ) (x : ℂ) : ℂ :=
  Complex.exp (-((x - (a : ℂ)) ^ 2) / 2 + (a : ℂ) * x * I)

private lemma rootPi_pos : 0 < rootPi := Real.sqrt_pos.2 Real.pi_pos
private lemma rootPi_sq : rootPi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le

private lemma gaussian_pos (x : ℝ) : 0 < gaussian x := Real.exp_pos _
private lemma gaussian_int : Integrable gaussian := by
  unfold gaussian
  simpa using integrable_exp_neg_mul_sq (b := 1) (by norm_num)
private lemma halfGaussian_int : Integrable halfGaussian := by
  convert integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num) using 1
  ext x
  unfold halfGaussian
  congr 1
  ring
private lemma integral_gaussian_full : ∫ x, gaussian x = rootPi := by
  simpa [gaussian, rootPi] using integral_gaussian 1
private lemma integral_gaussian_half : ∫ x in Ioi (0 : ℝ), gaussian x = rootPi / 2 := by
  simpa [gaussian, rootPi] using integral_gaussian_Ioi 1
private lemma integral_halfGaussian_half : ∫ x in Ioi (0 : ℝ), halfGaussian x =
    Real.sqrt (2 * Real.pi) / 2 := by
  have h : halfGaussian = fun x => Real.exp (-(1 / 2 : ℝ) * x^2) := by
    funext x
    unfold halfGaussian
    congr 1
    ring
  rw [h, integral_gaussian_Ioi]
  congr 2
  ring

private lemma norm_cis (x : ℝ) : ‖cis x‖ = 1 := by simp [cis, Complex.norm_exp]
private lemma conj_cis (x : ℝ) : star (cis x) = cis (-x) := by
  simp [cis, ← Complex.exp_conj]
private lemma cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  rw [cis, ofReal_add, add_mul, Complex.exp_add]
  rfl
private lemma cis_im (x : ℝ) : (cis x).im = Real.sin x := by
  simp [cis, Complex.exp_im]
private lemma packet_norm (a x : ℝ) : ‖packet a (x : ℂ)‖ = halfGaussian (x - a) := by
  simp only [packet, Complex.norm_exp, add_re]
  rw [← ofReal_sub, ← ofReal_pow, ← ofReal_neg, ← ofReal_ofNat, ← ofReal_div,
    ← ofReal_mul]
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero]
  rfl

-- Polynomial factors preserve the rapid decay of a Gaussian packet.
private lemma packet_decay (a : ℝ) (m : ℕ) :
    Tendsto (fun x : ℝ => ‖x‖ ^ m * ‖packet a (x : ℂ)‖) (cocompact ℝ) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => |x| ^ m * Real.exp (-(1/4 : ℝ) * x^2))
      (cocompact ℝ) (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1/4) (by norm_num) (m : ℝ)
  have ht' := ht.const_mul (Real.exp (a^2/2))
  rw [mul_zero] at ht'
  refine squeeze_zero (fun x => by positivity) (fun x => ?_) ht'
  rw [packet_norm, halfGaussian, Real.norm_eq_abs]
  have h : -(x-a)^2/2 ≤ a^2/2 - (1/4 : ℝ) * x^2 := by nlinarith [sq_nonneg (x-2*a)]
  calc
    |x|^m * Real.exp (-(x-a)^2/2) ≤ |x|^m * Real.exp (a^2/2 - (1/4 : ℝ)*x^2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity)
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

private lemma packet_deriv (a : ℝ) (n : ℕ) :
    ∃ P : Polynomial ℂ, iteratedDeriv n (fun x : ℝ => packet a (x : ℂ)) =
      fun x : ℝ => P.eval (x : ℂ) * packet a (x : ℂ) := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    rw [iteratedDeriv_succ, hP]
    let Q : Polynomial ℂ := Polynomial.C ((a : ℂ) + (a : ℂ) * I) - Polynomial.X
    refine ⟨P.derivative + P * Q, ?_⟩
    funext x
    have hp (z : ℂ) : HasDerivAt (packet a)
        (packet a z * ((a : ℂ) + (a : ℂ) * I - z)) z := by
      have h : HasDerivAt (fun w : ℂ => -((w - (a : ℂ)) ^ 2) / 2 + (a : ℂ) * w * I)
          ((a : ℂ) + (a : ℂ) * I - z) z := by
        convert ((((hasDerivAt_id z).sub_const (a : ℂ)).pow 2).neg.div_const 2).add
          (((hasDerivAt_id z).const_mul (a : ℂ)).mul_const I) using 1 <;>
          first
          | rfl
          | (norm_num [id]; ring)
      exact h.cexp
    have hd := ((P.hasDerivAt (x : ℂ)).comp_ofReal.mul (hp _).comp_ofReal).deriv
    change deriv (fun x : ℝ => P.eval (x : ℂ) * packet a (x : ℂ)) x = _ at hd
    rw [hd]
    simp [Q]
    ring

private noncomputable def packetSchwartz (a : ℝ) : 𝓢(ℝ, ℂ) where
  toFun := fun x => packet a (x : ℂ)
  smooth' := by
    change ContDiff ℝ ∞ (packet a ∘ Complex.ofRealCLM)
    exact (by unfold packet; fun_prop : ContDiff ℝ ∞ (packet a)).comp
      Complex.ofRealCLM.contDiff
  decay' := by
    intro k n
    obtain ⟨P, hP⟩ := packet_deriv a n
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hP]
    let f : ℝ → ℝ := fun x => ‖x‖ ^ k * ‖P.eval (x : ℂ) * packet a (x : ℂ)‖
    have hf : Continuous f := by dsimp [f, packet]; fun_prop
    have hterm (j : ℕ) : Tendsto
        (fun x : ℝ => ‖P.coeff j‖ * (‖x‖ ^ (k+j) * ‖packet a (x : ℂ)‖))
        (cocompact ℝ) (𝓝 0) := by
      simpa only [mul_zero] using (packet_decay a (k+j)).const_mul ‖P.coeff j‖
    have hsum := tendsto_finsetSum (Finset.range (P.natDegree+1))
      (fun j _ => hterm j)
    simp only [Finset.sum_const_zero] at hsum
    have hzero : Tendsto f (cocompact ℝ) (𝓝 0) := by
      refine squeeze_zero (fun x => by dsimp [f]; positivity) (fun x => ?_) hsum
      simp only [f, norm_mul, Polynomial.eval_eq_sum_range, ← mul_assoc]
      calc
        ‖x‖ ^ k * ‖∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (x : ℂ) ^ j‖ *
          ‖packet a (x : ℂ)‖ ≤
            ‖x‖ ^ k * (∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j * (x : ℂ) ^ j‖) *
              ‖packet a (x : ℂ)‖ := by gcongr; exact norm_sum_le _ _
        _ = _ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          simp only [norm_mul, norm_pow, Complex.norm_real, pow_add]
          ring
    have hb := hf.isBounded_range_iff_isBigO.2 (hzero.isBigO_one ℝ)
    obtain ⟨b, hb⟩ := hb.bddAbove
    exact ⟨b, fun x => hb (mem_range_self x)⟩

private lemma gaussian_fourier (c : ℝ) :
    (∫ t : ℝ, cis (c*t) * (gaussian (t / 2) : ℂ)) =
      (2 * rootPi : ℝ) * (gaussian c : ℂ) := by
  have hb : 0 < (1 / 4 : ℂ).re := by norm_num [Complex.div_re]
  have h := fourierIntegral_gaussian hb (c : ℂ)
  have he (t : ℝ) : gaussian (t / 2) = Real.exp (-(1/4 : ℝ) * t^2) := by
    rw [gaussian, div_pow]
    congr 1
    ring
  have hh : (↑Real.pi / (1 / 4 : ℂ)) ^ (1 / 2 : ℂ) = (↑(2 * rootPi) : ℂ) := by
    calc
      _ = ((↑(4 * Real.pi) : ℂ)) ^ (↑(1 / 2 : ℝ) : ℂ) := by push_cast; congr 1; ring
      _ = (↑(Real.sqrt (4 * Real.pi)) : ℂ) := by
        rw [← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num [rootPi]
  rw [hh] at h
  convert h using 1
  · apply integral_congr_ae
    filter_upwards [] with t
    rw [he, Complex.ofReal_exp]
    unfold cis
    push_cast
    congr 2
    ring
  · unfold gaussian
    rw [Complex.ofReal_exp]
    push_cast
    congr 2
    ring

private noncomputable def kernel (a b x y t : ℝ) : ℂ :=
  cis (-y*t) * packet a (↑(x + t/2)) * star (packet b (↑(x - t/2)))

private noncomputable def leftFactor (a b x : ℝ) : ℂ :=
  (gaussian (x-(a+b)/2) : ℂ) * cis ((a-b)*(x+(a+b)/2))

private noncomputable def rightFactor (a b y : ℝ) : ℂ :=
  (gaussian (y-(a+b)/2) : ℂ) * cis (-(a-b)*y)

-- Completing the square centers the separation variable at a - b.
private lemma kernel_factor (a b x y t : ℝ) :
    kernel a b x y t =
      ((gaussian (x-(a+b)/2) : ℂ) * cis ((a-b)*(x+(a+b)/2-y))) *
        (cis (((a+b)/2-y)*(t-(a-b))) * (gaussian ((t-(a-b))/2) : ℂ)) := by
  unfold kernel packet cis gaussian
  simp only [Complex.star_def, ← Complex.exp_conj, map_add, map_sub, map_neg, map_mul,
    map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma cont_gaussian : Continuous gaussian := by unfold gaussian; fun_prop
private lemma cont_cis : Continuous cis := by unfold cis; fun_prop

private lemma integrable_gaussian_cis (s c d : ℝ) :
    Integrable (fun x : ℝ => (gaussian (x - s) : ℂ) * cis (c*x+d)) := by
  apply (gaussian_int.comp_sub_right s).mono'
  · exact (Complex.continuous_ofReal.comp (cont_gaussian.comp (by fun_prop)) |>.mul
      (cont_cis.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [] with x
    simp [norm_cis, Complex.norm_real, abs_of_pos (gaussian_pos _)]

private lemma kernel_int (a b x y : ℝ) : Integrable (kernel a b x y) := by
  change Integrable (fun t => kernel a b x y t)
  simp_rw [kernel_factor]
  apply Integrable.const_mul
  have hg : Integrable (fun t : ℝ => gaussian ((t - (a-b))/2)) := by
    have h := (gaussian_int.comp_mul_left' (R := 1/2) (by norm_num)).comp_sub_right (a-b)
    simpa only [div_eq_inv_mul, one_div, mul_one] using h
  apply hg.mono'
  · exact ((cont_cis.comp (by fun_prop)).mul (Complex.continuous_ofReal.comp
      (cont_gaussian.comp (by fun_prop)))).aestronglyMeasurable
  · filter_upwards [] with t
    simp [norm_cis, Complex.norm_real, abs_of_pos (gaussian_pos _)]

private lemma integral_kernel (a b x y : ℝ) :
    (∫ t, kernel a b x y t) = (2 * (rootPi : ℂ)) * (leftFactor a b x * rightFactor a b y) := by
  simp_rw [kernel_factor, integral_const_mul]
  rw [integral_sub_right_eq_self
    (fun t : ℝ => cis (((a+b)/2-y)*t) * (gaussian (t/2) : ℂ))]
  rw [gaussian_fourier]
  have he : gaussian ((a+b)/2-y) = gaussian (y-(a+b)/2) := by
    unfold gaussian
    congr 1
    ring
  rw [he]
  unfold leftFactor rightFactor
  rw [show (a-b)*(x+(a+b)/2-y) = (a-b)*(x+(a+b)/2) + -(a-b)*y by ring, cis_add]
  push_cast
  ring

private noncomputable def freqScale : ℝ := 2 * Real.pi
private lemma freqScale_pos : 0 < freqScale := mul_pos (by norm_num) Real.pi_pos
private noncomputable def quadrant : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)

private noncomputable def phasePair (a b : ℝ) (p : ℝ × ℝ) : ℂ :=
  (2 * (rootPi : ℂ)) * (leftFactor a b p.1 * rightFactor a b (freqScale*p.2))

private lemma phasePair_int (a b : ℝ) : Integrable (phasePair a b) := by
  have hl : Integrable (leftFactor a b) := by
    unfold leftFactor
    simp_rw [mul_add]
    exact integrable_gaussian_cis ((a+b)/2) (a-b) ((a-b)*((a+b)/2))
  have hr : Integrable (rightFactor a b) := by
    unfold rightFactor
    simpa only [add_zero] using integrable_gaussian_cis ((a+b)/2) (-(a-b)) 0
  exact (hl.mul_prod (hr.comp_mul_left' freqScale_pos.ne')).const_mul _

private noncomputable def pairIntegral (a b : ℝ) : ℂ :=
  (∫ x in Ioi (0 : ℝ), leftFactor a b x) * ∫ y in Ioi (0 : ℝ), rightFactor a b y

-- Use product volume and rescale the frequency coordinate by 2π.
private lemma integrate_phasePair (a b : ℝ) :
    ∫ p in quadrant, phasePair a b p = (↑rootPi : ℂ)⁻¹ * pairIntegral a b := by
  unfold phasePair quadrant
  rw [integral_const_mul, Measure.volume_eq_prod,
    setIntegral_prod_mul (leftFactor a b) (fun y => rightFactor a b (freqScale*y))]
  rw [integral_comp_mul_left_Ioi (rightFactor a b) 0 freqScale_pos]
  simp only [mul_zero, Complex.real_smul]
  unfold pairIntegral freqScale
  have hp : (rootPi : ℂ) ^ 2 = (Real.pi : ℂ) := by exact_mod_cast rootPi_sq
  have h0 : (rootPi : ℂ) ≠ 0 := ofReal_ne_zero.mpr rootPi_pos.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp
  rw [hp]
  ring

private noncomputable def epsilon : ℝ := 1/100000
private noncomputable def witness : 𝓢(ℝ, ℂ) :=
  packetSchwartz 20 + (epsilon : ℂ) • packetSchwartz (-20)

private lemma witness_apply (x : ℝ) :
    witness x = packet 20 (x : ℂ) + (epsilon : ℂ) * packet (-20) (x : ℂ) := rfl

private noncomputable def scalarWigner (u : ℝ → ℂ) (x ξ : ℝ) : ℝ :=
  (∫ t : ℝ, cis (-(freqScale*ξ)*t) * u (x+t/2) * star (u (x-t/2))).re

private lemma integral_four {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g h k : X → ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (hk : Integrable k μ) :
    (∫ x, f x + g x + h x + k x ∂μ) =
      (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + (∫ x, h x ∂μ) + ∫ x, k x ∂μ := by
  calc
    _ = (∫ x, f x + g x + h x ∂μ) + ∫ x, k x ∂μ := integral_add ((hf.add hg).add hh) hk
    _ = ((∫ x, f x + g x ∂μ) + ∫ x, h x ∂μ) + ∫ x, k x ∂μ :=
      congrArg (· + ∫ x, k x ∂μ) (integral_add (hf.add hg) hh)
    _ = _ := congrArg (fun z => z + (∫ x, h x ∂μ) + ∫ x, k x ∂μ) (integral_add hf hg)

private lemma scalarWigner_witness (p : ℝ × ℝ) :
    scalarWigner witness p.1 p.2 =
      (phasePair 20 20 p + (epsilon : ℂ)^2 * phasePair (-20) (-20) p +
        (epsilon : ℂ) * phasePair 20 (-20) p +
        (epsilon : ℂ) * phasePair (-20) 20 p).re := by
  unfold scalarWigner
  have he (t : ℝ) :
      cis (-(freqScale*p.2)*t) * witness (p.1+t/2) * star (witness (p.1-t/2)) =
        kernel 20 20 p.1 (freqScale*p.2) t +
        (epsilon : ℂ)^2 * kernel (-20) (-20) p.1 (freqScale*p.2) t +
        (epsilon : ℂ) * kernel 20 (-20) p.1 (freqScale*p.2) t +
        (epsilon : ℂ) * kernel (-20) 20 p.1 (freqScale*p.2) t := by
    simp only [witness_apply, kernel, star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [he]
  have hi := fun (a b : ℝ) => kernel_int a b p.1 (freqScale*p.2)
  have h := integral_four (hi 20 20) ((hi (-20) (-20)).const_mul ((epsilon : ℂ)^2))
    ((hi 20 (-20)).const_mul (epsilon : ℂ)) ((hi (-20) 20).const_mul (epsilon : ℂ))
  rw [h]
  simp_rw [integral_const_mul, integral_kernel, phasePair]

private lemma integrated_scalarWigner :
    ∫ p in quadrant, scalarWigner witness p.1 p.2 =
      (rootPi)⁻¹ *
        (pairIntegral 20 20 + (epsilon : ℂ)^2 * pairIntegral (-20) (-20) +
          (epsilon : ℂ) * pairIntegral 20 (-20) + (epsilon : ℂ) * pairIntegral (-20) 20).re := by
  simp_rw [scalarWigner_witness]
  have hi := fun (a b : ℝ) => (phasePair_int a b).integrableOn (s := quadrant)
  have h₁ := hi 20 20
  have h₂ := (hi (-20) (-20)).const_mul ((epsilon : ℂ)^2)
  have h₃ := (hi 20 (-20)).const_mul (epsilon : ℂ)
  have h₄ := (hi (-20) 20).const_mul (epsilon : ℂ)
  have hre : (∫ p in quadrant,
      (phasePair 20 20 p + (epsilon : ℂ)^2 * phasePair (-20) (-20) p +
        (epsilon : ℂ) * phasePair 20 (-20) p + (epsilon : ℂ) * phasePair (-20) 20 p).re) =
      (∫ p in quadrant,
      (phasePair 20 20 p + (epsilon : ℂ)^2 * phasePair (-20) (-20) p +
        (epsilon : ℂ) * phasePair 20 (-20) p + (epsilon : ℂ) * phasePair (-20) 20 p)).re :=
    integral_re (((h₁.add h₂).add h₃).add h₄)
  rw [hre, integral_four h₁ h₂ h₃ h₄]
  simp_rw [integral_const_mul, integrate_phasePair]
  rw [← ofReal_inv, ← re_ofReal_mul]
  congr 1
  ring

private noncomputable def diagonalIntegral (a : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), gaussian (x-a)

private noncomputable def halfFourier : ℂ :=
  ∫ x in Ioi (0 : ℝ), (gaussian x : ℂ) * cis (40*x)

private lemma pairIntegral_diag (a : ℝ) :
    pairIntegral a a = (diagonalIntegral a ^ 2 : ℝ) := by
  have ha : (a+a)/2 = a := by ring
  simp [pairIntegral, leftFactor, rightFactor, ha, cis, diagonalIntegral,
    integral_complex_ofReal, pow_two]

-- Each cross term gives a product of conjugate half-line integrals.
private lemma pairIntegral_cross :
    pairIntegral 20 (-20) = (‖halfFourier‖ ^ 2 : ℝ) ∧
    pairIntegral (-20) 20 = (‖halfFourier‖ ^ 2 : ℝ) := by
  have hc : (∫ x in Ioi (0 : ℝ), (gaussian x : ℂ) * cis (-(40*x))) = star halfFourier := by
    unfold halfFourier
    rw [Complex.star_def, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [map_mul, Complex.conj_ofReal]
    rw [← Complex.star_def, conj_cis]
  constructor
  · unfold pairIntegral leftFactor rightFactor
    norm_num
    rw [hc]
    exact RCLike.mul_conj halfFourier
  · unfold pairIntegral leftFactor rightFactor
    norm_num
    rw [hc]
    exact RCLike.conj_mul halfFourier

private lemma scalarWigner_formula :
    ∫ p in quadrant, scalarWigner witness p.1 p.2 =
      rootPi⁻¹ * (diagonalIntegral 20 ^ 2 + epsilon^2 * diagonalIntegral (-20)^2 +
        2*epsilon*‖halfFourier‖^2) := by
  rw [integrated_scalarWigner, pairIntegral_diag, pairIntegral_diag, pairIntegral_cross.1,
    pairIntegral_cross.2]
  simp only [← ofReal_pow, ← ofReal_mul, ← ofReal_add, ofReal_re]
  ring

private lemma gauss_tendsto (k : ℕ) :
    Tendsto (fun x : ℝ => |x| ^ k * gaussian x) atTop (𝓝 0) := by
  have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1) (by norm_num) (k : ℝ)
  rw [cocompact_eq_atBot_atTop] at h
  simpa only [Real.rpow_natCast, neg_one_mul, gaussian] using h.mono_left le_sup_right

private noncomputable def oscillatoryTerm (x : ℝ) : ℝ := gaussian x * Real.sin (40*x)
private noncomputable def remainderTerm (x : ℝ) : ℝ := (4*x^2-2) * gaussian x * Real.sin (40*x)
-- Its derivative combines the sine integral with a bounded remainder.
private noncomputable def primitive (x : ℝ) : ℝ :=
  gaussian x * Real.cos (40*x) + x*gaussian x * Real.sin (40*x)/20

private lemma gaussian_deriv (x : ℝ) : HasDerivAt gaussian (-2*x*gaussian x) x := by
  unfold gaussian
  convert ((hasDerivAt_pow 2 x).neg.exp) using 1 <;>
    first | rfl | (norm_num [Pi.neg_apply]; ring)

private lemma primitive_deriv (x : ℝ) :
    HasDerivAt primitive (-40*oscillatoryTerm x - remainderTerm x/40) x := by
  have hs := ((hasDerivAt_id x).const_mul (40 : ℝ)).sin
  have hc := ((hasDerivAt_id x).const_mul (40 : ℝ)).cos
  convert ((gaussian_deriv x).mul hc).add
    ((((hasDerivAt_id x).mul (gaussian_deriv x)).mul hs).div_const 20) using 1 <;>
    first | rfl | (try simp only [Pi.mul_apply, id, oscillatoryTerm, remainderTerm]; ring)

private lemma primitive_tendsto : Tendsto primitive atTop (𝓝 0) := by
  have h₀ : Tendsto gaussian atTop (𝓝 0) := by simpa using gauss_tendsto 0
  have h₁ : Tendsto (fun x : ℝ => |x| * gaussian x) atTop (𝓝 0) := by
    simpa only [pow_one] using gauss_tendsto 1
  have h := h₀.add (h₁.div_const (20 : ℝ))
  simp only [zero_div, add_zero] at h
  refine squeeze_zero_norm ?_ h
  intro x
  unfold primitive
  simp only [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (gaussian_pos x)]
    exact mul_le_of_le_one_right (gaussian_pos _).le (Real.abs_cos_le_one _)
  · rw [abs_div, abs_mul, abs_mul, abs_of_pos (gaussian_pos x), abs_of_pos (by norm_num : (0:ℝ)<20)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (gaussian_pos x).le) (Real.abs_sin_le_one _)) (by norm_num)

private lemma oscillatoryTerm_int : Integrable oscillatoryTerm := by
  apply gaussian_int.mono'
  · exact (cont_gaussian.mul (Real.continuous_sin.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [] with x
    rw [oscillatoryTerm, Real.norm_eq_abs, abs_mul, abs_of_pos (gaussian_pos x)]
    exact mul_le_of_le_one_right (gaussian_pos _).le (Real.abs_sin_le_one _)

private lemma remainder_bound (x : ℝ) : ‖remainderTerm x‖ ≤ 10 * halfGaussian x := by
  have hg : gaussian x ≤ halfGaussian x := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg x]
  have hx : x^2 * gaussian x ≤ 2 * halfGaussian x := by
    have he := Real.add_one_le_exp (x^2/2)
    have hle : x^2/2 ≤ Real.exp (x^2/2) := by linarith
    have hm := mul_le_mul_of_nonneg_right hle (gaussian_pos x).le
    have hprod : Real.exp (x^2/2) * gaussian x = halfGaussian x := by
      unfold gaussian halfGaussian
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hprod] at hm
    linarith
  have ha : |4*x^2-2| ≤ 4*x^2+2 := by
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg x], by linarith⟩
  rw [remainderTerm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gaussian_pos x)]
  calc
    |4*x^2-2| * gaussian x * |Real.sin (40*x)| ≤ |4*x^2-2| * gaussian x :=
      mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (gaussian_pos x).le) (Real.abs_sin_le_one _)
    _ ≤ (4*x^2+2)*gaussian x := mul_le_mul_of_nonneg_right ha (gaussian_pos _).le
    _ ≤ _ := by nlinarith only [hg, hx]

private lemma remainder_int : Integrable remainderTerm := by
  apply (halfGaussian_int.const_mul 10).mono'
  · refine Continuous.aestronglyMeasurable ?_
    unfold remainderTerm gaussian
    fun_prop
  · exact Eventually.of_forall remainder_bound

private lemma halfFourier_bound : (1/100 : ℝ) ≤ ‖halfFourier‖ := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun x _ => primitive_deriv x)
    (((oscillatoryTerm_int.const_mul (-40)).sub (remainder_int.div_const 40)).integrableOn)
    primitive_tendsto
  change (∫ x in Ioi (0 : ℝ), -40 * oscillatoryTerm x - remainderTerm x / 40) =
    0 - primitive 0 at h
  rw [integral_sub (oscillatoryTerm_int.const_mul (-40)).integrableOn
    (remainder_int.div_const 40).integrableOn, integral_const_mul, integral_div] at h
  have h0 : primitive 0 = 1 := by simp [primitive, gaussian]
  rw [h0] at h
  have hrem : (∫ x in Ioi (0 : ℝ), remainderTerm x) ≤ 15 := by
    calc
      _ ≤ ∫ x in Ioi (0 : ℝ), 10 * halfGaussian x := by
        exact integral_mono remainder_int.integrableOn (halfGaussian_int.const_mul 10).integrableOn
          (fun x => (le_abs_self _).trans (remainder_bound x))
      _ ≤ 15 := by
        rw [integral_const_mul, integral_halfGaussian_half]
        have hp : Real.sqrt (2*Real.pi) ≤ 3 := (Real.sqrt_le_iff).2
          ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
        linarith
  have him : halfFourier.im = ∫ x in Ioi (0 : ℝ), oscillatoryTerm x := by
    unfold halfFourier
    have hi := integrable_gaussian_cis 0 40 0
    have hi' : Integrable (fun x : ℝ => (gaussian x : ℂ) * cis (40*x))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have he : Integrable (fun x : ℝ => (gaussian x : ℂ) * cis (40*x)) := by simpa using hi
      exact he.integrableOn
    have he := (integral_im hi').symm
    change (∫ x in Ioi (0 : ℝ), (gaussian x : ℂ) * cis (40*x)).im =
      ∫ x in Ioi (0 : ℝ), ((gaussian x : ℂ) * cis (40*x)).im at he
    rw [he]
    simp only [oscillatoryTerm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, cis_im]
  calc
    (1/100 : ℝ) ≤ halfFourier.im := by rw [him]; linarith
    _ ≤ ‖halfFourier‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)

private noncomputable def tailBound : ℝ := 1 / 2^40

private lemma tiny_exp : Real.exp (-400) ≤ tailBound := by
  calc
    _ ≤ Real.exp (-40) := Real.exp_le_exp.mpr (by norm_num)
    _ = (Real.exp 1)⁻¹ ^ 40 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      norm_num
    _ ≤ tailBound := by
      unfold tailBound
      rw [one_div, ← inv_pow]
      apply pow_le_pow_left₀ (by positivity)
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])

private lemma diagonal_sum : diagonalIntegral 20 + diagonalIntegral (-20) = rootPi := by
  have he (x : ℝ) : gaussian (-x - 20) = gaussian (x - (-20)) := by
    unfold gaussian
    congr 1
    ring
  have ht := integral_comp_neg_Ioi 0 (fun x : ℝ => gaussian (x-20))
  simp only [he, neg_zero] at ht
  unfold diagonalIntegral
  rw [ht, ← compl_Ioi, integral_add_compl measurableSet_Ioi (gaussian_int.comp_sub_right 20)]
  rw [integral_sub_right_eq_self, integral_gaussian_full]

private lemma diagonal_tail : diagonalIntegral (-20) ≤ tailBound * (rootPi / 2) := by
  unfold diagonalIntegral
  calc
    _ ≤ ∫ x in Ioi (0 : ℝ), tailBound * gaussian x := by
      apply setIntegral_mono_on (gaussian_int.comp_sub_right (-20)).integrableOn
        (gaussian_int.const_mul tailBound).integrableOn measurableSet_Ioi
      intro x hx
      have hx0 : 0 ≤ x := le_of_lt hx
      have h : gaussian (x - (-20)) ≤ Real.exp (-400) * gaussian x := by
        unfold gaussian
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith [show -(x - (-20))^2 = -(x^2) - 40*x - 400 by ring]
      exact h.trans (mul_le_mul_of_nonneg_right tiny_exp (gaussian_pos x).le)
    _ = _ := by rw [integral_const_mul, integral_gaussian_half]

private lemma diagonal_lower : Real.pi * (1 - tailBound) ≤ diagonalIntegral 20 ^ 2 := by
  have h := mul_le_mul_of_nonneg_left diagonal_tail rootPi_pos.le
  nlinarith only [diagonal_sum, h, rootPi_sq, sq_nonneg (diagonalIntegral (-20)),
    congrArg (fun r : ℝ => r ^ 2) diagonal_sum,
    congrArg (fun r : ℝ => r * diagonalIntegral (-20)) diagonal_sum,
    congrArg (fun r : ℝ => r * tailBound) rootPi_sq]

private lemma epsilon_pos : 0 < epsilon := by norm_num [epsilon]

private lemma halfGaussian_sq (x : ℝ) : halfGaussian x ^ 2 = gaussian x := by
  unfold halfGaussian gaussian
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

private lemma halfGaussian_mul (x : ℝ) :
    halfGaussian (x-20) * halfGaussian (x-(-20)) = Real.exp (-400) * gaussian x := by
  unfold halfGaussian gaussian
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

-- Bound the L² interference by the pointwise product of the two envelopes.
private lemma norm_bound_pointwise (x : ℝ) :
    ‖witness x‖^2 ≤ gaussian (x-20) + epsilon^2 * gaussian (x-(-20)) +
      (2 * epsilon * tailBound) * gaussian x := by
  have h := norm_add_le (packet 20 (x : ℂ)) ((epsilon : ℂ) * packet (-20) (x : ℂ))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg epsilon_pos.le,
    packet_norm, packet_norm] at h
  rw [witness_apply]
  calc
    _ ≤ (halfGaussian (x-20) + epsilon * halfGaussian (x-(-20)))^2 :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (Real.exp_nonneg _)
        (mul_nonneg epsilon_pos.le (Real.exp_nonneg _)))).2 h
    _ = halfGaussian (x-20)^2 + epsilon^2 * halfGaussian (x-(-20))^2 +
        (2*epsilon) * (halfGaussian (x-20) * halfGaussian (x-(-20))) := by ring
    _ = gaussian (x-20) + epsilon^2 * gaussian (x-(-20)) +
        (2 * epsilon * Real.exp (-400)) * gaussian x := by
      rw [halfGaussian_sq, halfGaussian_sq, halfGaussian_mul]
      ring
    _ ≤ _ := by
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left tiny_exp (mul_nonneg (by norm_num) epsilon_pos.le)) (gaussian_pos _).le

private lemma witness_norm_bound :
    (∫ x, ‖witness x‖^2) ≤ rootPi * (1 + epsilon^2 + 2*epsilon*tailBound) := by
  have h₁ := gaussian_int.comp_sub_right 20
  have h₂ := (gaussian_int.comp_sub_right (-20)).const_mul (epsilon^2)
  have h₃ := gaussian_int.const_mul (2 * epsilon * tailBound)
  have h := (h₁.add h₂).add h₃
  let majorant : ℝ → ℝ := fun x => gaussian (x-20) + epsilon^2 * gaussian (x-(-20)) +
      (2*epsilon*tailBound) * gaussian x
  have hm : Integrable majorant := h
  have hw : Integrable (fun x => ‖witness x‖^2) := by
    apply hm.mono' (witness.continuous.norm.pow 2).aestronglyMeasurable
    filter_upwards [] with x
    change ‖‖witness x‖^2‖ ≤ majorant x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_bound_pointwise x
  calc
    _ ≤ ∫ x, majorant x := integral_mono hw hm norm_bound_pointwise
    _ = _ := by
      have ha : (∫ x, majorant x) =
          (∫ x, gaussian (x-20) + epsilon^2 * gaussian (x-(-20))) +
          ∫ x, (2*epsilon*tailBound) * gaussian x := integral_add (h₁.add h₂) h₃
      have hb : (∫ x, gaussian (x-20) + epsilon^2 * gaussian (x-(-20))) =
          (∫ x, gaussian (x-20)) + ∫ x, epsilon^2 * gaussian (x-(-20)) := integral_add h₁ h₂
      rw [ha, hb, integral_const_mul, integral_const_mul, integral_sub_right_eq_self,
        integral_sub_right_eq_self, integral_gaussian_full]
      ring

private lemma witness_excess :
    (∫ x, ‖witness x‖^2) < ∫ p in quadrant, scalarWigner witness p.1 p.2 := by
  apply witness_norm_bound.trans_lt
  rw [scalarWigner_formula, ← div_eq_inv_mul, lt_div_iff₀ rootPi_pos]
  have h₁ := diagonal_lower
  have h₂ : (1/100 : ℝ)^2 ≤ ‖halfFourier‖^2 :=
    (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr halfFourier_bound
  have h₃ : 0 ≤ epsilon^2 * diagonalIntegral (-20)^2 := by positivity
  have hc : Real.pi * (tailBound + epsilon^2 + 2*epsilon*tailBound) <
      2*epsilon*(1/100)^2 := by
    calc
      _ ≤ 4 * (tailBound + epsilon^2 + 2*epsilon*tailBound) :=
        mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by unfold epsilon tailBound; positivity)
      _ < _ := by norm_num [epsilon, tailBound]
  have hε : 0 ≤ 2 * epsilon := mul_nonneg (by norm_num) epsilon_pos.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ hε
  calc
    _ = Real.pi * (1 + epsilon^2 + 2*epsilon*tailBound) := by
      rw [← rootPi_sq]
      ring
    _ < Real.pi * (1-tailBound) + 2*epsilon*(1/100)^2 := by linarith only [hc]
    _ ≤ _ := by linarith only [h₁, h₃, h₄]

private noncomputable def coord : Config 1 ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ

private def coordMeas : Config 1 ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ

private lemma coordMeas_apply (x : Config 1) : coordMeas x = x 0 := rfl

private lemma coord_volume : MeasurePreserving coordMeas volume volume :=
  volume_preserving_funUnique (Fin 1) ℝ

private noncomputable def vectorWitness : 𝓢(Config 1, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coord witness

private lemma vectorWitness_apply (x : Config 1) : vectorWitness x = witness (x 0) := rfl

-- The sole coordinate identifies the one-dimensional statement with the scalar calculation.
private lemma wigner_transport (x ξ : Config 1) :
    wigner vectorWitness x ξ = scalarWigner witness (coordMeas x) (coordMeas ξ) := by
  unfold wigner scalarWigner
  simp only [Fintype.sum_unique, vectorWitness_apply, coordMeas_apply]
  have h := coord_volume.integral_comp' (fun t : ℝ =>
    cis (-(freqScale * ξ 0) * t) * witness (x 0+t/2) * star (witness (x 0-t/2)))
  rw [← h]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [coordMeas_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  have ht : (1 / 2 : ℝ) * t 0 = t 0 / 2 := by ring
  have hp : -2 * Real.pi * (t 0 * ξ 0) = -(freqScale * ξ 0) * t 0 := by unfold freqScale; ring
  have hdefault : (default : Fin 1) = 0 := rfl
  simp only [hdefault, ht, hp, cis]

private lemma vector_counterexample :
    ∃ (C : Set (Config 1 × Config 1)), Convex ℝ C ∧
      (∫ x, ‖vectorWitness x‖^2) < ∫ p in C, wigner vectorWitness p.1 p.2 := by
  let e := coordMeas.prodCongr coordMeas
  let L := coord.toLinearEquiv.prodCongr coord.toLinearEquiv
  let C := e ⁻¹' quadrant
  have hC : Convex ℝ C := by
    change Convex ℝ (L ⁻¹' quadrant)
    exact ((convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ))).linear_preimage L.toLinearMap
  refine ⟨C, hC, ?_⟩
  have hvol : MeasurePreserving e volume volume := coord_volume.prod coord_volume
  have h₁ : (∫ x, ‖vectorWitness x‖^2) = ∫ x, ‖witness x‖^2 :=
    coord_volume.integral_comp' (fun x => ‖witness x‖^2)
  have h₂ : (∫ p in C, wigner vectorWitness p.1 p.2) =
      ∫ p in quadrant, scalarWigner witness p.1 p.2 := by
    simp_rw [wigner_transport]
    exact hvol.setIntegral_preimage_emb e.measurableEmbedding
      (fun p => scalarWigner witness p.1 p.2) quadrant
  rw [h₁, h₂]
  exact witness_excess

end Mo107100

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107100.main) := by
  intro h
  obtain ⟨C, hC, hCounter⟩ := Mo107100.vector_counterexample
  exact (not_lt_of_ge (h 1 C hC _)) hCounter
