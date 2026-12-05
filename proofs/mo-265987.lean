import OMAStatements.S_mo_265987
/- A frequency packet shrinks in two directions and is modulated in one
of them. On the translated spatial scale its pairing tends to a nonzero
Gaussian integral. The source had no answer or comments when read. -/
open MeasureTheory Filter Set
open scoped FourierTransform Topology ContDiff
noncomputable section
namespace Packet
private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev D := Fin 3 → ℝ
private def pack (x : D) : E := WithLp.toLp 2 x

private theorem integral_coords {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) : (∫ x : D, f (pack x)) = ∫ x, f x :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm).integral_comp' f

private theorem product_int {K : Type*} [RCLike K] (a b c : ℝ → K) :
    (∫ x : D, a (x 0) * b (x 1) * c (x 2)) =
      (∫ u, a u) * (∫ v, b v) * (∫ w, c w) := by
  simpa [Fin.prod_univ_three] using
    (integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 3 => ℝ) ![a,b,c])

private theorem product_intble {a b c : ℝ → ℝ} (ha : Integrable a)
    (hb : Integrable b) (hc : Integrable c) :
    Integrable (fun x : D => a (x 0) * b (x 1) * c (x 2)) := by
  have ht (i : Fin 3) : Integrable (![a,b,c] i) := by
    fin_cases i <;> assumption
  change Integrable _ (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)))
  simpa [Fin.prod_univ_three] using Integrable.fintype_prod ht

private def phase (s : ℝ) : ℂ := Complex.exp (((-2 * Real.pi * s : ℝ) : ℂ) * Complex.I)
private lemma phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
private lemma norm_phase (s : ℝ) : ‖phase s‖ = 1 := by simp [phase, Complex.norm_exp]

private lemma ft1 (a : ℝ → ℂ) (v : ℝ) :
    𝓕 a v = ∫ u : ℝ, phase (u*v) * a u := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, phase, mul_assoc]

private def tensor (a b c : ℝ → ℂ) (x : E) := a (x 0) * b (x 1) * c (x 2)

private lemma ft_tensor (a b c : ℝ → ℂ) (x : E) :
    𝓕 (tensor a b c) x = 𝓕 a (x 0) * 𝓕 b (x 1) * 𝓕 c (x 2) := by
  rw [Real.fourier_eq', ← integral_coords]
  calc
    _ = ∫ s : D, (phase (s 0 * x 0) * a (s 0)) * (phase (s 1 * x 1) * b (s 1)) *
        (phase (s 2 * x 2) * c (s 2)) := by
      apply integral_congr_ae
      filter_upwards with s
      change phase (inner ℝ (pack s) x) * _ = _
      have hi : inner ℝ (pack s) x = s 0*x 0 + s 1*x 1 + s 2*x 2 := by
        simp [PiLp.inner_apply, Fin.sum_univ_three, pack, mul_comm]
      rw [hi, phase_add, phase_add]
      change _ * (a (s 0) * b (s 1) * c (s 2)) = _
      ring
    _ = _ := by
      simp only [ft1]
      exact product_int (fun u => phase (u*x 0)*a u) (fun v => phase (v*x 1)*b v)
        (fun w => phase (w*x 2)*c w)

private def bump (c : ℝ) : ContDiffBump c := ⟨1/16,1/8,by norm_num,by norm_num⟩
private def bumpC (c x : ℝ) : ℂ := (bump c x : ℝ)
private def bumpS (c : ℝ) : SchwartzMap ℝ ℂ :=
  ((bump c).hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (bump c).contDiff)
private def spec (c : ℝ) : SchwartzMap ℝ ℂ := 𝓕 (bumpS c)
private lemma spec_eq (c : ℝ) : (spec c : ℝ → ℂ) = 𝓕 (bumpC c) :=
  SchwartzMap.fourier_coe _
private lemma bump_center (c : ℝ) : bump c c = 1 :=
  (bump c).one_of_mem_closedBall (Metric.mem_closedBall_self (bump c).rIn_pos.le)

private def window (q a : ℝ) (x : ℝ) : ℂ := phase (-a*x) * bumpC 0 (q*x)
private def test (q a : ℝ) := tensor (bumpC (3/8)) (window q a) (window q 0)
private lemma ft_window {q : ℝ} (hq : 0 < q) (a v : ℝ) :
    𝓕 (window q a) (a+q*v) = (q⁻¹ : ℝ) • spec 0 v := by
  rw [ft1]
  calc
    _ = ∫ s : ℝ, phase ((q*s)*v) * bumpC 0 (q*s) := by
      apply integral_congr_ae
      filter_upwards with s
      change phase _ * (phase _ * _) = _
      rw [← mul_assoc, ← phase_add]
      congr 2
      ring
    _ = _ := by
      have e := Measure.integral_comp_mul_left (fun s : ℝ => phase (s*v)*bumpC 0 s) q
      rw [abs_of_pos (inv_pos.mpr hq), ← ft1] at e
      exact e.trans (congrArg (q⁻¹ • ·) (congrFun (spec_eq 0).symm v))

private def coords (q a : ℝ) (x : D) : D := ![x 0,a+q*x 1,q*x 2]

private lemma ft_at {q : ℝ} (hq : 0 < q) (a : ℝ) (x : D) :
    𝓕 (test q a) (pack (coords q a x)) =
      (q⁻¹:ℂ)^2 * (spec (3/8) (x 0) * spec 0 (x 1) * spec 0 (x 2)) := by
  rw [test, ft_tensor]
  change 𝓕 (bumpC _) (x 0) * 𝓕 (window q a) (a+q*x 1) * 𝓕 (window q 0) (q*x 2) = _
  rw [← spec_eq, ft_window hq, ← zero_add (q*x 2), ft_window hq]
  simp only [Complex.real_smul, Complex.ofReal_inv]
  ring

private theorem change_vars {q : ℝ} (hq : 0 < q) (a : ℝ) (f : E → ℂ) (hf : Continuous f) :
    (∫ x : D, f (pack (coords q a x))) = ((q⁻¹:ℂ)^2) * ∫ y, f y := by
  let A := Matrix.diagonal (![1,q,q] : D)
  let shift : D := ![0,a,0]
  have det : A.det = q^2 := by simp [A, Matrix.det_diagonal, Fin.prod_univ_three, sq]
  have mapA := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := A)
    (show A.det ≠ 0 by rw [det]; positivity)
  let g := fun x : D => f (pack (x+shift))
  have hg : Continuous g :=
    hf.comp ((PiLp.continuous_toLp 2 _).comp (continuous_id.add continuous_const))
  have mA : Continuous (Matrix.toLin' A) := LinearMap.continuous_on_pi _
  have eq : ∀ x : D, coords q a x = Matrix.toLin' A x + shift := by
    intro x
    ext i
    fin_cases i <;> simp [A, coords, Matrix.diagonal_toLin', shift, add_comm]
  simp_rw [eq]
  change (∫ x : D, g (Matrix.toLin' A x)) = _
  rw [← integral_map mA.aemeasurable hg.aestronglyMeasurable, mapA, integral_smul_measure, det]
  rw [abs_of_pos (by positivity), ENNReal.toReal_ofReal (by positivity)]
  change _ • (∫ x : D, (fun s : D => f (pack s)) (x+shift)) = _
  rw [integral_add_right_eq_self (fun s : D => f (pack s)) shift, integral_coords]
  simp [Complex.real_smul, inv_pow]


private lemma smooth_test (q a : ℝ) (m : ℕ) : ContDiff ℝ m (test q a) := by
  have H (c : ℝ) : ContDiff ℝ m (bumpC c) := (bumpS c).smooth _
  have co (i : Fin 3) : ContDiff ℝ m (fun x : E => x i) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff
  have ofr : ContDiff ℝ m (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  unfold test tensor window phase
  fun_prop

private lemma norm_test (q a : ℝ) (x : E) :
    ‖test q a x‖ = bump (3/8) (x 0) * bump 0 (q*x 1) * bump 0 (q*x 2) := by
  simp [test,tensor,window,bumpC,norm_phase,Real.norm_eq_abs,abs_of_nonneg (bump _).nonneg]

private lemma bump_bound {c x : ℝ} (h : bump c x ≠ 0) : |x-c| < 1/8 := by
  have hs : x ∈ Function.support (bump c) := h
  rw [(bump c).support_eq] at hs
  exact hs

private lemma annulus {q : ℝ} (hq : 1 ≤ q) (a : ℝ) {x : E} (h : test q a x ≠ 0) :
    1/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := by
  have hn := norm_ne_zero_iff.mpr h
  rw [norm_test] at hn
  have h0 := abs_lt.mp (bump_bound (left_ne_zero_of_mul (left_ne_zero_of_mul hn)))
  have h1 := abs_lt.mp (bump_bound (right_ne_zero_of_mul (left_ne_zero_of_mul hn)))
  have h2 := abs_lt.mp (bump_bound (right_ne_zero_of_mul hn))
  have minor (t : ℝ) (hh : -(1/8:ℝ) < q*t-0 ∧ q*t-0 < 1/8) : |t| ≤ 1/8 := by
    rw [abs_le]
    constructor
    · by_contra! hc
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ -t by linarith)]
    · by_contra! hc
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ t by linarith)]
  have b1 := abs_le.mp (minor _ h1)
  have b2 := abs_le.mp (minor _ h2)
  have hs := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_three] at hs
  have t0 : (1/4:ℝ) ≤ x 0 ∧ x 0 ≤ 1/2 := by constructor <;> linarith [h0.1,h0.2]
  constructor
  · nlinarith [sq_nonneg (x 1),sq_nonneg (x 2), mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/4) t0.1, norm_nonneg x]
  · nlinarith [sq_le_sq' (by linarith [t0.1] : -(1/2:ℝ) ≤ x 0) t0.2,
      sq_le_sq' b1.1 b1.2, sq_le_sq' b2.1 b2.2, norm_nonneg x]

private def mass : ℝ := (∫ s : ℝ, bump (3/8) s) * (∫ s : ℝ, bump 0 s)^2

private lemma test_mass {q : ℝ} (hq : 0 < q) (a : ℝ) :
    (∫ x : E, ‖test q a x‖) = q⁻¹^2 * mass := by
  rw [← integral_coords]
  simp only [norm_test]
  change (∫ x : D, bump _ (x 0) * bump 0 (q*x 1) * bump 0 (q*x 2)) = _
  rw [product_int (bump (3/8)) (fun v => bump 0 (q*v)) (fun w => bump 0 (q*w))]
  rw [Measure.integral_comp_mul_left (bump 0) q,abs_of_pos (inv_pos.mpr hq)]
  simp only [smul_eq_mul, mass]
  ring

private lemma packet_bound {C : ℝ} {g : E → ℂ}
    (hb : ∀ x : E, ‖x‖ ≤ 1 → ‖g x‖ * ‖x‖ ^ (3/2:ℝ) ≤ C)
    {q : ℝ} (hq : 1 ≤ q) (a : ℝ) :
    ‖∫ x : E, g x * test q a x‖ ≤ (C/(1/4:ℝ)^(3/2:ℝ))* (q⁻¹^2 * mass) := by
  let B := C/(1/4:ℝ)^(3/2:ℝ)
  have hc := (smooth_test q a 0).continuous
  have hs : HasCompactSupport (test q a) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 1)
      (fun x hx => by simpa using (annulus hq a hx).2)
  have hi : Integrable (fun x => ‖test q a x‖) := hc.norm.integrable_of_hasCompactSupport hs.norm
  calc
    _ ≤ ∫ x : E, B * ‖test q a x‖ := by
      apply norm_integral_le_of_norm_le (hi.const_mul B)
      filter_upwards with x
      by_cases hx : test q a x = 0
      · simp [hx]
      have hh := annulus hq a hx
      have hle := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/4) hh.1 (by norm_num : (0:ℝ) ≤ 3/2)
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (le_div_iff₀ (by positivity : 0 < (1/4:ℝ)^(3/2:ℝ))).mpr
      exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans (hb x hh.2)
    _ = _ := by rw [integral_const_mul, test_mass (by linarith)]


private def tau : ℝ := 1/2
private def gamma : ℝ := tau / Real.pi
private lemma tau_pos : 0 < tau := by norm_num [tau]
private lemma gamma_pos : 0 < gamma := div_pos tau_pos Real.pi_pos
private def gauss (u : ℝ) := Real.exp (-tau*u^2)
private def density (x : E) :=
  (1+‖x‖^2)^(-(3/4):ℝ) * Real.exp (-tau * (x 0^2*x 1^2/(1+‖x‖^2)))
private def denom (e : ℝ) (x : D) :=
  e^12*(1+x 0^2)+(1+e*x 1)^2+(e*x 2)^2
private def amp (e : ℝ) (x : D) :=
  (denom e x)^(-(3/4):ℝ) * Real.exp (-tau*x 0^2*(1+e*x 1)^2 / denom e x)
private def N (n : ℕ) : ℝ := (n:ℝ)+1
private lemma one_le_N (n : ℕ) : 1 ≤ N n := by unfold N; linarith [Nat.cast_nonneg (α := ℝ) n]
private lemma N_pos (n : ℕ) : 0 < N n := lt_of_lt_of_le zero_lt_one (one_le_N n)
private lemma inv_lim : Tendsto (fun n => (N n)⁻¹) atTop (𝓝 0) := by
  simpa [N,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma denom_pos {e : ℝ} (he : 0 < e) (x : D) : 0 < denom e x := by
  unfold denom; positivity

private lemma amp_eq {k : ℝ} (hk : 0 < k) (x : D) :
    k^9 * density (pack (coords (k^5) (k^6) x)) = amp k⁻¹ x := by
  let y := pack (coords (k^5) (k^6) x)
  have hs := EuclideanSpace.real_norm_sq_eq y
  rw [Fin.sum_univ_three] at hs
  change ‖y‖^2 = x 0^2 + (k^6+k^5*x 1)^2 + (k^5*x 2)^2 at hs
  have eq : 1+‖y‖^2 = k^12*denom k⁻¹ x := by
    rw [hs]; unfold denom; field_simp; ring
  have e2 : (k^12)^(-(3/4):ℝ) = (k^9)⁻¹ := by
    rw [← Real.rpow_natCast_mul hk.le]
    norm_num [Real.rpow_neg hk.le]
  change k^9 * ((1+‖y‖^2)^(-(3/4):ℝ) *
    Real.exp (-tau*(x 0^2*(k^6+k^5*x 1)^2/(1+‖y‖^2)))) = _
  rw [eq,Real.mul_rpow (by positivity) (denom_pos (inv_pos.mpr hk) x).le, e2]
  have hz := (denom_pos (inv_pos.mpr hk) x).ne'
  have ex : -tau*(x 0^2*(k^6+k^5*x 1)^2/(k^12*denom k⁻¹ x)) =
      -tau*x 0^2*(1+k⁻¹*x 1)^2/denom k⁻¹ x := by field_simp
  rw [ex]
  unfold amp
  field_simp

private lemma amp_lim (x : D) : Tendsto (fun n => amp (N n)⁻¹ x) atTop (𝓝 (gauss (x 0))) := by
  have hd : ContinuousAt (fun e => denom e x) 0 := by unfold denom; fun_prop
  have h0 : denom 0 x = 1 := by simp [denom]
  have hc : ContinuousAt (fun e => amp e x) 0 := by
    unfold amp
    apply ContinuousAt.mul
    · exact hd.rpow_const (Or.inl (by rw [h0]; norm_num))
    · apply Real.continuous_exp.continuousAt.comp
      apply ContinuousAt.div _ hd (by rw [h0]; norm_num)
      fun_prop
  simpa [amp,h0,gauss,Function.comp_def] using hc.tendsto.comp inv_lim

private def envelope (v : ℝ) := (1/4:ℝ)^(-(3/4):ℝ) + (2*|v|)^9

private lemma amp_nonneg {e : ℝ} (he : 0 < e) (x : D) : 0 ≤ amp e x :=
  mul_nonneg (Real.rpow_nonneg (denom_pos he x).le _) (Real.exp_pos _).le

private lemma amp_le {k : ℝ} (hk : 0 < k) (x : D) : amp k⁻¹ x ≤ envelope (x 1) := by
  have hd := denom_pos (inv_pos.mpr hk) x
  have upper : amp k⁻¹ x ≤ (denom k⁻¹ x)^(-(3/4):ℝ) := by
    apply mul_le_of_le_one_right (Real.rpow_nonneg hd.le _)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr tau_pos.le) (sq_nonneg _)) (sq_nonneg _)) hd.le
  by_cases close : 1/2 ≤ 1+k⁻¹*x 1
  · have hl : 1/4 ≤ denom k⁻¹ x := by
      unfold denom
      nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/2) close,
        mul_nonneg (show 0 ≤ k⁻¹^12 by positivity) (show 0 ≤ 1+(x 0)^2 by positivity),
        sq_nonneg (k⁻¹*x 2)]
    exact upper.trans <| (Real.rpow_le_rpow_of_nonpos (by norm_num) hl (by norm_num)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hsmall : k ≤ 2*|x 1| := by
      have hx := mul_lt_mul_of_pos_left (lt_of_not_ge close) hk
      field_simp at hx
      linarith [neg_le_abs (x 1)]
    have hf : density (pack (coords (k^5) (k^6) x)) ≤ 1 := by
      unfold density
      refine mul_le_one₀ ?_ (by positivity) ?_
      · exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖pack (coords (k^5) (k^6) x)‖]) (by norm_num)
      · apply Real.exp_le_one_iff.mpr
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr tau_pos.le) (by positivity)
    rw [← amp_eq hk]
    exact (mul_le_of_le_one_right (by positivity) hf).trans <|
      (pow_le_pow_left₀ hk.le hsmall 9).trans (le_add_of_nonneg_left (by positivity))


private def modes (x : D) : ℂ := spec (3/8) (x 0) * spec 0 (x 1) * spec 0 (x 2)
private def paired (n : ℕ) := ∫ x : D, (amp (N n)⁻¹ x : ℂ) * modes x
private def result := ∫ x : D, (gauss (x 0) : ℂ) * modes x

private lemma cont_modes : Continuous modes := by
  unfold modes
  fun_prop

private lemma dom_integrable :
    Integrable (fun x : D => ‖spec (3/8) (x 0)‖ *
      (envelope (x 1)*‖spec 0 (x 1)‖) * ‖spec 0 (x 2)‖) := by
  refine product_intble (b := fun v => envelope v * ‖spec 0 v‖) (spec (3/8)).integrable.norm ?_ (spec 0).integrable.norm
  have h1 := ((spec 0).integrable (μ := volume)).norm.const_mul ((1/4:ℝ)^(-(3/4):ℝ))
  have h2 := ((spec 0).integrable_pow_mul volume 9).const_mul (2^9:ℝ)
  apply (h1.add h2).congr
  filter_upwards with x
  change _ * ‖spec 0 x‖ + (2:ℝ)^9 * (‖x‖^9 * ‖spec 0 x‖) = _
  simp [envelope,Real.norm_eq_abs,mul_pow,add_mul,mul_assoc]

private lemma physical_limit : Tendsto paired atTop (𝓝 result) := by
  unfold paired result
  refine tendsto_integral_of_dominated_convergence _ ?_ dom_integrable ?_ ?_
  · intro n
    have hd (x : D) := (denom_pos (inv_pos.mpr (N_pos n)) x).ne'
    have hden : Continuous (denom (N n)⁻¹) := by unfold denom; fun_prop
    have ham : Continuous (amp (N n)⁻¹) := by
      unfold amp
      apply (hden.rpow_const (fun x => Or.inl (hd x))).mul
      fun_prop (disch := first | exact hd _ | positivity)
    exact ((Complex.continuous_ofReal.comp ham).mul cont_modes).aestronglyMeasurable
  · intro n
    filter_upwards with x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (amp_nonneg (inv_pos.mpr (N_pos _)) _)]
    calc
      _ ≤ envelope (x 1)*‖modes x‖ :=
        mul_le_mul_of_nonneg_right (amp_le (N_pos _) _) (norm_nonneg _)
      _ = _ := by simp only [modes,norm_mul]; ring
  · filter_upwards with x
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (amp_lim x)).mul_const (modes x)

private lemma integral_spec_zero : (∫ s : ℝ, spec 0 s) = 1 := by
  have hi := (bumpS 0).continuous.fourierInv_fourier_eq (bumpS 0).integrable
    (show Integrable (𝓕 (bumpS 0 : ℝ → ℂ)) from (spec 0).integrable)
  have h := congrFun hi 0
  rw [Real.fourierInv_eq] at h
  simpa [show (spec 0 : ℝ → ℂ) = 𝓕 (bumpS 0 : ℝ → ℂ) from SchwartzMap.fourier_coe _, show (bumpS 0) 0 = 1 by
    change ((bump 0 0:ℝ):ℂ) = 1; rw [bump_center]; norm_num] using h

private def G (u : ℝ) : ℂ := Complex.exp (-Real.pi * (gamma:ℂ) * u^2)
private def decay (s : ℝ) := Real.exp (-(Real.pi / gamma) * s^2)
private def pref : ℂ := 1/(gamma : ℂ)^(1/2:ℂ)
private lemma G_real (x : ℝ) : G x = (gauss x : ℂ) := by
  unfold G gauss gamma
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  field_simp
private lemma ft_gauss : 𝓕 G = fun s : ℝ => pref * (decay s : ℂ) := by
  have h := fourier_gaussian_pi (b := (gamma:ℂ)) (by simpa using gamma_pos)
  change 𝓕 G = _ at h
  rw [h]
  funext s
  unfold pref decay
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

private lemma gauss_pair_ne : (∫ u : ℝ, (gauss u : ℂ)*spec (3/8) u) ≠ 0 := by
  have hg : Integrable G := by
    have hg := integrable_cexp_quadratic (b := (Real.pi:ℂ)*(gamma:ℂ))
      (by simpa using mul_pos Real.pi_pos gamma_pos) 0 0
    apply hg.congr
    filter_upwards with u
    unfold G
    simp only [zero_mul, add_zero]
    congr 1
    ring
  have flip : (∫ u : ℝ, (𝓕 G u) * bumpC (3/8) u) =
      ∫ u : ℝ, G u * spec (3/8) u := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hg ((bumpS (3/8)).integrable (μ := volume))
    simpa [spec_eq, smul_eq_mul] using! h
  simp_rw [← G_real, ← flip,ft_gauss]
  let f := fun u : ℝ => decay u * bump (3/8) u
  have hform : (fun u : ℝ => pref * (decay u:ℂ) * bumpC (3/8) u) =
      fun u => pref * (f u : ℂ) := by ext u; simp [f,bumpC,mul_assoc]
  rw [hform,integral_const_mul,integral_complex_ofReal]
  apply mul_ne_zero (by unfold pref; simp [Complex.cpow_eq_zero_iff, gamma_pos.ne'])
  apply Complex.ofReal_ne_zero.mpr
  have hc : Continuous f := by
    unfold f decay
    have hc := (bump (3/8)).continuous
    fun_prop
  have hs : HasCompactSupport f := (bump (3/8)).hasCompactSupport.mul_left
  apply (integral_pos_of_integrable_nonneg_nonzero (x := (3/8:ℝ)) hc
    (hc.integrable_of_hasCompactSupport hs) (fun u => mul_nonneg (Real.exp_pos _).le
      (bump (3/8)).nonneg) _).ne'
  simp [f,decay,bump_center]

private lemma result_ne : result ≠ 0 := by
  have p := product_int (fun u => (gauss u:ℂ)*spec (3/8) u) (spec 0) (spec 0)
  unfold result modes
  simpa [mul_assoc, integral_spec_zero] using
    (show (∫ x : D, (↑(gauss (x 0))*spec (3/8) (x 0)) * spec 0 (x 1) * spec 0 (x 2)) ≠ 0 by
      rw [p,integral_spec_zero, mul_one,mul_one]; exact gauss_pair_ne)


private lemma continuous_density : Continuous density := by
  have hd : Continuous fun x : E => 1+‖x‖^2 := by fun_prop
  have h0 (x : E) : 1+‖x‖^2 ≠ 0 := by positivity
  unfold density
  apply (hd.rpow_const (fun x => Or.inl (h0 x))).mul
  have co (i : Fin 3) : Continuous (fun x : E => x i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).continuous
  fun_prop (disch := first | exact h0 _ | positivity)

private lemma scaled_pair (n : ℕ) :
    paired n = ((N n : ℂ)^9) *
      ∫ x : E, (density x : ℂ) * 𝓕 (test ((N n)^5) ((N n)^6)) x := by
  let k := N n
  let q := k^5
  let a := k^6
  have hk := N_pos n
  have hq : 0 < q := by dsimp [q,k]; positivity
  have hq1 : 1 ≤ q := one_le_pow₀ (one_le_N _) 
  let f := fun x : E => (density x : ℂ) * 𝓕 (test q a) x
  have hs : HasCompactSupport (test q a) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 1)
      (fun x hx => by simpa using (annulus hq1 a hx).2)
  have hi : Integrable (test q a) := (smooth_test q a 0).continuous.integrable_of_hasCompactSupport hs
  have hft : Continuous (𝓕 (test q a)) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  have cv := change_vars hq a f ((Complex.continuous_ofReal.comp continuous_density).mul hft)
  let c : ℂ := (q:ℂ)⁻¹^2
  have hc : c ≠ 0 := by dsimp [c]; exact pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'))
  apply mul_left_cancel₀ hc
  change c * paired n = c * ((k:ℂ)^9 * ∫ x, f x)
  rw [mul_left_comm, ← cv]
  unfold paired
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [f]
  rw [ft_at hq, ← amp_eq (N_pos n), Complex.ofReal_mul, Complex.ofReal_pow]
  change c * ((k:ℂ)^9 * _ * modes x) = (k:ℂ)^9 * (_ * (c * modes x))
  ring

private lemma contradiction {g : E → ℂ} (C : ℝ)
    (hb : ∀ x : E, ‖x‖ ≤ 1 → ‖g x‖ * ‖x‖^(3/2:ℝ) ≤ C)
    (hw : ∀ φ : E → ℂ, (∀ m : ℕ, ContDiff ℝ m φ) →
      Function.support φ ⊆ Metric.closedBall (0:E) 1 →
      (∫ x : E, (density x:ℂ)*𝓕 φ x) = ∫ x : E, g x * φ x) : False := by
  let B := C/(1/4:ℝ)^(3/2:ℝ)*mass
  have hz : Tendsto paired atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => B*(N n)⁻¹)
    · intro n
      let k := N n
      have hk : 0 < k := N_pos n
      have hq : 1 ≤ k^5 := one_le_pow₀ (one_le_N _)
      have in_ball : Function.support (test (k^5) (k^6)) ⊆ Metric.closedBall (0:E) 1 :=
        fun x hx => by simpa using (annulus hq _ hx).2
      rw [scaled_pair n, hw _ (smooth_test _ _) in_ball, norm_mul, norm_pow,Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (N_pos _)]
      have bound := mul_le_mul_of_nonneg_left (packet_bound hb hq (k^6)) (show 0 ≤ k^9 by positivity)
      apply bound.trans_eq
      dsimp [B]
      change k^9 * (_ * ((k^5)⁻¹^2 * mass)) = _ * k⁻¹
      field_simp
    · simpa using inv_lim.const_mul B
  exact result_ne (tendsto_nhds_unique physical_limit hz)

end Packet

theorem OMA.solution : type_of% @OMA.S_mo_265987.main := by
  dsimp only
  intro h
  obtain ⟨C, _, ht⟩ := h (3/4) (by norm_num) (by norm_num)
  obtain ⟨g, _, hb, hw⟩ := ht Packet.tau Packet.tau_pos (by norm_num [Packet.tau])
  apply Packet.contradiction (g := g) C _ hw
  norm_num at hb ⊢
  exact hb

