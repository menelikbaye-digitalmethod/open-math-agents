import OMAStatements.S_mo_206202

/- Crux. For every smooth compactly supported χ : Euclidean 1 → ℂ with
χ = 1 on the closed ball of radius 1 and χ = 0 outside the open ball of
radius 2, there exists C : ℝ with C ≥ 0 such that for every m N : ℕ,
‖J^(1/2) (∑ j < N, χ(4^(m+j) • ·))‖₂² ≤ C * N.
The induction also bounds the H¹ norm of the running sum by a constant
times 2^(m+N), using Plancherel to put J¹ on the earlier running sum
and J⁰ on the newly added cutoff in the cross term. -/

open OMA.S_mo_206202 MeasureTheory TopologicalSpace Set Filter
open scoped Distributions SchwartzMap FourierTransform LineDeriv InnerProductSpace Topology ContDiff
open scoped ComplexConjugate

noncomputable section

private abbrev E := Euclidean 1
private abbrev S := 𝓢(E, ℂ)
private abbrev L := AmbientL2 1

private def weight (s : ℝ) (x : E) : ℝ := (1 + ‖x‖ ^ 2) ^ (s / 2)

private theorem weight_growth (s : ℝ) : (weight s).HasTemperateGrowth :=
  Function.hasTemperateGrowth_one_add_norm_sq_rpow E (s / 2)

private def symbol (s : ℝ) (x : E) : ℂ := (weight s x : ℂ)

private theorem symbol_growth (s : ℝ) : (symbol s).HasTemperateGrowth :=
  Function.HasTemperateGrowth.comp Complex.ofRealCLM.hasTemperateGrowth (weight_growth s)

private def J (s : ℝ) : S →L[ℂ] S :=
  SchwartzMap.fourierMultiplierCLM ℂ (symbol s)

private def l2 : S →L[ℂ] L := SchwartzMap.toLpCLM ℂ ℂ 2 volume

private def rep (s : ℝ) : S →L[ℂ] L := l2.comp (J s)

set_option maxHeartbeats 600000 in
private theorem from_rep (s : ℝ) (f : S) : fromL2 s (rep s f) = (f : 𝓢'(E, ℂ)) := by
  have h : TemperedDistribution.besselPotential E ℂ s (f : 𝓢'(E, ℂ)) =
      (rep s f : 𝓢'(E, ℂ)) := by
    simp only [rep, ContinuousLinearMap.comp_apply, l2, SchwartzMap.toLpCLM_apply,
      Lp.toTemperedDistribution_toLp_eq]
    exact TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
      (symbol_growth s) f
  simpa only [fromL2, ContinuousLinearMap.comp_apply, Lp.toTemperedDistributionCLM_apply] using
    (TemperedDistribution.besselPotential_neg_apply_eq_iff s _ _).2 h

private theorem class_le {Ω : Opens E} (s : ℝ) (f : 𝓓(Ω, ℂ))
    (F : S) (hF : ∀ x ∈ (Ω : Set E), f x = F x) :
    ‖testClass s f‖ ≤ ‖rep s F‖ := by
  let u : L := Classical.choose ((testSchwartz f).memSobolev (s := s) (p := 2))
  have hu : fromL2 s u = (testSchwartz f : 𝓢'(E, ℂ)) :=
    (TemperedDistribution.besselPotential_neg_apply_eq_iff s
      (u : 𝓢'(E, ℂ)) (testSchwartz f : 𝓢'(E, ℂ))).2
      (Classical.choose_spec ((testSchwartz f).memSobolev (s := s) (p := 2)))
  have heq : testClass s f = Submodule.Quotient.mk (rep s F) := by
    change Submodule.Quotient.mk u = _
    rw [Submodule.Quotient.eq, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      map_sub, sub_eq_zero]
    funext g
    change fromL2 s u (testSchwartz g) = fromL2 s (rep s F) (testSchwartz g)
    rw [hu, from_rep, SchwartzMap.coe_apply, SchwartzMap.coe_apply]
    congr 1
    funext x
    change g x • f x = g x • F x
    by_cases hx : x ∈ (Ω : Set E)
    · rw [hF x hx]
    · have hg : g x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (g.tsupport_subset h))
      simp [hg]
  rw [heq]
  exact Submodule.Quotient.norm_mk_le _ _

private theorem fourier_J (s : ℝ) (f : S) (x : E) :
    𝓕 (J s f) x = (weight s x : ℂ) * 𝓕 f x := by
  simp [J, SchwartzMap.fourierMultiplierCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply (symbol_growth s), symbol]

private theorem inner_rep (s t : ℝ) (f g : S) :
    inner ℂ (rep s f) (rep t g) = inner ℂ (l2 f) (rep (s + t) g) := by
  change inner ℂ ((J s f).toLp 2) ((J t g).toLp 2) =
    inner ℂ (f.toLp 2) ((J (s+t) g).toLp 2)
  rw [← SchwartzMap.inner_fourier_toL2_eq (J s f) (J t g),
    ← SchwartzMap.inner_fourier_toL2_eq f (J (s + t) g)]
  simp only [SchwartzMap.inner_toL2_toL2_eq, fourier_J]
  congr 1
  funext x
  have hw : weight s x * weight t x = weight (s + t) x := by
    unfold weight
    rw [← Real.rpow_add (by positivity), add_div]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← hw, Complex.ofReal_mul]
  ring

private theorem norm_rep_le (s t : ℝ) (f g : S) :
    (inner ℂ (rep s f) (rep t g)).re ≤ ‖l2 f‖ * ‖rep (s + t) g‖ := by
  rw [inner_rep]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

private theorem half_block (V : ℕ → S) (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (h0 : ∀ j, ‖l2 (V j)‖ ≤ A / 2 ^ j)
    (h1 : ∀ j, ‖rep 1 (V j)‖ ≤ D * 2 ^ j)
    (m N : ℕ) :
    let U := ∑ j ∈ Finset.range N, V (m+j)
    ‖rep 1 U‖ ≤ D * 2 ^ (m+N) ∧
      ‖rep (1/2) U‖ ^ 2 ≤ 3 * A * D * N := by
  induction N with
  | zero => simp [hD]
  | succ N ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ]
    have hp : 0 < (2 : ℝ) ^ (m + N) := by positivity
    have hstep (W : S) (hW : ‖rep 1 W‖ ≤ D * 2 ^ (m+N)) :
        (inner ℂ (rep (1/2) (V (m+N))) (rep (1/2) W)).re ≤ A * D := by
      calc
        _ ≤ ‖l2 (V (m+N))‖ * ‖rep 1 W‖ := by
          convert norm_rep_le (1/2) (1/2) (V (m+N)) W using 2
          norm_num
        _ ≤ (A / 2 ^ (m+N)) * (D * 2 ^ (m+N)) :=
          mul_le_mul (h0 _) hW (norm_nonneg _) (by positivity)
        _ = A * D := by field_simp
    constructor
    · rw [map_add, show m + (N + 1) = (m + N) + 1 by omega, pow_succ]
      exact (norm_add_le _ _).trans (by linarith [ih.1, h1 (m+N)])
    · rw [add_comm, map_add, @norm_add_sq ℂ, Nat.cast_succ]
      have hd := hstep (V (m+N)) (h1 _)
      change RCLike.re (K := ℂ) (inner ℂ _ _) ≤ _ at hd
      rw [← norm_sq_eq_re_inner (𝕜 := ℂ)] at hd
      have hc := hstep _ ih.1
      change _ + 2 * (inner ℂ _ _).re + _ ≤ _
      linarith [ih.2]

private def coord : E ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)

private theorem coord_apply (x : E) : coord x = x 0 := rfl

private theorem coord_norm (x : E) : ‖coord x‖ = ‖x‖ := by
  apply le_antisymm <;> apply le_of_sq_le_sq <;> try positivity
  all_goals simp [EuclideanSpace.real_norm_sq_eq, coord_apply, Real.norm_eq_abs]

private def axis : E ≃ₗᵢ[ℝ] ℝ :=
  ⟨coord.toLinearEquiv, coord_norm⟩

private def dir : E := coord.symm 1

private theorem coord_inner (x : E) : inner ℝ x dir = coord x := by
  rw [← axis.inner_map_map x dir]
  change inner ℝ (coord x) (coord (coord.symm 1)) = _
  simp [RCLike.inner_apply]

private def derivative (f : S) : S := ∂_{dir} f

private def derivativeFactor : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem derivativeFactor_pos : 0 < ‖derivativeFactor‖ := by
  simp [derivativeFactor, Real.pi_pos, abs_of_pos Real.pi_pos]

private theorem fourier_derivative (f : S) (x : E) :
    𝓕 (derivative f) x = derivativeFactor * (coord x : ℂ) * 𝓕 f x := by
  rw [derivative, SchwartzMap.fourier_lineDerivOp_eq]
  simp [SchwartzMap.smulLeftCLM_apply_apply coord.hasTemperateGrowth, coord_inner,
    derivativeFactor, mul_assoc]

private theorem l2_sq (f : S) : ‖l2 f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h := SchwartzMap.norm_toLp' (f := f) (p := 2) (μ := volume) (by norm_num) (by norm_num)
  norm_num [Real.rpow_two] at h
  change ‖f.toLp 2 volume‖ ^ 2 = _
  rw [h, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => by positivity)]

private theorem integrable_sq (f : S) : Integrable (fun x => ‖f x‖ ^ 2) :=
  (f.memLp 2 volume).integrable_norm_pow (by decide)

private theorem weight_sq (x : E) : weight 1 x ^ 2 = 1 + ‖x‖ ^ 2 := by
  unfold weight
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem norm_one_sq (f : S) :
    ‖rep 1 f‖ ^ 2 = ‖l2 f‖ ^ 2 + ‖derivativeFactor‖⁻¹ ^ 2 * ‖l2 (derivative f)‖ ^ 2 := by
  change ‖l2 (J 1 f)‖ ^ 2 = _
  simp only [l2_sq]
  rw [← SchwartzMap.integral_norm_sq_fourier (J 1 f),
    ← SchwartzMap.integral_norm_sq_fourier f,
    ← SchwartzMap.integral_norm_sq_fourier (derivative f)]
  rw [← integral_const_mul,
    ← integral_add (integrable_sq (𝓕 f)) ((integrable_sq (𝓕 (derivative f))).const_mul _)]
  congr 1
  funext x
  rw [fourier_J, fourier_derivative]
  simp only [norm_mul, Complex.norm_real, mul_pow, coord_norm]
  rw [Real.norm_eq_abs (weight 1 x), sq_abs, weight_sq]
  have hc := derivativeFactor_pos.ne'
  field_simp

private theorem norm_one_le (f : S) :
    ‖rep 1 f‖ ≤ ‖l2 f‖ + ‖derivativeFactor‖⁻¹ * ‖l2 (derivative f)‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_one_sq]
  have h : 0 ≤ ‖l2 f‖ * (‖derivativeFactor‖⁻¹ * ‖l2 (derivative f)‖) := by positivity
  nlinarith only [h]

private theorem cancel_J (f : S) : J 1 (J (-1) f) = f := by
  apply (FourierTransform.fourierCLE ℂ S).injective
  ext x
  simp only [FourierTransform.fourierCLE_apply, fourier_J]
  rw [← mul_assoc, ← Complex.ofReal_mul]
  have hw : weight 1 x * weight (-1) x = 1 := by
    unfold weight
    rw [← Real.rpow_add (by positivity)]
    norm_num
  simp [hw]

private theorem derivative_J (s : ℝ) (f : S) : derivative (J s f) = J s (derivative f) := by
  apply (FourierTransform.fourierCLE ℂ S).injective
  ext x
  simp only [FourierTransform.fourierCLE_apply, fourier_J, fourier_derivative]
  ring

private theorem norm_neg_one_derivative (f : S) :
    ‖rep (-1) (derivative f)‖ ≤ ‖derivativeFactor‖ * ‖l2 f‖ := by
  have h := norm_one_sq (J (-1) f)
  change ‖l2 (J 1 (J (-1) f))‖ ^ 2 = _ at h
  rw [cancel_J, derivative_J] at h
  change ‖l2 f‖ ^ 2 = ‖l2 (J (-1) f)‖ ^ 2 +
    ‖derivativeFactor‖⁻¹ ^ 2 * ‖rep (-1) (derivative f)‖ ^ 2 at h
  have hs : ‖rep (-1) (derivative f)‖ ^ 2 ≤ (‖derivativeFactor‖ * ‖l2 f‖) ^ 2 := by
    have ht : ‖derivativeFactor‖⁻¹ ^ 2 * ‖rep (-1) (derivative f)‖ ^ 2 ≤ ‖l2 f‖ ^ 2 :=
      h.ge.trans' (le_add_of_nonneg_left (sq_nonneg _))
    have hu := mul_le_mul_of_nonneg_left ht (sq_nonneg ‖derivativeFactor‖)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ derivativeFactor_pos.ne', one_pow, one_mul,
      ← mul_pow] at hu
  exact le_of_sq_le_sq hs (by positivity)

private def Ωplus : Opens E :=
  ⟨coord ⁻¹' Ioi 0, isOpen_Ioi.preimage coord.continuous⟩

private def scale (j : ℕ) : ℝ := 4 ^ j

private theorem scale_pos (j : ℕ) : 0 < scale j := by
  unfold scale
  positivity

private theorem scale_sq (j : ℕ) : scale j = ((2 : ℝ) ^ j) ^ 2 := by
  unfold scale
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private def scaleEquiv (j : ℕ) : E ≃L[ℝ] E :=
  (LinearEquiv.smulOfNeZero ℝ E (scale j) (scale_pos j).ne').toContinuousLinearEquiv

private def dilate (j : ℕ) (f : S) : S :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleEquiv j) f

private theorem dilate_apply (j : ℕ) (f : S) (x : E) :
    dilate j f x = f (scale j • x) := by
  rfl

private theorem compact_dilate (j : ℕ) (f : S) (hf : HasCompactSupport f) :
    HasCompactSupport (dilate j f) := by
  exact hf.comp_homeomorph (scaleEquiv j).toHomeomorph

private theorem l2_dilate (j : ℕ) (f : S) : ‖l2 (dilate j f)‖ = ‖l2 f‖ / 2 ^ j := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [l2_sq, div_pow, l2_sq]
  simp only [dilate_apply]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x => ‖f x‖ ^ 2) _
    (hR := (scale_pos j).le), finrank_euclideanSpace_fin, pow_one,
    smul_eq_mul, scale_sq, div_eq_mul_inv, mul_comm]

private theorem derivative_dilate (j : ℕ) (f : S) :
    derivative (dilate j f) = scale j • dilate j (derivative f) := by
  change ∂_{dir} (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleEquiv j) f) = _
  rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
  change SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleEquiv j)
    (∂_{scale j • dir} f) = _
  rw [LineDeriv.lineDerivOp_left_smul, ContinuousLinearMap.map_smul_of_tower]
  rfl

private theorem l2_derivative_dilate (j : ℕ) (f : S) :
    ‖l2 (derivative (dilate j f))‖ = ‖l2 (derivative f)‖ * 2 ^ j := by
  rw [derivative_dilate, ContinuousLinearMap.map_smul_of_tower, norm_smul, l2_dilate,
    Real.norm_eq_abs, abs_of_pos (scale_pos j), scale_sq]
  have h : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp

private theorem norm_one_dilate (j : ℕ) (f : S) :
    ‖rep 1 (dilate j f)‖ ≤ (‖l2 f‖ + ‖derivativeFactor‖⁻¹ * ‖l2 (derivative f)‖) * 2 ^ j := by
  have h : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hz : 0 < (2 : ℝ) ^ j := by positivity
  refine (norm_one_le _).trans ?_
  rw [l2_dilate, l2_derivative_dilate, add_mul, mul_assoc]
  gcongr
  rw [div_le_iff₀ hz]
  calc
    ‖l2 f‖ = ‖l2 f‖ * (1 * 1) := by ring
    _ ≤ _ := by rw [mul_assoc]; gcongr

private theorem norm_neg_half_dilate_derivative (j : ℕ) (f : S) :
    ‖rep (-(1/2)) (derivative (dilate j f))‖ ≤
      Real.sqrt (‖l2 (derivative f)‖ * (‖derivativeFactor‖ * ‖l2 f‖)) := by
  let g := derivative (dilate j f)
  have h := norm_rep_le (-(1/2)) (-(1/2)) g g
  change RCLike.re (K := ℂ) (inner ℂ _ _) ≤ _ at h
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ), show (-(1/2) : ℝ) + -(1/2) = -1 by norm_num] at h
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  refine h.trans ((mul_le_mul_of_nonneg_left (norm_neg_one_derivative _) (norm_nonneg _)).trans ?_)
  dsimp only [g]
  rw [l2_dilate, l2_derivative_dilate]
  apply le_of_eq
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp
  <;> ring

private def bump : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩

private theorem bumpCompact : HasCompactSupport (fun x => (bump x : ℂ)) :=
  bump.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero

private def cutoff : S :=
  bumpCompact.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bump.contDiff)

private theorem cutoff_one {x : E} (h : ‖x‖ ≤ 1) : cutoff x = 1 := by
  change (bump x : ℂ) = 1
  rw [bump.one_of_mem_closedBall (by simpa [bump, Metric.mem_closedBall, dist_zero_right])]
  norm_num

private theorem cutoff_zero {x : E} (h : 2 ≤ ‖x‖) : cutoff x = 0 := by
  change (bump x : ℂ) = 0
  rw [bump.zero_of_le_dist (by simpa [bump, dist_zero_right])]
  norm_num

private theorem scale_mono {j k : ℕ} (h : j ≤ k) : scale j ≤ scale k :=
  pow_le_pow_right₀ (by norm_num) h

private theorem scale_succ (j : ℕ) : scale (j+1) = scale j * 4 := pow_succ _ _

private theorem cutoff_dilate_one (j : ℕ) {x : E}
    (h : scale j * ‖x‖ ≤ 1) : dilate j cutoff x = 1 := by
  rw [dilate_apply]
  apply cutoff_one
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos j)]

private theorem cutoff_dilate_zero (j : ℕ) {x : E}
    (h : 2 ≤ scale j * ‖x‖) : dilate j cutoff x = 0 := by
  rw [dilate_apply]
  apply cutoff_zero
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos j)]

private theorem derivative_zero_of_eventuallyEq {f : S} {x : E} {c : ℂ}
    (h : (f : E → ℂ) =ᶠ[𝓝 x] fun _ => c) : derivative f x = 0 := by
  rw [derivative, SchwartzMap.lineDerivOp_apply_eq_fderiv, h.fderiv_eq (𝕜 := ℝ)]
  simp

private theorem derivative_dilate_zero_inside (j : ℕ) {x : E}
    (h : scale j * ‖x‖ < 1) : derivative (dilate j cutoff) x = 0 := by
  apply derivative_zero_of_eventuallyEq (c := 1)
  have ho : IsOpen {y : E | scale j * ‖y‖ < 1} :=
    isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  exact (ho.eventually_mem h).mono fun y hy => cutoff_dilate_one j (le_of_lt hy)

private theorem derivative_dilate_zero_outside (j : ℕ) {x : E}
    (h : 2 < scale j * ‖x‖) : derivative (dilate j cutoff) x = 0 := by
  apply derivative_zero_of_eventuallyEq (c := 0)
  have ho : IsOpen {y : E | 2 < scale j * ‖y‖} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_norm)
  exact (ho.eventually_mem h).mono fun y hy => cutoff_dilate_zero j (le_of_lt hy)

private def block (m N : ℕ) : S := ∑ j ∈ Finset.range N, dilate (m+j) cutoff

private theorem block_compact (m N : ℕ) : HasCompactSupport (block m N) := by
  induction N with
  | zero =>
    rw [block, Finset.range_zero, Finset.sum_empty]
    change HasCompactSupport (0 : E → ℂ)
    exact HasCompactSupport.zero
  | succ N ih =>
    unfold block at ⊢
    rw [Finset.sum_range_succ]
    exact ih.add (compact_dilate _ _ bumpCompact)

private theorem block_const (m N : ℕ) (x : E) (c : ℂ)
    (h : ∀ j < N, dilate (m+j) cutoff x = c) : block m N x = N • c := by
  simp only [block, sum_apply]
  rw [Finset.sum_congr rfl (fun j hj => h j (Finset.mem_range.mp hj))]
  simp

private def positiveExtension (N : ℕ) : S := block 0 N - block (N+1) N

private def negativeExtension (N : ℕ) : S := derivative (dilate N cutoff)

private theorem positive_compact (N : ℕ) : HasCompactSupport (positiveExtension N) :=
  (block_compact _ _).sub (block_compact _ _)

private theorem negative_compact (N : ℕ) : HasCompactSupport (negativeExtension N) :=
  (compact_dilate _ _ bumpCompact).of_isClosed_subset (isClosed_tsupport _)
    (SchwartzMap.tsupport_lineDerivOp_subset dir _)

private theorem positive_near_zero (N : ℕ) (x : E)
    (hx : ‖x‖ < (scale (N+1+N))⁻¹) : positiveExtension N x = 0 := by
  have h (j : ℕ) (hj : j ≤ N+1+N) : dilate j cutoff x = 1 := by
    apply cutoff_dilate_one
    calc
      _ ≤ scale (N+1+N) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (scale_mono hj) (norm_nonneg _)
      _ ≤ scale (N+1+N) * (scale (N+1+N))⁻¹ :=
        mul_le_mul_of_nonneg_left hx.le (scale_pos _).le
      _ = 1 := mul_inv_cancel₀ (scale_pos _).ne'
  change block 0 N x - block (N+1) N x = 0
  rw [block_const 0 N x 1 (fun j hj => h _ (by omega)),
    block_const (N+1) N x 1 (fun j hj => h _ (by omega)), sub_self]

private theorem negative_near_zero (N : ℕ) (x : E)
    (hx : ‖x‖ < (scale N)⁻¹) : negativeExtension N x = 0 := by
  apply derivative_dilate_zero_inside
  calc
    _ < scale N * (scale N)⁻¹ := mul_lt_mul_of_pos_left hx (scale_pos N)
    _ = 1 := mul_inv_cancel₀ (scale_pos _).ne'

private def asTest (F : S) (hc : HasCompactSupport F)
    (δ : ℝ) (hδ : 0 < δ) (hz : ∀ x, ‖x‖ < δ → F x = 0) : 𝓓(Ωplus, ℂ) := by
  classical
  let U : Set E := Ωplus
  let f := U.indicator (F : E → ℂ)
  have hzero (x : E) (hx : coord x < δ) : f x = 0 := by
    by_cases hu : x ∈ U
    · rw [show f x = F x from indicator_of_mem hu _]
      apply hz
      rw [← coord_norm, Real.norm_eq_abs, abs_of_pos (show 0 < coord x from hu)]
      exact hx
    · exact indicator_of_notMem hu _
  have hs : Function.support f ⊆ tsupport F := by
    intro x hx
    apply subset_tsupport _
    apply Function.mem_support.mpr
    intro hz'
    by_cases hU : x ∈ U
    · exact hx ((indicator_of_mem hU _).trans hz')
    · exact hx (indicator_of_notMem hU _)
  have hs' : tsupport f ⊆ tsupport F := closure_minimal hs (isClosed_tsupport _)
  refine ⟨f, ?_, hc.of_isClosed_subset (isClosed_tsupport _) hs', ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · apply (F.smooth ⊤).contDiffAt.congr_of_eventuallyEq
      filter_upwards [Ωplus.isOpen.eventually_mem hx] with y hy
      exact indicator_of_mem hy _
    · have hx' : coord x < δ := (le_of_not_gt hx).trans_lt hδ
      apply (contDiff_const (c := (0 : ℂ))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt coord.continuous continuous_const).eventually_mem hx'] with y hy
      exact hzero y hy
  · have hsmall : Function.support f ⊆ coord ⁻¹' Ici δ := by
      intro x hx
      exact le_of_not_gt fun h => hx (hzero x h)
    have hsmall' := closure_minimal hsmall (isClosed_Ici.preimage coord.continuous)
    exact fun x hx => hδ.trans_le (hsmall' hx)

private theorem asTest_apply (F : S) (hc : HasCompactSupport F)
    (δ : ℝ) (hδ : 0 < δ) (hz : ∀ x, ‖x‖ < δ → F x = 0)
    (x : E) (hx : x ∈ (Ωplus : Set E)) : asTest F hc δ hδ hz x = F x := by
  classical
  exact indicator_of_mem hx _

private def positiveTest (N : ℕ) : 𝓓(Ωplus, ℂ) :=
  asTest (positiveExtension N) (positive_compact N) _ (inv_pos.mpr (scale_pos _))
    (positive_near_zero N)

private def negativeTest (N : ℕ) : 𝓓(Ωplus, ℂ) :=
  asTest (negativeExtension N) (negative_compact N) _ (inv_pos.mpr (scale_pos _))
    (negative_near_zero N)

private theorem positive_on_annulus (N : ℕ) (x : E)
    (h₁ : 1 ≤ scale N * ‖x‖) (h₂ : scale N * ‖x‖ ≤ 2) :
    positiveExtension N x = N := by
  have hwide (j : ℕ) (hj : j < N) : dilate (0+j) cutoff x = 1 := by
    apply cutoff_dilate_one
    rw [zero_add]
    have h := mul_le_mul_of_nonneg_right (scale_mono (show j+1 ≤ N by omega)) (norm_nonneg x)
    rw [scale_succ] at h
    nlinarith only [h, h₂]
  have hnarrow (j : ℕ) (_ : j < N) : dilate (N+1+j) cutoff x = 0 := by
    apply cutoff_dilate_zero
    have h := mul_le_mul_of_nonneg_right (scale_mono (show N+1 ≤ N+1+j by omega)) (norm_nonneg x)
    rw [scale_succ] at h
    nlinarith only [h, h₁]
  change block 0 N x - block (N+1) N x = _
  rw [block_const 0 N x 1 hwide, block_const (N+1) N x 0 hnarrow]
  simp [nsmul_eq_mul]

private theorem integral_negativeExtension (N : ℕ) :
    ∫ x in (Ωplus : Set E), negativeExtension N x = -1 := by
  let F := dilate N cutoff
  let q : ℝ → ℂ := F ∘ coord.symm
  have hq : ContDiff ℝ 1 q := (F.smooth 1).comp coord.symm.contDiff
  have hc : HasCompactSupport q :=
    (compact_dilate N cutoff bumpCompact).comp_homeomorph coord.symm.toHomeomorph
  have hq0 : q 0 = 1 := by
    change F (coord.symm 0) = 1
    rw [map_zero]
    exact cutoff_dilate_one N (by simp)
  have hd (x : E) : deriv q (coord x) = negativeExtension N x := by
    rw [← fderiv_apply_one_eq_deriv]
    change fderiv ℝ (F ∘ coord.symm) (coord x) 1 = _
    rw [fderiv_comp _ F.differentiableAt coord.symm.differentiableAt,
      ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply, negativeExtension, derivative,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rfl
  calc
    _ = ∫ x in (Ωplus : Set E), deriv q (coord x) := by
      simp only [hd]
    _ = ∫ t in Ioi 0, deriv q t :=
      axis.measurePreserving.setIntegral_preimage_emb
        axis.toHomeomorph.toMeasurableEquiv.measurableEmbedding (deriv q) (Ioi 0)
    _ = -1 := (HasCompactSupport.integral_Ioi_deriv_eq hq hc 0).trans (by rw [hq0])

private theorem pairing_tests (N : ℕ) :
    (∫ x in (Ωplus : Set E), positiveTest N x * star (negativeTest N x)) = -(N : ℂ) := by
  calc
    _ = ∫ x in (Ωplus : Set E), (N : ℂ) * star (negativeExtension N x) := by
      apply setIntegral_congr_fun Ωplus.isOpen.measurableSet
      intro x hx
      have hp : positiveTest N x = positiveExtension N x := asTest_apply _ _ _ _ _ x hx
      have hg : negativeTest N x = negativeExtension N x := asTest_apply _ _ _ _ _ x hx
      change positiveTest N x * star (negativeTest N x) = (N : ℂ) * star (negativeExtension N x)
      rw [hp, hg]
      by_cases h₁ : 1 ≤ scale N * ‖x‖
      · by_cases h₂ : scale N * ‖x‖ ≤ 2
        · rw [positive_on_annulus N x h₁ h₂]
        · rw [show negativeExtension N x = 0 from derivative_dilate_zero_outside N (lt_of_not_ge h₂)]
          simp
      · rw [show negativeExtension N x = 0 from derivative_dilate_zero_inside N (lt_of_not_ge h₁)]
        simp
    _ = _ := by
      rw [integral_const_mul]
      change (N : ℂ) * (∫ x in (Ωplus : Set E), conj (negativeExtension N x)) = _
      rw [integral_conj, integral_negativeExtension]
      simp

private theorem cutoff_counterexamples :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ N : ℕ,
      ∃ f g : 𝓓(Ωplus, ℂ),
        ‖testClass (1/2) f‖ ^ 2 ≤ A * N ∧
        ‖testClass (-(1/2)) g‖ ≤ D ∧
        ‖∫ x in (Ωplus : Set E), f x * star (g x)‖ = N := by
  let A := ‖l2 cutoff‖
  let D := A + ‖derivativeFactor‖⁻¹ * ‖l2 (derivative cutoff)‖
  let K := Real.sqrt (‖l2 (derivative cutoff)‖ * (‖derivativeFactor‖ * A))
  have hA : 0 ≤ A := norm_nonneg _
  have hD : 0 ≤ D := by dsimp [D, A]; positivity
  refine ⟨12 * A * D, K, by positivity, Real.sqrt_nonneg _, fun N => ?_⟩
  refine ⟨positiveTest N, negativeTest N, ?_, ?_, ?_⟩
  · have hblock (m : ℕ) : ‖rep (1/2) (block m N)‖ ^ 2 ≤ 3 * A * D * N :=
      (half_block (fun j => dilate j cutoff) A D hA hD
        (fun j => (l2_dilate j cutoff).le) (fun j => norm_one_dilate j cutoff) m N).2
    have hclass := class_le (1/2) (positiveTest N) (positiveExtension N)
      (asTest_apply _ _ _ _ _)
    have hf : ‖testClass (1/2) (positiveTest N)‖ ≤
        ‖rep (1/2) (block 0 N)‖ + ‖rep (1/2) (block (N+1) N)‖ := by
      apply hclass.trans
      rw [positiveExtension, map_sub]
      exact norm_sub_le _ _
    calc
      _ ≤ (‖rep (1/2) (block 0 N)‖ + ‖rep (1/2) (block (N+1) N)‖) ^ 2 := by
        gcongr
      _ ≤ 12 * A * D * N := by
        nlinarith only [hblock 0, hblock (N+1),
          sq_nonneg (‖rep (1/2) (block 0 N)‖ - ‖rep (1/2) (block (N+1) N)‖)]
  · exact (class_le _ (negativeTest N) (negativeExtension N) (asTest_apply _ _ _ _ _)).trans
      (norm_neg_half_dilate_derivative N cutoff)
  · rw [pairing_tests, norm_neg, Complex.norm_natCast]

private theorem pairing_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (B : X →L[ℂ] (Y →L⋆[ℂ] ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, ‖B x y‖ ≤ M * ‖x‖ * ‖y‖ := by
  refine ⟨‖B‖, B.opNorm_nonneg, fun x y => ?_⟩
  exact ((B x).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg _))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206202.main) := by
  intro h
  obtain ⟨B, hB⟩ := h 1 (1/2) Ωplus
  obtain ⟨M, hM, hboundB⟩ := pairing_bound B
  obtain ⟨A, D, hA, hD, hex⟩ := cutoff_counterexamples
  obtain ⟨N, hN⟩ := exists_nat_gt (M ^ 2 * D ^ 2 * A)
  have hn : (0 : ℝ) < N := (by positivity : 0 ≤ M ^ 2 * D ^ 2 * A).trans_lt hN
  obtain ⟨f, g, hf, hg, hfg⟩ := hex N
  have hbound : (N : ℝ) ≤ (M * D) * ‖testClass (1/2) f‖ := by
    rw [← hfg, ← hB]
    calc
      _ ≤ M * ‖testClass (1/2) f‖ * ‖testClass (-(1/2)) g‖ := hboundB _ _
      _ ≤ (M * ‖testClass (1/2) f‖) * D := by gcongr
      _ = _ := by ring
  have hp : (N : ℝ) ^ 2 ≤ (M ^ 2 * D ^ 2) * (A * N) := by
    calc
      _ ≤ ((M * D) * ‖testClass (1/2) f‖) ^ 2 := by gcongr
      _ = (M ^ 2 * D ^ 2) * ‖testClass (1/2) f‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have : (N : ℝ) * N ≤ (M ^ 2 * D ^ 2 * A) * N := by
    simpa only [pow_two, mul_assoc] using hp
  exact (not_le_of_gt hN) (le_of_mul_le_mul_right this hn)
