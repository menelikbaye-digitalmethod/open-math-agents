import OMAStatements.S_mo_463146

open scoped NNReal
open MeasureTheory ProbabilityTheory

open OMA.S_mo_463146

private theorem diffusion_no_derivative (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (dX dW R : ℝ → E) (σ C : ℝ) (hσ : 0 < σ) (hC : 0 ≤ C)
    (H : ∀ h ∈ Set.Ioo (0:ℝ) 1, dX h = σ • dW h + R h ∧
      ‖dW h‖ = Real.sqrt h ∧ ‖R h‖ ≤ C*h) :
    ∀ K : ℝ, ∃ h ∈ Set.Ioo (0:ℝ) 1, K < ‖dX h‖/h := by
  intro K
  let a := max 0 K + C + σ + 1
  have ha : 0 < a := by dsimp [a]; linarith [le_max_left (0:ℝ) K]
  have hσa : σ < a := by dsimp [a]; linarith [le_max_left (0:ℝ) K]
  let h := (σ/a)^2
  have h1 : 0 < σ/a := div_pos hσ ha
  have h2 : σ/a < 1 := (div_lt_one ha).mpr hσa
  have hh : h ∈ Set.Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos h1, by dsimp [h]; nlinarith⟩
  obtain ⟨hx,hw,hr⟩ := H h hh
  have hh' : Real.sqrt h = σ/a := Real.sqrt_sq h1.le
  have hscale : σ * Real.sqrt h = h*a := by
    rw [hh']
    dsimp [h]
    field_simp
  have hbound : σ * Real.sqrt h ≤ ‖dX h‖ + C*h := by
    calc
      _ = ‖σ • dW h‖ := by rw [norm_smul, hw, Real.norm_eq_abs, abs_of_pos hσ]
      _ = ‖dX h - R h‖ := by rw [hx, add_sub_cancel_right]
      _ ≤ ‖dX h‖ + ‖R h‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add_right hr _
  refine ⟨h,hh,(lt_div_iff₀ hh.1).mpr ?_⟩
  rw [hscale] at hbound
  have hK : K < a-C := by dsimp [a]; linarith [le_max_right (0:ℝ) K]
  nlinarith [mul_lt_mul_of_pos_right hK hh.1]

private theorem moment_flux {p m v f : ℝ → ℝ} (θ D : ℝ)
    (hp : Differentiable ℝ p) (hm : Differentiable ℝ m)
    (hzero : ∀ x, θ*p x*(m x-x) = D*deriv p x)
    (hbalance : ∀ x, p x*f x = deriv (fun u ↦ θ*p u*(v u+m u*(m u-u)) -
      D*deriv (fun s ↦ p s*m s) u) x) :
    ∀ x, p x*f x = deriv (fun u ↦ θ*p u*v u-D*p u*deriv m u) x := by
  have H : (fun u ↦ θ*p u*(v u+m u*(m u-u)) -
        D*deriv (fun s ↦ p s*m s) u) =
      fun u ↦ θ*p u*v u-D*p u*deriv m u := by
    funext x
    rw [deriv_fun_mul (hp x) (hm x)]
    linear_combination m x * hzero x
  intro x
  rw [hbalance, H]

private noncomputable def slx (v x y : ℝ) : ℝ :=
  -x/5 + (2/5)*(y-phi x)/v

private noncomputable def slxx (v : ℝ) : ℝ :=
  -1/5 - (2/5)^2/v

private noncomputable def sly (v x y : ℝ) : ℝ :=
  -(y-phi x)/v

private theorem expo_dx (v x y : ℝ) :
    HasDerivAt (fun z ↦ exponent v z y) (slx v x y) x := by
  have h1 := ((hasDerivAt_id x).pow 2).div_const 10
  have h2 := (((hasDerivAt_const x y).sub ((hasDerivAt_id x).const_mul (2/5))).pow 2).div_const (2*v)
  unfold exponent slx
  convert h1.neg.sub h2 using 1 <;> try rfl
  simp [phi, div_eq_mul_inv, mul_inv_rev] <;> ring

private theorem expo_dy (v x y : ℝ) :
    HasDerivAt (fun z ↦ exponent v x z) (sly v x y) y := by
  have h := ((((hasDerivAt_id y).sub (hasDerivAt_const y (phi x))).pow 2).div_const (2*v))
  unfold exponent sly
  convert (hasDerivAt_const y (-(x^2/10))).sub h using 1 <;> try rfl
  simp [div_eq_mul_inv, mul_inv_rev] <;> ring

private theorem log_dx (v x y : ℝ) :
    HasDerivAt (fun z ↦ slx v z y) (slxx v) x := by
  have h1 := ((hasDerivAt_id x).neg).div_const 5
  have h2 := (((hasDerivAt_const x y).sub ((hasDerivAt_id x).const_mul (2/5))).const_mul (2/5)).div_const v
  unfold slx slxx
  convert h1.add h2 using 1 <;> try rfl
  simp [phi, div_eq_mul_inv, mul_inv_rev] <;> ring

private theorem density_dx (v : ℝ≥0) (x y : ℝ) :
    HasDerivAt (fun z ↦ density v z y) (density v x y * slx v x y) x := by
  unfold density
  convert (expo_dx v x y).exp.const_mul
    ((Real.sqrt (2*Real.pi*5))⁻¹ * (Real.sqrt (2*Real.pi*v))⁻¹) using 1 <;> try rfl
  ring

private theorem density_dy (v : ℝ≥0) (x y : ℝ) :
    HasDerivAt (fun z ↦ density v x z) (density v x y * sly v x y) y := by
  unfold density
  convert (expo_dy v x y).exp.const_mul
    ((Real.sqrt (2*Real.pi*5))⁻¹ * (Real.sqrt (2*Real.pi*v))⁻¹) using 1 <;> try rfl
  ring

private theorem density_dxx (v : ℝ≥0) (x y : ℝ) :
    deriv (fun z ↦ deriv (fun s ↦ density v s y) z) x =
      density v x y * ((slx v x y)^2 + slxx v) := by
  have h : (fun z ↦ deriv (fun s ↦ density v s y) z) =
      fun z ↦ density v z y * slx v z y := by
    funext z
    exact (density_dx v z y).deriv
  have hh := ((density_dx v x y).mul (log_dx v x y)).deriv
  change deriv (fun z ↦ density v z y * slx v z y) x =
    (density v x y * slx v x y) * slx v x y + density v x y * slxx v at hh
  rw [h, hh]
  ring

private theorem stationary_test (v : ℝ≥0) (a b : ℝ)
    (h : ∀ x y, 1-(y-x)*slx v x y+3*((slx v x y)^2+slxx v)+b-drift a b x y*sly v x y=0) :
    stationaryDensity v a b := by
  intro x y
  have hx := (((hasDerivAt_const x y).sub (hasDerivAt_id x)).mul (density_dx v x y)).deriv
  change deriv (fun z ↦ (y-z)*density v z y) x =
    (0-1)*density v x y + (y-x)*(density v x y * slx v x y) at hx
  have hy : HasDerivAt (fun z ↦ drift a b x z) (-b) y := by
    have H := (hasDerivAt_const y (a*x)).sub ((hasDerivAt_id y).const_mul b)
    change HasDerivAt (fun z ↦ drift a b x z) (0-b*1) y at H
    simpa using H
  have hg := (hy.mul (density_dy v x y)).deriv
  change deriv (fun z ↦ drift a b x z*density v x z) y =
    -b*density v x y + drift a b x y*(density v x y*sly v x y) at hg
  rw [hx, density_dxx, hg]
  linear_combination density v x y * h x y

private theorem density_gaussian (v : ℝ≥0) (x y : ℝ) :
    density v x y = gaussianPDFReal 0 5 x * gaussianPDFReal (phi x) v y := by
  unfold density exponent gaussianPDFReal
  rw [show -(x^2/10) = -(x-0)^2/(2*(↑(5:ℝ≥0):ℝ)) by norm_num; ring,
    sub_eq_add_neg, ← neg_div, Real.exp_add]
  push_cast
  ring

private theorem drift_mean (v : ℝ≥0) (a b x : ℝ) :
    conditionalDrift v a b x = a*x - b*phi x := by
  have hi : Integrable (fun y : ℝ ↦ y) (gaussianReal (phi x) v) :=
    (memLp_id_gaussianReal (μ := phi x) (v := v) 1).integrable (by norm_num)
  unfold conditionalDrift drift
  rw [integral_sub (integrable_const _) (hi.const_mul b), integral_const,
    integral_const_mul, integral_id_gaussianReal]
  simp

private theorem proposed_value (x : ℝ) : proposed x = -6*x/25 := by
  have hp : deriv phi = fun _ ↦ (2/5:ℝ) := by
    funext z
    unfold phi
    simpa using ((hasDerivAt_id z).const_mul (2/5:ℝ)).deriv
  rw [proposed, hp]
  simp [phi]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_463146.main := by
  refine ⟨diffusion_no_derivative, ?_, ?_, ?_, ?_, ?_⟩
  · intro p m v f θ D hp hm hz hb
    exact moment_flux θ D hp hm hz hb
  · apply stationary_test
    intro x y
    norm_num [slx, slxx, sly, drift, phi] <;> ring
  · apply stationary_test
    intro x y
    norm_num [slx, slxx, sly, drift, phi] <;> ring
  · intro v hv x
    refine ⟨density_gaussian v x, ?_, integral_id_gaussianReal⟩
    simp_rw [density_gaussian]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]
  · intro x
    rw [drift_mean, drift_mean, proposed_value]
    unfold phi
    constructor
    · ring
    · constructor <;> ring
