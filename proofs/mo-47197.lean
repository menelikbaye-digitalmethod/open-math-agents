import OMAStatements.S_mo_47197

/-!
Proof for MathOverflow 47197.

Write `(1 + x^2)^(-1/2) = π^(-1/2) ∫ exp(-(1 + x^2) u^2) du` (`integral_gaussian`), swap the
integrals (Fubini, using the product bound `exp(-α x^2) exp(-u^2)`), and evaluate the inner
Gaussian Fourier transform with `integral_cexp_quadratic`:
`∫ exp(-(α + u^2) x^2 - i β x) dx = √(π / (α + u^2)) exp(-β^2 / (4 (α + u^2)))`.
This gives `∫ exp(-u^2) (α + u^2)^(-1/2) exp(-β^2 / (4 (α + u^2))) du`, and the substitution
`u = √α sinh θ` (`integral_image_eq_integral_abs_deriv_smul`) turns it into the stated formula.
-/

open OMA.S_mo_47197

namespace OMA.P_mo_47197

open Complex MeasureTheory

/-- The Gaussian-mixture kernel: `∫ G x u du = √π · integrand x`. -/
noncomputable def G (α β : ℝ) (x u : ℝ) : ℂ :=
  ((Real.exp (-(1 + x ^ 2) * u ^ 2) * Real.exp (-α * x ^ 2) : ℝ) : ℂ) * cexp (-(I * β * x))

/-- The integrand after the inner Gaussian Fourier transform. -/
noncomputable def h (α β : ℝ) (u : ℝ) : ℝ :=
  Real.exp (-u ^ 2) / Real.sqrt (α + u ^ 2) * Real.exp (-β ^ 2 / (4 * (α + u ^ 2)))

lemma norm_cexp_neg_I_mul (β x : ℝ) : ‖cexp (-(I * β * x))‖ = 1 := by
  rw [Complex.norm_exp]; simp

lemma rpow_neg_half_eq (x : ℝ) :
    (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt (Real.pi / (1 + x ^ 2)) / Real.sqrt Real.pi := by
  have h1 : 0 < 1 + x ^ 2 := by positivity
  rw [Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow, Real.sqrt_div' _ h1.le]
  have : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

lemma integral_G_u (α β x : ℝ) :
    ∫ u, G α β x u = (Real.sqrt Real.pi : ℂ) * integrand α β x := by
  unfold G integrand
  rw [integral_mul_const]
  have h1 : (∫ u : ℝ, ((Real.exp (-(1 + x ^ 2) * u ^ 2) * Real.exp (-α * x ^ 2) : ℝ) : ℂ)) =
      ((Real.sqrt (Real.pi / (1 + x ^ 2)) * Real.exp (-α * x ^ 2) : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_mul_const, integral_gaussian]
  rw [h1, rpow_neg_half_eq]
  have : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  push_cast
  field_simp

lemma integral_G_x {α : ℝ} (hα : 0 < α) (β u : ℝ) :
    ∫ x, G α β x u = ((Real.sqrt Real.pi * h α β u : ℝ) : ℂ) := by
  have hpos : 0 < α + u ^ 2 := by positivity
  have hG : ∀ x : ℝ, G α β x u = cexp (↑(-u ^ 2)) *
      cexp ((-((α : ℂ) + (u : ℂ) ^ 2)) * (x : ℂ) ^ 2 + (-(I * β)) * x + 0) := by
    intro x
    unfold G
    push_cast
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  simp_rw [hG]
  rw [integral_const_mul, integral_cexp_quadratic (by
    rw [show -((α : ℂ) + (u : ℂ) ^ 2) = ((-(α + u ^ 2) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
    linarith)]
  have h1 : ((Real.pi : ℂ) / -(-((α : ℂ) + (u : ℂ) ^ 2))) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (Real.pi / (α + u ^ 2)) : ℝ) : ℂ) := by
    rw [neg_neg, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  have h2 : (0 : ℂ) - (-(I * β)) ^ 2 / (4 * -((α : ℂ) + (u : ℂ) ^ 2)) =
      ((-β ^ 2 / (4 * (α + u ^ 2)) : ℝ) : ℂ) := by
    have : ((α : ℂ) + (u : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
    push_cast
    field_simp
    linear_combination (β : ℂ) ^ 2 * I_sq
  rw [h1, h2]
  unfold h
  rw [Real.sqrt_div' _ hpos.le]
  push_cast
  ring

lemma integral_h {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∫ u, h α β u = ∫ θ : ℝ, Real.exp (-α * Real.sinh θ ^ 2 - β ^ 2 / (4 * α * Real.cosh θ ^ 2)) := by
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  set f : ℝ → ℝ := fun θ => Real.sqrt α * Real.sinh θ with hf
  have himg : f '' Set.univ = Set.univ := by
    rw [Set.image_univ, Set.range_eq_univ]
    intro u
    obtain ⟨θ, hθ⟩ := Real.sinh_surjective (u / Real.sqrt α)
    exact ⟨θ, by simp only [hf, hθ]; field_simp⟩
  have hinj : Set.InjOn f Set.univ := fun a _ b _ hab =>
    Real.sinh_injective (mul_left_cancel₀ hsa.ne' hab)
  have key := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun θ _ => ((Real.hasDerivAt_sinh θ).const_mul (Real.sqrt α)).hasDerivWithinAt) hinj (h α β)
  rw [himg, Measure.restrict_univ] at key
  rw [key]
  congr 1
  funext θ
  have hc := Real.cosh_pos θ
  have hcs : Real.cosh θ ^ 2 = Real.sinh θ ^ 2 + 1 := Real.cosh_sq θ
  have hsq : α + (Real.sqrt α * Real.sinh θ) ^ 2 = α * Real.cosh θ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hα.le, hcs]; ring
  have hroot : Real.sqrt (α * Real.cosh θ ^ 2) = Real.sqrt α * Real.cosh θ := by
    rw [Real.sqrt_mul hα.le, Real.sqrt_sq hc.le]
  simp only [h, smul_eq_mul]
  rw [hsq, hroot, abs_of_pos (mul_pos hsa hc), mul_pow, Real.sq_sqrt hα.le]
  rw [show -α * Real.sinh θ ^ 2 - β ^ 2 / (4 * α * Real.cosh θ ^ 2) =
      -(α * Real.sinh θ ^ 2) + -β ^ 2 / (4 * (α * Real.cosh θ ^ 2)) by ring, Real.exp_add]
  field_simp

end OMA.P_mo_47197

open OMA.P_mo_47197 Complex MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_47197.main := by
  intro α β hα
  have hint : Integrable (integrand α β) := by
    refine (integrable_exp_neg_mul_sq hα).mono' ?_ (ae_of_all _ fun x => ?_)
    · unfold integrand; fun_prop
    · unfold integrand
      rw [norm_mul, norm_cexp_neg_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      have : (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg x]) (by norm_num)
      nlinarith [Real.exp_pos (-α * x ^ 2)]
  refine ⟨hint, ?_⟩
  have hGint : Integrable (Function.uncurry (G α β)) (volume.prod volume) := by
    have hb : Integrable (fun z : ℝ × ℝ => Real.exp (-α * z.1 ^ 2) * Real.exp (-1 * z.2 ^ 2))
        (volume.prod volume) :=
      (integrable_exp_neg_mul_sq hα).mul_prod (integrable_exp_neg_mul_sq one_pos)
    refine hb.mono' ?_ (ae_of_all _ fun z => ?_)
    · unfold Function.uncurry G; fun_prop
    · simp only [Function.uncurry, G]
      rw [norm_mul, norm_cexp_neg_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), mul_comm]
      gcongr
      nlinarith [sq_nonneg z.1, sq_nonneg z.2, mul_nonneg (sq_nonneg z.1) (sq_nonneg z.2)]
  have hsp : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hA : ∀ x, integrand α β x = ((Real.sqrt Real.pi : ℂ))⁻¹ * ∫ u, G α β x u := by
    intro x; rw [integral_G_u]; field_simp
  calc ∫ x, integrand α β x = ∫ x, ((Real.sqrt Real.pi : ℂ))⁻¹ * ∫ u, G α β x u := by
        simp_rw [hA]
    _ = ((Real.sqrt Real.pi : ℂ))⁻¹ * ∫ x, ∫ u, G α β x u := integral_const_mul _ _
    _ = ((Real.sqrt Real.pi : ℂ))⁻¹ * ∫ u, ∫ x, G α β x u := by
        rw [integral_integral_swap hGint]
    _ = ((Real.sqrt Real.pi : ℂ))⁻¹ * ∫ u, ((Real.sqrt Real.pi * h α β u : ℝ) : ℂ) := by
        simp_rw [integral_G_x hα]
    _ = ((∫ u, h α β u : ℝ) : ℂ) := by
        rw [integral_complex_ofReal, integral_const_mul]
        push_cast
        field_simp
    _ = _ := by rw [integral_h hα]
