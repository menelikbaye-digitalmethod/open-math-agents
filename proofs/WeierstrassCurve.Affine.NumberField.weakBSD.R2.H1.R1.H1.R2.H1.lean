import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R2

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H1.R2.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H1.R2
-- Credit: @lettucrisp
--
-- H1: continuity of the kernel on (0, ∞), for the kernel
-- W_d(t) = ∫_{ℝ^(d-1)} exp(-(t e^(-Σ uᵢ) + Σ e^(uᵢ))) du.
-- Method: with n = d - 1 and g_s(x) = e^(sx) exp(-e^x), the substitution v = e^x gives
-- ∫ g_s = Γ(s). From e^(-y) ≤ σ^σ y^(-σ), the integrand is at most σ^σ t^(-σ) ∏ g_σ(uᵢ), a product
-- of integrable functions: this gives integrability, the decay and the domination for continuity.
-- For the Mellin transform, Fubini and ∫_0^∞ t^(s-1) e^(-λt) dt = λ^(-s) Γ(s) with λ = e^(-Σuᵢ)
-- reduce it to Γ(s) (∫ g_s)^n = Γ(s)^(n+1).

open MeasureTheory Set Filter Topology

namespace OMA.KernelW

/-- The real one-dimensional factor `e^{σx} exp(-e^x)`. -/
noncomputable def gr (σ : ℝ) (x : ℝ) : ℝ := Real.exp (σ * x) * Real.exp (-Real.exp x)

/-- The complex one-dimensional factor `e^{sx} exp(-e^x)`. -/
noncomputable def gc (s : ℂ) (x : ℝ) : ℂ := Complex.exp (s * x) * (Real.exp (-Real.exp x) : ℂ)

lemma cpow_exp_eq (x : ℝ) (s : ℂ) :
    ((Real.exp x : ℝ) : ℂ) ^ (s - 1) * (Real.exp x : ℂ) = Complex.exp (s * x) := by
  have hne : ((Real.exp x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  ring

lemma gc_eq (s : ℂ) (x : ℝ) :
    |Real.exp x| • (((Real.exp (-(Real.exp x)) : ℝ) : ℂ) * ((Real.exp x : ℝ) : ℂ) ^ (s - 1)) =
      gc s x := by
  rw [abs_of_pos (Real.exp_pos x), Complex.real_smul, gc]
  rw [show ((Real.exp x : ℝ) : ℂ) * (((Real.exp (-(Real.exp x)) : ℝ) : ℂ) *
      ((Real.exp x : ℝ) : ℂ) ^ (s - 1)) = (((Real.exp x : ℝ) : ℂ) ^ (s - 1) *
      (Real.exp x : ℂ)) * ((Real.exp (-(Real.exp x)) : ℝ) : ℂ) by ring, cpow_exp_eq]

lemma gc_integrable_and_integral (s : ℂ) (hs : 0 < s.re) :
    Integrable (gc s) ∧ ∫ x, gc s x = Complex.Gamma s := by
  have himg : Real.exp '' univ = Ioi 0 := by rw [image_univ, Real.range_exp]
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp x) univ x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  have hinj : InjOn Real.exp univ := Real.exp_injective.injOn
  let G : ℝ → ℂ := fun v => ((Real.exp (-v) : ℝ) : ℂ) * (v : ℂ) ^ (s - 1)
  have hG := Complex.GammaIntegral_convergent hs
  constructor
  · have := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd hinj G).mp
      (by rw [himg]; exact hG)
    rw [integrableOn_univ] at this
    exact this.congr (ae_of_all _ (fun x => gc_eq s x))
  · have := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hinj G
    rw [himg, setIntegral_univ] at this
    rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
    rw [this]
    exact (integral_congr_ae (ae_of_all _ (fun x => gc_eq s x))).symm

lemma norm_gc (σ : ℝ) (x : ℝ) : ‖gc σ x‖ = gr σ x := by
  rw [gc, gr, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  simp

lemma gr_integrable (σ : ℝ) (hσ : 0 < σ) : Integrable (gr σ) := by
  have h := (gc_integrable_and_integral σ (by simpa using hσ)).1.norm
  exact h.congr (ae_of_all _ (fun x => norm_gc σ x))

lemma gr_nonneg (σ x : ℝ) : 0 ≤ gr σ x := by unfold gr; positivity

/-- `e^{-y} ≤ σ^σ y^{-σ}` for `y, σ > 0`. -/
lemma exp_neg_le (σ y : ℝ) (hσ : 0 < σ) (hy : 0 < y) :
    Real.exp (-y) ≤ σ ^ σ * y ^ (-σ) := by
  have h1 : y / σ ≤ Real.exp (y / σ) := by
    have := Real.add_one_le_exp (y / σ); linarith
  have h2 : (y / σ) ^ σ ≤ Real.exp (y / σ) ^ σ :=
    Real.rpow_le_rpow (by positivity) h1 hσ.le
  rw [← Real.exp_mul, div_mul_cancel₀ y hσ.ne', Real.div_rpow hy.le hσ.le] at h2
  have hpos : 0 < y ^ σ / σ ^ σ := by positivity
  rw [Real.exp_neg, Real.rpow_neg hy.le]
  calc (Real.exp y)⁻¹ ≤ (y ^ σ / σ ^ σ)⁻¹ := inv_anti₀ hpos h2
    _ = σ ^ σ * (y ^ σ)⁻¹ := by rw [inv_div, div_eq_mul_inv]

/-- The kernel integrand. -/
noncomputable def K {n : ℕ} (t : ℝ) (u : Fin n → ℝ) : ℝ :=
  Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))

lemma K_pos {n : ℕ} (t : ℝ) (u : Fin n → ℝ) : 0 < K t u := Real.exp_pos _

lemma K_eq {n : ℕ} (t : ℝ) (u : Fin n → ℝ) :
    K t u = Real.exp (-(t * Real.exp (-(∑ i, u i)))) * ∏ i, Real.exp (-Real.exp (u i)) := by
  rw [K, neg_add, Real.exp_add, ← Real.exp_sum, Finset.sum_neg_distrib]

lemma K_le {n : ℕ} (σ t : ℝ) (hσ : 0 < σ) (ht : 0 < t) (u : Fin n → ℝ) :
    K t u ≤ σ ^ σ * t ^ (-σ) * ∏ i, gr σ (u i) := by
  rw [K_eq]
  have hy : 0 < t * Real.exp (-(∑ i, u i)) := mul_pos ht (Real.exp_pos _)
  have h := exp_neg_le σ _ hσ hy
  rw [Real.mul_rpow ht.le (Real.exp_pos _).le, ← Real.exp_mul] at h
  have hP : 0 ≤ ∏ i, Real.exp (-Real.exp (u i)) := Finset.prod_nonneg (fun i _ => by positivity)
  calc Real.exp (-(t * Real.exp (-(∑ i, u i)))) * ∏ i, Real.exp (-Real.exp (u i))
      ≤ σ ^ σ * (t ^ (-σ) * Real.exp (-(∑ i, u i) * -σ)) * ∏ i, Real.exp (-Real.exp (u i)) :=
        mul_le_mul_of_nonneg_right h hP
    _ = σ ^ σ * t ^ (-σ) * ∏ i, gr σ (u i) := by
        rw [show -(∑ i, u i) * -σ = ∑ i, σ * u i by rw [← Finset.mul_sum]; ring, Real.exp_sum]
        simp only [gr, Finset.prod_mul_distrib]
        ring

lemma K_cont_u {n : ℕ} (t : ℝ) : Continuous (fun u : Fin n → ℝ => K t u) := by
  unfold K; fun_prop

lemma K_cont_t {n : ℕ} (u : Fin n → ℝ) : Continuous (fun t : ℝ => K t u) := by
  unfold K; fun_prop

lemma prod_gr_integrable (n : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    Integrable (fun u : Fin n → ℝ => ∏ i, gr σ (u i)) :=
  Integrable.fintype_prod (f := fun _ => gr σ) (fun _ => gr_integrable σ hσ)

/-- Continuity of `W` on `(0, ∞)`. -/
lemma W_continuousOn (n : ℕ) :
    ContinuousOn (fun t : ℝ => ∫ u : Fin n → ℝ, K t u) (Ioi 0) := by
  intro t0 ht0
  have ht0' : 0 < t0 := ht0
  have hb : Integrable (fun u : Fin n → ℝ => (t0 / 2) ^ (-(1:ℝ)) * ∏ i, gr 1 (u i)) :=
    (prod_gr_integrable n 1 one_pos).const_mul _
  have hmeas : ∀ᶠ t in 𝓝 t0, AEStronglyMeasurable (fun u : Fin n → ℝ => K t u) volume :=
    Eventually.of_forall (fun t => (K_cont_u t).aestronglyMeasurable)
  have hbound : ∀ᶠ t in 𝓝 t0, ∀ᵐ u ∂(volume : Measure (Fin n → ℝ)),
      ‖K t u‖ ≤ (t0 / 2) ^ (-(1:ℝ)) * ∏ i, gr 1 (u i) := by
    filter_upwards [Ioi_mem_nhds (show t0 / 2 < t0 by linarith)] with t ht
    have ht' : t0 / 2 < t := ht
    refine ae_of_all _ (fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (K_pos t u)]
    have h := K_le 1 t one_pos (by linarith) u
    rw [Real.one_rpow, one_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg (fun i _ => gr_nonneg _ _)))
    exact Real.rpow_le_rpow_of_nonpos (by linarith) ht'.le (by norm_num)
  have hc : ∀ᵐ u ∂(volume : Measure (Fin n → ℝ)), ContinuousAt (fun t => K t u) t0 :=
    ae_of_all _ (fun u => (K_cont_t u).continuousAt)
  exact (continuousAt_of_dominated hmeas hbound hb hc).continuousWithinAt

end OMA.KernelW

open OMA.KernelW in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R2.H1 := by
  intro d _
  exact W_continuousOn (d - 1)
