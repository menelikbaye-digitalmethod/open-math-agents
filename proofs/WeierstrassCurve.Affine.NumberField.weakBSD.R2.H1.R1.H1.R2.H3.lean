import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R2

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H1.R2.H3: hypothesis H3 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H1.R2
-- Credit: @lettucrisp
--
-- H3: the Mellin transform of the kernel is Γ(s)^d, for the kernel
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

noncomputable def K {n : ℕ} (t : ℝ) (u : Fin n → ℝ) : ℝ :=
  Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))

lemma K_pos {n : ℕ} (t : ℝ) (u : Fin n → ℝ) : 0 < K t u := Real.exp_pos _

lemma K_eq {n : ℕ} (t : ℝ) (u : Fin n → ℝ) :
    K t u = Real.exp (-(t * Real.exp (-(∑ i, u i)))) * ∏ i, Real.exp (-Real.exp (u i)) := by
  rw [K, neg_add, Real.exp_add, ← Real.exp_sum, Finset.sum_neg_distrib]


lemma K_continuous {n : ℕ} : Continuous (fun p : ℝ × (Fin n → ℝ) => K p.1 p.2) := by
  unfold K; fun_prop



lemma prod_gr_integrable (n : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    Integrable (fun u : Fin n → ℝ => ∏ i, gr σ (u i)) :=
  Integrable.fintype_prod (f := fun _ => gr σ) (fun _ => gr_integrable σ hσ)



lemma ofReal_exp_cpow (x : ℝ) (s : ℂ) : ((Real.exp x : ℝ) : ℂ) ^ s = Complex.exp (s * x) := by
  have hne : ((Real.exp x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
  ring_nf

/-- The inner integral in `t`, complex version. -/
lemma inner_t {n : ℕ} (s : ℂ) (hs : 0 < s.re) (u : Fin n → ℝ) :
    ∫ t in Ioi (0:ℝ), (t : ℂ) ^ (s - 1) * (K t u : ℂ) = Complex.Gamma s * ∏ i, gc s (u i) := by
  have hr : 0 < Real.exp (-(∑ i, u i)) := Real.exp_pos _
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr
  have hpt : ∀ t : ℝ, (t : ℂ) ^ (s - 1) * (K t u : ℂ) =
      ((t : ℂ) ^ (s - 1) * Complex.exp (-((Real.exp (-(∑ i, u i)) : ℝ) * (t : ℂ)))) *
        ((∏ i, Real.exp (-Real.exp (u i)) : ℝ) : ℂ) := by
    intro t
    rw [K_eq, Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    ring_nf
  simp_rw [hpt]
  rw [integral_mul_const, h]
  have h1 : (1 / ((Real.exp (-(∑ i, u i)) : ℝ) : ℂ)) = ((Real.exp (∑ i, u i) : ℝ) : ℂ) := by
    rw [Real.exp_neg, Complex.ofReal_inv, one_div, inv_inv]
  rw [h1, ofReal_exp_cpow, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  simp only [gc, Finset.prod_mul_distrib]
  push_cast
  ring

/-- The inner integral in `t`, real version. -/
lemma inner_t_real {n : ℕ} (σ : ℝ) (hσ : 0 < σ) (u : Fin n → ℝ) :
    ∫ t in Ioi (0:ℝ), t ^ (σ - 1) * K t u = Real.Gamma σ * ∏ i, gr σ (u i) := by
  have hr : 0 < Real.exp (-(∑ i, u i)) := Real.exp_pos _
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hσ hr
  have hpt : ∀ t : ℝ, t ^ (σ - 1) * K t u =
      (t ^ (σ - 1) * Real.exp (-(Real.exp (-(∑ i, u i)) * t))) *
        ∏ i, Real.exp (-Real.exp (u i)) := by
    intro t
    rw [K_eq]
    ring_nf
  simp_rw [hpt]
  rw [integral_mul_const, h]
  have h1 : 1 / Real.exp (-(∑ i, u i)) = Real.exp (∑ i, u i) := by
    rw [Real.exp_neg, one_div, inv_inv]
  rw [h1, ← Real.exp_mul, Finset.sum_mul, Real.exp_sum]
  simp only [gr, Finset.prod_mul_distrib]
  rw [show (fun i => Real.exp (u i * σ)) = (fun i => Real.exp (σ * u i)) by
    funext i; ring_nf]
  ring

lemma inner_integrable {n : ℕ} (σ : ℝ) (hσ : 0 < σ) (u : Fin n → ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * K t u) (Ioi 0) := by
  have hr : 0 < Real.exp (-(∑ i, u i)) := Real.exp_pos _
  have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := σ - 1) (p := 1) (by linarith) one_pos
    hr).mul_const (∏ i, Real.exp (-Real.exp (u i)))
  refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
  simp only [K_eq, Real.rpow_one, neg_mul]
  ring

lemma F_measurable {n : ℕ} (s : ℂ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => (p.1 : ℂ) ^ (s - 1) * (K p.1 p.2 : ℂ)) := by
  have h1 : Measurable (fun p : ℝ × (Fin n → ℝ) => (p.1 : ℂ) ^ (s - 1)) :=
    (Complex.measurable_ofReal.comp measurable_fst).pow_const _
  have h2 : Measurable (fun p : ℝ × (Fin n → ℝ) => (K p.1 p.2 : ℂ)) :=
    Complex.measurable_ofReal.comp K_continuous.measurable
  exact h1.mul h2

lemma norm_F {n : ℕ} (s : ℂ) (t : ℝ) (ht : 0 < t) (u : Fin n → ℝ) :
    ‖(t : ℂ) ^ (s - 1) * (K t u : ℂ)‖ = t ^ (s.re - 1) * K t u := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (K_pos t u)]
  simp

lemma F_integrable {n : ℕ} (s : ℂ) (hs : 0 < s.re) :
    Integrable (fun p : ℝ × (Fin n → ℝ) => (p.1 : ℂ) ^ (s - 1) * (K p.1 p.2 : ℂ))
      ((volume.restrict (Ioi 0)).prod volume) := by
  rw [integrable_prod_iff' (F_measurable s).aestronglyMeasurable]
  constructor
  · refine ae_of_all _ (fun u => ?_)
    refine (inner_integrable s.re hs u).mono'
      ((F_measurable s).comp measurable_prodMk_right).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => ?_))
    rw [norm_F s t ht u]
  · have heq : (fun u : Fin n → ℝ => ∫ t in Ioi (0:ℝ), ‖(t : ℂ) ^ (s - 1) * (K t u : ℂ)‖) =
        fun u => Real.Gamma s.re * ∏ i, gr s.re (u i) := by
      funext u
      rw [← inner_t_real s.re hs u]
      exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => norm_F s t ht u)
    rw [heq]
    exact (prod_gr_integrable n s.re hs).const_mul _

lemma W_hasMellin (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    HasMellin (fun t : ℝ => ((∫ u : Fin n → ℝ, K t u : ℝ) : ℂ)) s (Complex.Gamma s ^ (n + 1)) := by
  have hF := F_integrable (n := n) s hs
  have hpt : ∀ t : ℝ, (t : ℂ) ^ (s - 1) • ((∫ u : Fin n → ℝ, K t u : ℝ) : ℂ) =
      ∫ u : Fin n → ℝ, (t : ℂ) ^ (s - 1) * (K t u : ℂ) := by
    intro t
    rw [smul_eq_mul, ← integral_complex_ofReal, integral_const_mul]
  refine ⟨?_, ?_⟩
  · show IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((∫ u : Fin n → ℝ, K t u : ℝ) : ℂ)) (Ioi 0)
    simp_rw [hpt]
    exact hF.integral_prod_left
  · show ∫ t in Ioi (0:ℝ), (t : ℂ) ^ (s - 1) • ((∫ u : Fin n → ℝ, K t u : ℝ) : ℂ) = _
    simp_rw [hpt]
    rw [integral_integral_swap hF]
    simp_rw [inner_t s hs]
    rw [integral_const_mul, integral_fintype_prod_volume_eq_pow (gc s),
      (gc_integrable_and_integral s hs).2, Fintype.card_fin, pow_succ]
    ring

end OMA.KernelW

open OMA.KernelW in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R2.H3 := by
  intro d hd W s hs
  have h := W_hasMellin (d - 1) s hs
  rw [Nat.sub_add_cancel hd] at h
  exact h
