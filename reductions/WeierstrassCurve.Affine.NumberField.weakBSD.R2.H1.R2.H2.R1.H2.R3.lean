import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1

/-!
# A scalar criterion for theta reciprocity

The logarithmic profile turns weight-two inversion into ordinary signed reflection.
Equality in the real correlation bound detects a single sign on the entire line.
When the energy is nonzero, its first moment determines the only possible center.
The two hypotheses concern the actual elliptic-curve profile.
-/

-- Credit: @saphitv
namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R3

open MeasureTheory

/-- Continuity and finite zeroth and first moments of the energy in logarithmic coordinates. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    let F := fun t : ℝ ↦ (Real.exp t : ℂ) * θ (Real.exp t)
    Continuous F ∧ Integrable (fun t : ℝ ↦ ‖F t‖^2) ∧
      Integrable (fun t : ℝ ↦ t * ‖F t‖^2)

/-- The real correlation with reflection about the energy centroid has full magnitude. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    let F := fun t : ℝ ↦ (Real.exp t : ℂ) * θ (Real.exp t)
    let S := ∫ t : ℝ, ‖F t‖^2
    let a := (∫ t : ℝ, t * ‖F t‖^2) / S
    (∫ t : ℝ, inner ℝ (F t) (F (2*a-t)))^2 = S^2

theorem theta_reflection_of_correlation_sq (F : ℝ → ℂ) (a : ℝ) (hf : Continuous F)
    (hi : Integrable (fun t : ℝ => ‖F t‖ ^ 2))
    (h : (∫ t : ℝ, inner ℝ (F t) (F (2 * a - t))) ^ 2 = (∫ t : ℝ, ‖F t‖ ^ 2) ^ 2) :
    (∀ t, F (2 * a - t) = F t) ∨ (∀ t, F (2 * a - t) = -F t) := by
  let R : ℝ → ℂ := fun t => F (2 * a - t)
  have hR : Continuous R := hf.comp (continuous_const.sub continuous_id)
  have hiR : Integrable (fun t => ‖R t‖ ^ 2) := hi.comp_sub_left (2 * a)
  have hRint : (∫ t, ‖R t‖ ^ 2) = ∫ t, ‖F t‖ ^ 2 :=
    integral_sub_left_eq_self (fun t => ‖F t‖ ^ 2) volume (2 * a)
  have rigid (G : ℝ → ℂ) (hG : Continuous G) (hiG : Integrable (fun t => ‖G t‖ ^ 2))
      (hGint : (∫ t, ‖G t‖ ^ 2) = ∫ t, ‖F t‖ ^ 2)
      (hc : (∫ t, inner ℝ (F t) (G t)) = ∫ t, ‖F t‖ ^ 2) (t : ℝ) : G t = F t := by
    have hcross : Integrable (fun x => inner ℝ (F x) (G x)) := by
      apply (hi.add hiG).mono' (hf.inner hG).aestronglyMeasurable
      filter_upwards [] with x
      change |inner ℝ (F x) (G x)| ≤ ‖F x‖ ^ 2 + ‖G x‖ ^ 2
      apply (abs_real_inner_le_norm _ _).trans
      nlinarith [sq_nonneg (‖F x‖ - ‖G x‖), sq_nonneg ‖F x‖, sq_nonneg ‖G x‖]
    have hdiff : Integrable (fun x => ‖F x - G x‖ ^ 2) := by
      simp_rw [norm_sub_sq_real]
      exact (hi.sub (hcross.const_mul 2)).add hiG
    have hzero : (∫ x, ‖F x - G x‖ ^ 2) = 0 := by
      simp_rw [norm_sub_sq_real]
      rw [integral_add (hi.sub' (hcross.const_mul 2)) hiG,
        integral_sub hi (hcross.const_mul 2), integral_const_mul, hc, hGint]
      ring
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hdiff).mp hzero
    have heq := Measure.eq_of_ae_eq hae ((hf.sub hG).norm.pow 2) continuous_zero
    have ht : ‖F t - G t‖ ^ 2 = 0 := congrFun heq t
    exact (sub_eq_zero.mp (norm_eq_zero.mp ((sq_eq_zero_iff).mp ht))).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hpos | hneg
  · exact Or.inl (rigid R hR hiR hRint hpos)
  · right
    have hiN : Integrable (fun t => ‖-R t‖ ^ 2) := by simpa only [norm_neg] using hiR
    have hNint : (∫ t, ‖-R t‖ ^ 2) = ∫ t, ‖F t‖ ^ 2 := by simpa only [norm_neg] using hRint
    have hcN : (∫ t, inner ℝ (F t) (-R t)) = ∫ t, ‖F t‖ ^ 2 := by
      simp_rw [inner_neg_right, integral_neg]
      change -(∫ t, inner ℝ (F t) (F (2 * a - t))) = ∫ t, ‖F t‖ ^ 2
      rw [hneg, neg_neg]
    intro t
    exact neg_eq_iff_eq_neg.mp (rigid (fun x => -R x) hR.neg hiN hNint hcN t)

/-- The energy-weighted mean equals every reflection center of the modulus. -/
theorem center_eq_of_reflection (F : ℝ → ℂ) (a : ℝ)
    (hi : Integrable (fun t : ℝ => ‖F t‖ ^ 2))
    (hm : Integrable (fun t : ℝ => t * ‖F t‖ ^ 2))
    (hs : (∫ t : ℝ, ‖F t‖ ^ 2) ≠ 0)
    (hr : ∀ t : ℝ, ‖F (2 * a - t)‖ = ‖F t‖) :
    (∫ t : ℝ, t * ‖F t‖ ^ 2) / (∫ t : ℝ, ‖F t‖ ^ 2) = a := by
  have href := integral_sub_left_eq_self (fun t : ℝ => t * ‖F t‖ ^ 2) volume (2 * a)
  simp only [hr, sub_mul] at href
  rw [integral_sub (hi.const_mul (2 * a)) hm, integral_const_mul] at href
  apply (div_eq_iff hs).2
  linarith

/-- With a finite first energy moment, the scalar test is also necessary. -/
theorem canonical_correlation_iff (F : ℝ → ℂ) (hf : Continuous F)
    (hi : Integrable (fun t : ℝ => ‖F t‖^2))
    (hm : Integrable (fun t : ℝ => t * ‖F t‖^2)) :
    let S := ∫ t : ℝ, ‖F t‖^2
    let a := (∫ t : ℝ, t * ‖F t‖^2) / S
    ((∫ t : ℝ, inner ℝ (F t) (F (2*a-t)))^2 = S^2) ↔
      ∃ b : ℝ, (∀ t, F (2*b-t) = F t) ∨ (∀ t, F (2*b-t) = -F t) := by
  dsimp only
  let S := ∫ t : ℝ, ‖F t‖^2
  let a := (∫ t : ℝ, t * ‖F t‖^2) / S
  constructor
  · exact fun h => ⟨a, theta_reflection_of_correlation_sq F a hf hi h⟩
  · rintro ⟨b, hb⟩
    by_cases hS : S = 0
    · have hae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall
          (fun t : ℝ => sq_nonneg ‖F t‖)) hi).mp hS
      have hz := Measure.eq_of_ae_eq hae (hf.norm.pow 2) continuous_zero
      have hF : ∀ t, F t = 0 := fun t =>
        norm_eq_zero.mp (sq_eq_zero_iff.mp (show ‖F t‖ ^ 2 = 0 from congrFun hz t))
      simp [hF]
    · have hn (t : ℝ) : ‖F (2*b-t)‖ = ‖F t‖ := by
        rcases hb with h | h <;> simp [h t]
      have hab : a = b := center_eq_of_reflection F b hi hm hS hn
      change (∫ t : ℝ, inner ℝ (F t) (F (2*a-t)))^2 = S^2
      rw [hab]
      rcases hb with h | h
      · simp only [h, real_inner_self_eq_norm_sq, S]
      · simp only [h, inner_neg_right, real_inner_self_eq_norm_sq, integral_neg, neg_sq, S]

/-- Reflection about a center in logarithmic coordinates is equivalent to a
weight-two inversion formula on the positive real axis. -/
theorem reflection_iff_reciprocity (θ : ℝ → ℂ) (a : ℝ) (ε : ℂ) :
    (∀ t : ℝ, ((Real.exp (2 * a - t) : ℂ) * θ (Real.exp (2 * a - t))) = ε * ((Real.exp t : ℂ) * θ (Real.exp t))) ↔
      ∀ x : ℝ, 0 < x → θ (Real.exp (2 * a) / x) =
        (ε / (Real.exp (2 * a) : ℂ)) * (x : ℂ) ^ 2 * θ x := by
  have scale (c z u v : ℂ) (hc : c ≠ 0) (hz : z ≠ 0) :
      c / z * u = ε * (z * v) ↔ u = ε / c * z ^ 2 * v := by
    field_simp [hc, hz]
  have hc : (Real.exp (2 * a) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  constructor
  · intro h x hx
    have hlog := h (Real.log x)
    simp only [Real.exp_sub, Real.exp_log hx, Complex.ofReal_div] at hlog
    exact (scale _ _ _ _ hc (Complex.ofReal_ne_zero.mpr hx.ne')).mp hlog
  · intro h t
    simp only [Real.exp_sub, Complex.ofReal_div]
    exact (scale _ _ _ _ hc (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t))).mpr
      (h (Real.exp t) (Real.exp_pos t))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1.H2 := by
  intro regular saturated K _ _ _ E _
  let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
  let F := fun t : ℝ ↦ (Real.exp t : ℂ) * θ (Real.exp t)
  obtain ⟨hc, hi, hm⟩ := regular K E
  obtain ⟨a, hpos | hneg⟩ := (canonical_correlation_iff F hc hi hm).mp (saturated K E)
  · refine ⟨Real.exp (2*a), Real.exp_pos _, 1, Or.inl rfl, ?_⟩
    apply (reflection_iff_reciprocity θ a 1).mp
    simpa only [one_mul] using hpos
  · refine ⟨Real.exp (2*a), Real.exp_pos _, -1, Or.inr rfl, ?_⟩
    apply (reflection_iff_reciprocity θ a (-1)).mp
    simpa only [neg_one_mul] using hneg

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R3
