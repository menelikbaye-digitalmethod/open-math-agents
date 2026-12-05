import Mathlib

/-!
# Support of a fundamental solution of wave equation

Source: https://mathoverflow.net/questions/375406 (evedel, 1 November 2020)
Credit: @sobrien032

Question: I want to prove using the Paley–Wiener-Shwartz theorem that
$$
supp(E) \subset \{ (t,x), \lvert x \rvert \le t\}
$$

`main` states this support inclusion for the retarded tempered distribution in every
finite spatial dimension.

Conventions:
* Spacetime is the product of the real time axis and Mathlib's Euclidean space
  `EuclideanSpace ℝ (Fin n)`. The norm in the cone is the Euclidean norm of the
  spatial coordinate. Mathlib's product norm on spacetime gives the usual
  Schwartz space because it is equivalent to the Euclidean norm. The quantifier
  includes dimension zero with its usual zero-dimensional Euclidean space.
* `wave` is the spatial inverse Fourier transform of `multiplier`, interpreted
  as a complex tempered distribution. It pairs with a spacetime Schwartz function
  by inverse transforming its spatial slice at each time, multiplying by the
  frequency multiplier, and integrating over frequency and time. This is the
  bilinear distribution pairing, with no complex conjugation.
* Mathlib uses the Fourier phase with a factor of `2 * π`. Thus the angular
  frequency norm in the question is `2 * π * ‖ξ‖` in Mathlib's coordinates.
  With `r = max t 0`, the multiplier is `r * sinc (r * (2 * π * ‖ξ‖))`.
  This is the Heaviside-weighted sine quotient, extended to `r` at frequency
  zero. It vanishes at time zero regardless of the convention for `θ(0)`.
* `Distribution.dsupport` is the distributional support. The wave equation
  `□ E = δ` identifies the kernel in the question. The requested assertion
  concerns the support of the explicitly given kernel. The choice of the
  Paley–Wiener–Schwartz proof method and the request for a hint are omitted
  from the proposition because they concern how to establish it.
-/

namespace OMA.S_mo_375406

noncomputable section

open MeasureTheory SchwartzMap Filter
open scoped FourierTransform SchwartzMap ContDiff RealInnerProductSpace Topology ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

/-- Restrict a spacetime Schwartz test function to time `t`. -/
def slice (t : ℝ) : 𝓢(ℝ × V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz
    (g := fun x : V => (t, x)) (K := 1) ℂ (by
      let l : V →L[ℝ] ℝ × V := ContinuousLinearMap.inr ℝ ℝ V
      have hg : (fun x : V => l x + (t, 0)).HasTemperateGrowth := by fun_prop
      simpa [l] using hg) (by
      apply AntilipschitzWith.of_le_mul_dist
      simp [dist_prod_same_left])

/-- The retarded spatial Fourier multiplier in Mathlib frequency coordinates. -/
def multiplier (t : ℝ) (ξ : V) : ℂ :=
  let r := max t 0
  (r * Real.sinc (r * (2 * Real.pi * ‖ξ‖)) : ℝ)

private def integrand (f : 𝓢(ℝ × V, ℂ)) (q : ℝ × V) : ℂ :=
  multiplier q.1 q.2 * 𝓕⁻ (slice q.1 f) q.2

set_option maxHeartbeats 1000000 in
private def waveCLM : 𝓢(ℝ × V, ℂ) →L[ℂ] ℂ := by
  have slice_apply (f : 𝓢(ℝ × V, ℂ)) (t : ℝ) (x : V) :
      slice t f x = f (t, x) := rfl

  have slice_deriv (f : 𝓢(ℝ × V, ℂ)) (t : ℝ) (x : V) (j : ℕ) :
      ‖iteratedFDeriv ℝ j (slice t f) x‖ ≤ ‖iteratedFDeriv ℝ j f (t, x)‖ := by
    let l : V →L[ℝ] ℝ × V := ContinuousLinearMap.inr ℝ ℝ V
    have hl : ‖l‖ ≤ 1 := l.opNorm_le_bound (by norm_num) (fun y => by simp [l, Prod.norm_def])
    have hs : ((slice t f) : V → ℂ) = (fun z => f (z + (t, 0))) ∘ l := by
      ext y
      simp [slice_apply, l]
    rw [hs]
    rw [l.iteratedFDeriv_comp_right (by fun_prop : ContDiff ℝ ∞ (fun z => f (z + (t, 0)))) x (by exact_mod_cast le_top),
      iteratedFDeriv_comp_add_right]
    have hprod : ∏ _ : Fin j, ‖l‖ ≤ 1 := by
      simpa using pow_le_one₀ (norm_nonneg l) hl (n := j)
    calc
      _ ≤ ‖iteratedFDeriv ℝ j f (l x + (t, 0))‖ * ∏ _ : Fin j, ‖l‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ _ := by simpa [l] using mul_le_of_le_one_right (norm_nonneg _) hprod

  have seminorm_slice_bound (f : 𝓢(ℝ × V, ℂ)) (t : ℝ) (k j N J a : ℕ)
      (hK : a + k ≤ N) (hJ : j ≤ J) :
      SchwartzMap.seminorm ℂ k j (slice t f) ≤
        (2 ^ N * (Finset.Iic (N, J)).sup (schwartzSeminormFamily ℂ (ℝ × V) ℂ) f) /
          (1 + ‖t‖) ^ a := by
    apply seminorm_le_bound _ _ _ _ (by positivity)
    intro x
    rw [le_div_iff₀ (by positivity), mul_comm, ← mul_assoc]
    have hx : ‖x‖ ≤ ‖(t, x)‖ := le_max_right _ _
    have ht : ‖t‖ ≤ ‖(t, x)‖ := le_max_left _ _
    calc
      _ ≤ (1 + ‖(t, x)‖) ^ (a + k) * ‖iteratedFDeriv ℝ j f (t, x)‖ := by
        rw [pow_add]
        gcongr
        · exact hx.trans (le_add_of_nonneg_left zero_le_one)
        · exact slice_deriv f t x j
      _ ≤ _ := one_add_le_sup_seminorm_apply (m := (N, J)) hK hJ f _


  have multiplier_bound (t : ℝ) (ξ : V) :
      ‖multiplier t ξ‖ ≤ 1 + ‖t‖ := by
    rw [multiplier, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _)]
    have ht : max t 0 ≤ ‖t‖ := max_le (le_abs_self t) (norm_nonneg t)
    calc
      _ ≤ max t 0 := mul_le_of_le_one_right (le_max_right _ _) (Real.abs_sinc_le_one _)
      _ ≤ _ := by linarith

  have partialInv_measurable (f : 𝓢(ℝ × V, ℂ)) :
      StronglyMeasurable (fun q : ℝ × V => 𝓕⁻ (slice q.1 f) q.2) := by
    simp_rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', slice_apply]
    apply StronglyMeasurable.integral_prod_right
    change StronglyMeasurable (fun q : (ℝ × V) × V =>
      Complex.exp (↑(2 * Real.pi * inner ℝ q.2 q.1.2) * Complex.I) • f (q.1.1, q.2))
    exact (show Continuous _ by fun_prop).stronglyMeasurable

  have partialInv_bound (k a : ℕ) :
      ∃ (N J : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ (f : 𝓢(ℝ × V, ℂ)) (t : ℝ) (ξ : V),
        ‖𝓕⁻ (slice t f) ξ‖ ≤
          (K * (Finset.Iic (N, J)).sup (schwartzSeminormFamily ℂ (ℝ × V) ℂ) f) /
            ((1 + ‖t‖) ^ a * (1 + ‖ξ‖) ^ k) := by
    classical
    let P := schwartzSeminormFamily ℂ V ℂ
    let A := FourierTransform.fourierInvCLM ℂ (𝓢(V, ℂ))
    let p := ((Finset.Iic (k, 0)).sup P).comp A.toLinearMap
    have hp : Continuous p := by
      exact (Seminorm.continuous_finsetSup fun i _ =>
        (schwartz_withSeminorms ℂ V ℂ).continuous_seminorm i).comp A.continuous
    obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ V ℂ) p hp
    let N := a + s.sup Prod.fst
    let J := s.sup Prod.snd
    refine ⟨N, J, 2 ^ k * C * 2 ^ N, by positivity, ?_⟩
    intro f t ξ
    let B := (Finset.Iic (N, J)).sup (schwartzSeminormFamily ℂ (ℝ × V) ℂ) f
    have hb : 0 ≤ B := apply_nonneg _ _
    have hslice : s.sup P (slice t f) ≤ 2 ^ N * B / (1 + ‖t‖) ^ a := by
      apply Seminorm.finset_sup_apply_le (by positivity)
      rintro ⟨i, j⟩ h
      exact seminorm_slice_bound f t i j N J a
        (Nat.add_le_add_left (Finset.le_sup (f := Prod.fst) h) _)
        (Finset.le_sup (f := Prod.snd) h)
    have h₀ : (1 + ‖ξ‖) ^ k * ‖𝓕⁻ (slice t f) ξ‖ ≤ 2 ^ k * p (slice t f) := by
      change _ ≤ 2 ^ k * ((Finset.Iic (k, 0)).sup
        (fun m => SchwartzMap.seminorm ℂ m.1 m.2)) (𝓕⁻ (slice t f))
      simpa only [norm_iteratedFDeriv_zero] using
        (one_add_le_sup_seminorm_apply (m := (k, 0)) (k := k) (n := 0)
          le_rfl le_rfl (𝓕⁻ (slice t f)) ξ)
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (1 + ‖t‖) ^ a * ((1 + ‖ξ‖) ^ k * ‖𝓕⁻ (slice t f) ξ‖) := by ring
      _ ≤ (1 + ‖t‖) ^ a * (2 ^ k * (C * (2 ^ N * B / (1 + ‖t‖) ^ a))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact h₀.trans (mul_le_mul_of_nonneg_left
          ((hC (slice t f)).trans (mul_le_mul_of_nonneg_left hslice C.coe_nonneg)) (by positivity))
      _ = _ := by field_simp; ring


  have integrand_bound :
      ∃ (s : Finset (ℕ × ℕ)) (K : ℝ) (g : ℝ × V → ℝ),
        0 ≤ K ∧ (∀ z, 0 ≤ g z) ∧ Integrable g ∧
        ∀ f : 𝓢(ℝ × V, ℂ), ∀ z, ‖integrand f z‖ ≤
          (K * s.sup (schwartzSeminormFamily ℂ (ℝ × V) ℂ) f) * g z := by
    obtain ⟨a, ha⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := (volume : Measure ℝ))
    obtain ⟨k, hk⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := (volume : Measure V))
    have hpow₁ (x : ℝ) : (1 + ‖x‖) ^ (-(a : ℝ)) = ((1 + ‖x‖) ^ a)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    have hpow₂ (x : V) : (1 + ‖x‖) ^ (-(k : ℝ)) = ((1 + ‖x‖) ^ k)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    simp_rw [hpow₁] at ha
    simp_rw [hpow₂] at hk
    obtain ⟨N, J, K, hK, h⟩ := partialInv_bound k (a + 1)
    refine ⟨Finset.Iic (N, J), K, fun q => ((1 + ‖q.1‖) ^ a)⁻¹ * ((1 + ‖q.2‖) ^ k)⁻¹,
      hK, fun _ => by positivity, ?_, ?_⟩
    · rw [Measure.volume_eq_prod]
      exact ha.mul_prod hk
    rintro f ⟨t, ξ⟩
    let B := (Finset.Iic (N, J)).sup (schwartzSeminormFamily ℂ (ℝ × V) ℂ) f
    change ‖multiplier t ξ * 𝓕⁻ (slice t f) ξ‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ (1 + ‖t‖) * (K * B / ((1 + ‖t‖) ^ (a + 1) * (1 + ‖ξ‖) ^ k)) :=
        mul_le_mul (multiplier_bound t ξ) (h f t ξ) (norm_nonneg _) (by positivity)
      _ = _ := by
        simp only [pow_succ]
        field_simp
        ring

  have integrable_integrand (f : 𝓢(ℝ × V, ℂ)) : Integrable (integrand f) := by
    obtain ⟨s, K, g, hK, h₀, hg, hb⟩ := integrand_bound
    have hm : Continuous (fun q : ℝ × V => multiplier q.1 q.2) := by
      unfold multiplier
      exact Complex.continuous_ofReal.comp
        ((continuous_fst.max continuous_const).mul
          (Real.continuous_sinc.comp ((continuous_fst.max continuous_const).mul
            (continuous_const.mul continuous_snd.norm))))
    exact (hg.const_mul _).mono
      (hm.stronglyMeasurable.mul (partialInv_measurable f)).aestronglyMeasurable
      (Eventually.of_forall fun q => (hb f q).trans (le_abs_self _))

  have pairing_eq (f : 𝓢(ℝ × V, ℂ)) :
      (∫ (t : ℝ), ∫ (ξ : V), multiplier t ξ * 𝓕⁻ (slice t f) ξ) = ∫ q, integrand f q := by
    have H := integrable_integrand f
    rw [Measure.volume_eq_prod ℝ V] at H ⊢
    exact (integral_prod _ H).symm
  refine SchwartzMap.mkCLMtoNormedSpace
    (fun f => ∫ (t : ℝ), ∫ (ξ : V), multiplier t ξ * 𝓕⁻ (slice t f) ξ) ?_ ?_ ?_
  · intro f g
    simp_rw [pairing_eq]
    have H : integrand (f + g) = integrand f + integrand g := by
      funext q
      simp [integrand, mul_add]
    rw [H]
    exact integral_add (integrable_integrand f) (integrable_integrand g)
  · intro c f
    simp_rw [pairing_eq]
    have H : integrand (c • f) = c • integrand f := by
      funext q
      simp [integrand, mul_left_comm, smul_eq_mul]
    rw [H]
    exact integral_smul c _
  · obtain ⟨s, K, g, hK, h₀, hg, hb⟩ := integrand_bound
    refine ⟨s, K * (∫ q, g q), by exact mul_nonneg hK (integral_nonneg h₀), fun f => ?_⟩
    rw [pairing_eq]
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫ q, (K * s.sup (schwartzSeminormFamily ℂ (ℝ × V) ℂ) f) * g q :=
        integral_mono (integrable_integrand f).norm (hg.const_mul _) (hb f)
      _ = _ := by rw [integral_const_mul]; ring

/-- The retarded wave kernel as a tempered distribution on spacetime. -/
def wave : 𝓢'(ℝ × V, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ _ waveCLM

/-- The retarded wave kernel is supported in the closed forward cone. -/
theorem main : ∀ n : ℕ,
    Distribution.dsupport (wave : 𝓢'(ℝ × EuclideanSpace ℝ (Fin n), ℂ)) ⊆
      {q : ℝ × EuclideanSpace ℝ (Fin n) | ‖q.2‖ ≤ q.1} := by
  sorry

end

end OMA.S_mo_375406
