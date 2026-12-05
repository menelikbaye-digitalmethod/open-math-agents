import OMAStatements.S_mo_207649

/-!
# mo-207649: probability that the first of three independent Gaussians is the largest

Source: https://mathoverflow.net/questions/207649
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
Credit: the argument is JGWang's answer on MathOverflow (the pair `(YA - YB, YA - YC)` is a
bivariate Gaussian with correlation `1/2`, so the probability is the bivariate tail `L`).

Proof outline. By independence the joint law of `(X 0, X 1, X 2)` is the product of the three
Gaussians, so the probability equals `∫ φ₀(t) Φ₁(t) Φ₂(t) dt`, where `Φᵢ(t)` is the mass of
`(-∞, t)`. In `Φ₁` and `Φ₂` we substitute `u = t - s (x - h)` (resp. `y, k`), `s = √2 σ`, which
maps `(h, ∞)` onto `(-∞, t)`. After swapping the integrals (Tonelli), the integrand in `t` is,
by completing the square, the bivariate density at `(x, y)` times a Gaussian density in `t` with
mean `m 0 + s (x + y) / 3` and variance `σ² / 3`, whose integral is `1`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OMA.P_mo_207649

/-- Independence turns the probability into an integral against the law of `X 0`. -/
theorem prob_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Fin 3 → Measure ℝ) [∀ i, IsProbabilityMeasure (g i)]
    (X : Fin 3 → Ω → ℝ) (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (g i) P) :
    P {w | X 1 w < X 0 w ∧ X 2 w < X 0 w} = ∫⁻ t, g 1 (Iio t) * g 2 (Iio t) ∂(g 0) := by
  have hmeas : ∀ i, AEMeasurable (X i) P := fun i => (hX i).aemeasurable
  have hmap : P.map (fun ω i => X i ω) = Measure.pi g := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).1 hind]
    congr 1
    funext i
    exact (hX i).map_eq
  have hS : MeasurableSet {x : Fin 3 → ℝ | x 1 < x 0 ∧ x 2 < x 0} :=
    (measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
      (measurableSet_lt (measurable_pi_apply 2) (measurable_pi_apply 0))
  have hS' : MeasurableSet {p : ℝ × (Fin 2 → ℝ) | p.2 0 < p.1 ∧ p.2 1 < p.1} :=
    (measurableSet_lt (f := fun p : ℝ × (Fin 2 → ℝ) => p.2 0) (g := fun p => p.1)
      (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (f := fun p : ℝ × (Fin 2 → ℝ) => p.2 1) (g := fun p => p.1)
        (by fun_prop) (by fun_prop))
  have h1 : P {w | X 1 w < X 0 w ∧ X 2 w < X 0 w} =
      Measure.pi g {x : Fin 3 → ℝ | x 1 < x 0 ∧ x 2 < x 0} := by
    rw [← hmap, Measure.map_apply_of_aemeasurable (aemeasurable_pi_lambda _ hmeas) hS]
    rfl
  have hpre : {x : Fin 3 → ℝ | x 1 < x 0 ∧ x 2 < x 0} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ⁻¹'
        {p : ℝ × (Fin 2 → ℝ) | p.2 0 < p.1 ∧ p.2 1 < p.1} := by
    ext x
    first
      | exact Iff.rfl
      | simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
          Fin.removeNth, Fin.succAbove_zero]
  have hmp := measurePreserving_piFinSuccAbove g 0
  calc P {w | X 1 w < X 0 w ∧ X 2 w < X 0 w}
      = Measure.pi g {x : Fin 3 → ℝ | x 1 < x 0 ∧ x 2 < x 0} := h1
    _ = Measure.pi g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ⁻¹'
          {p : ℝ × (Fin 2 → ℝ) | p.2 0 < p.1 ∧ p.2 1 < p.1}) := by rw [← hpre]
    _ = ((g 0).prod (Measure.pi fun j => g (Fin.succAbove 0 j)))
          {p : ℝ × (Fin 2 → ℝ) | p.2 0 < p.1 ∧ p.2 1 < p.1} :=
        hmp.measure_preimage hS'.nullMeasurableSet
    _ = ∫⁻ t, (Measure.pi fun j => g (Fin.succAbove 0 j))
          (Prod.mk t ⁻¹' {p : ℝ × (Fin 2 → ℝ) | p.2 0 < p.1 ∧ p.2 1 < p.1}) ∂(g 0) :=
        Measure.prod_apply hS'
    _ = ∫⁻ t, g 1 (Iio t) * g 2 (Iio t) ∂(g 0) := by
        refine lintegral_congr fun t => ?_
        have : Prod.mk t ⁻¹' {p : ℝ × (Fin 2 → ℝ) | p.2 0 < p.1 ∧ p.2 1 < p.1} =
            Set.univ.pi (fun _ : Fin 2 => Iio t) := by
          ext y
          simp [Set.mem_univ_pi, Fin.forall_fin_two]
        rw [this, Measure.pi_pi, Fin.prod_univ_two]
        first
          | rfl
          | simp [Fin.succAbove_zero]

/-- The affine substitution `u = t - a (x - c)` maps `(c, ∞)` onto `(-∞, t)`. -/
theorem lintegral_Iio_eq (g : ℝ → ℝ≥0∞) (t c a : ℝ) (ha : 0 < a) :
    ∫⁻ u in Iio t, g u = ∫⁻ x in Ioi c, ENNReal.ofReal a * g (t - a * (x - c)) := by
  have himg : (fun x : ℝ => t - a * (x - c)) '' Ioi c = Iio t := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 < a * (x - c) := mul_pos ha (by linarith)
      linarith
    · intro hu
      refine ⟨c + (t - u) / a, ?_, ?_⟩
      · have : 0 < (t - u) / a := div_pos (by linarith) ha
        linarith
      · have : a * (c + (t - u) / a - c) = t - u := by
          rw [show c + (t - u) / a - c = (t - u) / a by ring]
          exact mul_div_cancel₀ _ ha.ne'
        linarith
  have hinj : InjOn (fun x : ℝ => t - a * (x - c)) (Ioi c) := by
    intro x _ y _ hxy
    have hxy' : t - a * (x - c) = t - a * (y - c) := hxy
    have h2 : a * (x - y) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 ha.ne'
    · linarith
  have hder : ∀ x ∈ Ioi c, HasDerivWithinAt (fun x : ℝ => t - a * (x - c)) (-a) (Ioi c) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => t - a * (x - c)) (-(a * 1)) x :=
      (((hasDerivAt_id' (x := x)).sub_const c).const_mul a).const_sub t
    rw [mul_one] at h1
    exact h1.hasDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj g]
  simp only [abs_neg, abs_of_pos ha]

/-- Pull the constant and the two inner integrals into one triple integrand. -/
theorem fac (A : ℝ → ℝ≥0∞) (B C : ℝ → ℝ → ℝ≥0∞) (hB : ∀ t, Measurable (B t))
    (hC : ∀ t, Measurable (C t)) (h k t : ℝ) :
    A t * ((∫⁻ x in Ioi h, B t x) * (∫⁻ y in Ioi k, C t y)) =
      ∫⁻ x in Ioi h, ∫⁻ y in Ioi k, A t * B t x * C t y := by
  calc A t * ((∫⁻ x in Ioi h, B t x) * (∫⁻ y in Ioi k, C t y))
      = ∫⁻ x in Ioi h, A t * B t x * ∫⁻ y in Ioi k, C t y := by
        rw [lintegral_mul_const _ ((hB t).const_mul (A t)), lintegral_const_mul _ (hB t),
          mul_assoc]
    _ = ∫⁻ x in Ioi h, ∫⁻ y in Ioi k, A t * B t x * C t y := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul _ (hC t)]

/-- Tonelli: move the integral over `t` inside. -/
theorem swap3 (G : ℝ → ℝ → ℝ → ℝ≥0∞) (hG : Measurable fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)
    (h k : ℝ) :
    ∫⁻ t, ∫⁻ x in Ioi h, ∫⁻ y in Ioi k, G t x y =
      ∫⁻ x in Ioi h, ∫⁻ y in Ioi k, ∫⁻ t, G t x y := by
  have m1 : AEMeasurable (Function.uncurry fun (t : ℝ) (x : ℝ) => ∫⁻ y in Ioi k, G t x y)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi h))) :=
    (Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi k))
      (f := fun q : (ℝ × ℝ) × ℝ => G q.1.1 q.1.2 q.2)
      (hG.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) (by fun_prop))).aemeasurable
  have m2 : ∀ x : ℝ, AEMeasurable (Function.uncurry fun (t : ℝ) (y : ℝ) => G t x y)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi k))) := fun x =>
    (hG.comp (f := fun q : ℝ × ℝ => (q.1, x, q.2)) (by fun_prop)).aemeasurable
  exact (lintegral_lintegral_swap m1).trans
    (lintegral_congr fun x => lintegral_lintegral_swap (m2 x))

theorem assemble (A : ℝ → ℝ≥0∞) (B C F : ℝ → ℝ → ℝ≥0∞) (hB : ∀ t, Measurable (B t))
    (hC : ∀ t, Measurable (C t))
    (hG : Measurable fun p : ℝ × ℝ × ℝ => A p.1 * B p.1 p.2.1 * C p.1 p.2.2)
    (hF : ∀ x y, ∫⁻ t, A t * B t x * C t y = F x y) (h k : ℝ) :
    ∫⁻ t, A t * ((∫⁻ x in Ioi h, B t x) * (∫⁻ y in Ioi k, C t y)) =
      ∫⁻ x in Ioi h, ∫⁻ y in Ioi k, F x y :=
  calc ∫⁻ t, A t * ((∫⁻ x in Ioi h, B t x) * (∫⁻ y in Ioi k, C t y))
      = ∫⁻ t, ∫⁻ x in Ioi h, ∫⁻ y in Ioi k, A t * B t x * C t y :=
        lintegral_congr fun t => fac A B C hB hC h k t
    _ = ∫⁻ x in Ioi h, ∫⁻ y in Ioi k, ∫⁻ t, A t * B t x * C t y :=
        swap3 (fun t x y => A t * B t x * C t y) hG h k
    _ = ∫⁻ x in Ioi h, ∫⁻ y in Ioi k, F x y :=
        lintegral_congr fun x => lintegral_congr fun y => hF x y

/-- Completing the square in `t`: the integral over `t` is the bivariate density at `(x, y)`. -/
theorem core (m0 m1 m2 σ s h k x y : ℝ) (hσ : 0 < σ) (hs : 0 < s) (hs2 : s ^ 2 = 2 * σ ^ 2)
    (hh : s * h = m1 - m0) (hk : s * k = m2 - m0) :
    ∫⁻ t, gaussianPDF m0 (σ ^ 2).toNNReal t *
        (ENNReal.ofReal s * gaussianPDF m1 (σ ^ 2).toNNReal (t - s * (x - h))) *
        (ENNReal.ofReal s * gaussianPDF m2 (σ ^ 2).toNNReal (t - s * (y - k))) =
      ENNReal.ofReal ((1 / (Real.pi * Real.sqrt 3)) *
        Real.exp (-(x ^ 2 - x * y + y ^ 2) / (3 / 2))) := by
  have hvR : (((σ ^ 2).toNNReal : ℝ≥0) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hwR : (((σ ^ 2 / 3).toNNReal : ℝ≥0) : ℝ) = σ ^ 2 / 3 :=
    Real.coe_toNNReal _ (by positivity)
  have hw0 : (σ ^ 2 / 3).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    positivity
  set D : ℝ := (1 / (Real.pi * Real.sqrt 3)) *
    Real.exp (-(x ^ 2 - x * y + y ^ 2) / (3 / 2)) with hD_def
  have hD : 0 ≤ D := by positivity
  have key : ∀ t : ℝ, gaussianPDF m0 (σ ^ 2).toNNReal t *
        (ENNReal.ofReal s * gaussianPDF m1 (σ ^ 2).toNNReal (t - s * (x - h))) *
        (ENNReal.ofReal s * gaussianPDF m2 (σ ^ 2).toNNReal (t - s * (y - k))) =
      ENNReal.ofReal D * gaussianPDF (m0 + s * (x + y) / 3) (σ ^ 2 / 3).toNNReal t := by
    intro t
    have e : gaussianPDFReal m0 (σ ^ 2).toNNReal t *
          (s * gaussianPDFReal m1 (σ ^ 2).toNNReal (t - s * (x - h))) *
          (s * gaussianPDFReal m2 (σ ^ 2).toNNReal (t - s * (y - k))) =
        D * gaussianPDFReal (m0 + s * (x + y) / 3) (σ ^ 2 / 3).toNNReal t := by
      have r1 : t - s * (x - h) - m1 = t - m0 - s * x := by linear_combination hh
      have r2 : t - s * (y - k) - m2 = t - m0 - s * y := by linear_combination hk
      have hE : -(t - m0) ^ 2 / (2 * σ ^ 2) + -(t - m0 - s * x) ^ 2 / (2 * σ ^ 2) +
            -(t - m0 - s * y) ^ 2 / (2 * σ ^ 2) =
          -(x ^ 2 - x * y + y ^ 2) / (3 / 2) +
            -(t - (m0 + s * (x + y) / 3)) ^ 2 / (2 * (σ ^ 2 / 3)) := by
        have H2 : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ.ne'
        linear_combination (-(1 / 3) * (x ^ 2 - x * y + y ^ 2) * σ⁻¹ ^ 2) * hs2 +
          (-(2 / 3) * (x ^ 2 - x * y + y ^ 2) * (σ * σ⁻¹ + 1)) * H2
      have hC : (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * (s * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) *
            (s * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) =
          1 / (Real.pi * Real.sqrt 3) * (Real.sqrt (2 * Real.pi * (σ ^ 2 / 3)))⁻¹ := by
        have hpos : (0 : ℝ) < 2 * Real.pi * σ ^ 2 := by positivity
        have hr0 : 0 < Real.sqrt (2 * Real.pi * σ ^ 2) := Real.sqrt_pos.2 hpos
        have hr2 : Real.sqrt (2 * Real.pi * σ ^ 2) ^ 2 = 2 * Real.pi * σ ^ 2 :=
          Real.sq_sqrt hpos.le
        have h3 : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
        have hq : Real.sqrt (2 * Real.pi * (σ ^ 2 / 3)) =
            Real.sqrt (2 * Real.pi * σ ^ 2) / Real.sqrt 3 := by
          rw [eq_div_iff h3.ne', ← Real.sqrt_mul
            (show (0 : ℝ) ≤ 2 * Real.pi * (σ ^ 2 / 3) by positivity)]
          congr 1
          ring
        rw [hq]
        generalize Real.sqrt (2 * Real.pi * σ ^ 2) = r at hr0 hr2 ⊢
        calc r⁻¹ * (s * r⁻¹) * (s * r⁻¹) = s ^ 2 / (r ^ 2 * r) := by ring
          _ = 2 * σ ^ 2 / (2 * Real.pi * σ ^ 2 * r) := by rw [hs2, hr2]
          _ = 1 / (Real.pi * r) := by
              rw [div_eq_div_iff (mul_pos hpos hr0).ne' (mul_pos Real.pi_pos hr0).ne']
              ring
          _ = 1 / (Real.pi * Real.sqrt 3) * (r / Real.sqrt 3)⁻¹ := by
              rw [inv_div, div_mul_div_comm,
                div_eq_div_iff (mul_pos Real.pi_pos hr0).ne'
                  (mul_pos (mul_pos Real.pi_pos h3) hr0).ne']
              ring
      simp only [gaussianPDFReal, hvR, hwR, r1, r2, hD_def]
      calc _ = ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * (s * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) *
              (s * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹)) *
            Real.exp (-(t - m0) ^ 2 / (2 * σ ^ 2) + -(t - m0 - s * x) ^ 2 / (2 * σ ^ 2) +
              -(t - m0 - s * y) ^ 2 / (2 * σ ^ 2)) := by
            rw [Real.exp_add, Real.exp_add]
            ring
        _ = (1 / (Real.pi * Real.sqrt 3) * (Real.sqrt (2 * Real.pi * (σ ^ 2 / 3)))⁻¹) *
            Real.exp (-(x ^ 2 - x * y + y ^ 2) / (3 / 2) +
              -(t - (m0 + s * (x + y) / 3)) ^ 2 / (2 * (σ ^ 2 / 3))) := by
            rw [hC, hE]
        _ = _ := by
            rw [Real.exp_add]
            ring
    have n0 := gaussianPDFReal_nonneg m0 (σ ^ 2).toNNReal t
    have n1 := gaussianPDFReal_nonneg m1 (σ ^ 2).toNNReal (t - s * (x - h))
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul n0,
      ← ENNReal.ofReal_mul (mul_nonneg n0 (mul_nonneg hs.le n1)), ← ENNReal.ofReal_mul hD, e]
  rw [lintegral_congr key, lintegral_const_mul _ (measurable_gaussianPDF _ _),
    lintegral_gaussianPDF_eq_one _ hw0, mul_one]

end OMA.P_mo_207649

open OMA.P_mo_207649 in
theorem OMA.solution : type_of% @OMA.S_mo_207649.main := by
  intro Ω _ P _ m σ hσ X hind hX
  have hv0 : (σ ^ 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    positivity
  have hs : 0 < Real.sqrt 2 * σ := mul_pos (Real.sqrt_pos.2 (by norm_num)) hσ
  have hs2 : (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hh : Real.sqrt 2 * σ * ((m 1 - m 0) / (Real.sqrt 2 * σ)) = m 1 - m 0 :=
    mul_div_cancel₀ _ hs.ne'
  have hk : Real.sqrt 2 * σ * ((m 2 - m 0) / (Real.sqrt 2 * σ)) = m 2 - m 0 :=
    mul_div_cancel₀ _ hs.ne'
  have hI : ∀ (i : Fin 3) (c t : ℝ), gaussianReal (m i) (σ ^ 2).toNNReal (Iio t) =
      ∫⁻ x in Ioi c, ENNReal.ofReal (Real.sqrt 2 * σ) *
        gaussianPDF (m i) (σ ^ 2).toNNReal (t - Real.sqrt 2 * σ * (x - c)) := by
    intro i c t
    rw [gaussianReal_of_var_ne_zero _ hv0, withDensity_apply _ measurableSet_Iio]
    exact lintegral_Iio_eq _ t c _ hs
  have hmono : ∀ i : Fin 3,
      Measurable fun t : ℝ => gaussianReal (m i) (σ ^ 2).toNNReal (Iio t) :=
    fun i => Monotone.measurable fun a b hab => measure_mono (Iio_subset_Iio hab)
  have hB : ∀ (i : Fin 3) (c t : ℝ), Measurable fun x : ℝ => ENNReal.ofReal (Real.sqrt 2 * σ) *
        gaussianPDF (m i) (σ ^ 2).toNNReal (t - Real.sqrt 2 * σ * (x - c)) := fun i c t =>
    ((measurable_gaussianPDF _ _).comp (f := fun x : ℝ => t - Real.sqrt 2 * σ * (x - c))
      (by fun_prop)).const_mul _
  have hG : ∀ c d : ℝ, Measurable fun p : ℝ × ℝ × ℝ =>
      gaussianPDF (m 0) (σ ^ 2).toNNReal p.1 *
        (ENNReal.ofReal (Real.sqrt 2 * σ) *
          gaussianPDF (m 1) (σ ^ 2).toNNReal (p.1 - Real.sqrt 2 * σ * (p.2.1 - c))) *
        (ENNReal.ofReal (Real.sqrt 2 * σ) *
          gaussianPDF (m 2) (σ ^ 2).toNNReal (p.1 - Real.sqrt 2 * σ * (p.2.2 - d))) := by
    intro c d
    have h0 : Measurable fun p : ℝ × ℝ × ℝ => gaussianPDF (m 0) (σ ^ 2).toNNReal p.1 :=
      (measurable_gaussianPDF _ _).comp measurable_fst
    have h1 : Measurable fun p : ℝ × ℝ × ℝ =>
        gaussianPDF (m 1) (σ ^ 2).toNNReal (p.1 - Real.sqrt 2 * σ * (p.2.1 - c)) :=
      (measurable_gaussianPDF _ _).comp
        (f := fun p : ℝ × ℝ × ℝ => p.1 - Real.sqrt 2 * σ * (p.2.1 - c)) (by fun_prop)
    have h2 : Measurable fun p : ℝ × ℝ × ℝ =>
        gaussianPDF (m 2) (σ ^ 2).toNNReal (p.1 - Real.sqrt 2 * σ * (p.2.2 - d)) :=
      (measurable_gaussianPDF _ _).comp
        (f := fun p : ℝ × ℝ × ℝ => p.1 - Real.sqrt 2 * σ * (p.2.2 - d)) (by fun_prop)
    exact (h0.mul (h1.const_mul _)).mul (h2.const_mul _)
  have hP : P {w | X 1 w < X 0 w ∧ X 2 w < X 0 w} =
      ∫⁻ t, gaussianReal (m 1) (σ ^ 2).toNNReal (Iio t) *
        gaussianReal (m 2) (σ ^ 2).toNNReal (Iio t) ∂(gaussianReal (m 0) (σ ^ 2).toNNReal) :=
    prob_eq P (fun i => gaussianReal (m i) (σ ^ 2).toNNReal) X hind hX
  rw [hP, gaussianReal_of_var_ne_zero (m 0) hv0,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (show Measurable fun t : ℝ => gaussianReal (m 1) (σ ^ 2).toNNReal (Iio t) *
        gaussianReal (m 2) (σ ^ 2).toNNReal (Iio t) from (hmono 1).mul (hmono 2))]
  calc _ = ∫⁻ t, gaussianPDF (m 0) (σ ^ 2).toNNReal t *
        ((∫⁻ x in Ioi ((m 1 - m 0) / (Real.sqrt 2 * σ)), ENNReal.ofReal (Real.sqrt 2 * σ) *
          gaussianPDF (m 1) (σ ^ 2).toNNReal
            (t - Real.sqrt 2 * σ * (x - (m 1 - m 0) / (Real.sqrt 2 * σ)))) *
        (∫⁻ y in Ioi ((m 2 - m 0) / (Real.sqrt 2 * σ)), ENNReal.ofReal (Real.sqrt 2 * σ) *
          gaussianPDF (m 2) (σ ^ 2).toNNReal
            (t - Real.sqrt 2 * σ * (y - (m 2 - m 0) / (Real.sqrt 2 * σ))))) := by
        refine lintegral_congr fun t => ?_
        simp only [Pi.mul_apply]
        rw [hI 1 ((m 1 - m 0) / (Real.sqrt 2 * σ)) t, hI 2 ((m 2 - m 0) / (Real.sqrt 2 * σ)) t]
    _ = _ := assemble (gaussianPDF (m 0) (σ ^ 2).toNNReal)
        (fun t x => ENNReal.ofReal (Real.sqrt 2 * σ) * gaussianPDF (m 1) (σ ^ 2).toNNReal
          (t - Real.sqrt 2 * σ * (x - (m 1 - m 0) / (Real.sqrt 2 * σ))))
        (fun t y => ENNReal.ofReal (Real.sqrt 2 * σ) * gaussianPDF (m 2) (σ ^ 2).toNNReal
          (t - Real.sqrt 2 * σ * (y - (m 2 - m 0) / (Real.sqrt 2 * σ))))
        (fun x y => ENNReal.ofReal ((1 / (Real.pi * Real.sqrt 3)) *
          Real.exp (-(x ^ 2 - x * y + y ^ 2) / (3 / 2))))
        (hB 1 _) (hB 2 _) (hG _ _)
        (fun x y => core (m 0) (m 1) (m 2) σ (Real.sqrt 2 * σ) _ _ x y hσ hs hs2 hh hk) _ _
