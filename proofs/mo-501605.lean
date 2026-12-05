import OMAStatements.S_mo_501605

-- Problem: The Gaussian completely monotone conjecture (entropy along the heat flow)
-- Upstream: statements/mo-501605.lean (declaration OMA.S_mo_501605.main)
-- Credit: @tyluh
-- Prior work: the conjecture was already refuted in print. Gu and Sellke (arXiv:2605.11656, May 2026)
-- gave an atomic law failing at order 5. Zou, Fan, Gao and Wang (arXiv:2608.30275, August 2026) gave
-- log-concave counterexamples from a two-frequency entropy calculation on the circle with a Gaussian
-- window, the same kind of construction as below. What is new here is the machine-checked proof.
--
-- Disproof at order m = 32 in dimension d = 1.
-- Law of X: density  g_v(y) (1 + (1/5) cos 2πy + (2/5) cos 4πy) / Z  on the line, with g_v the
-- centred Gaussian density of variance v (v large, chosen at the end).  Then the density of
-- X + √t Z is exactly  g_{v+t}(x) (1 + 2A cos θ + 2B cos 2θ) / Z  with θ = 2πvx/(v+t),
-- A = a e^{-2π² w}, B = b e^{-8π² w}, w = vt/(v+t)  (completing the square + the Gaussian
-- characteristic function).  Expanding (1+ε) log(1+ε) = ε + Σ (-1)^j ε^j / (j(j-1)) and averaging
-- ε^j against the Gaussian gives
--   negEntropy(t) = -½ log(2π(v+t)) - (m₂+t)/(2(v+t)) - log Z + (1/Z) Σ_j c_j U_j(A, B, γ),
-- where U_j is a finite sum over words in the frequencies ±1, ±2 and γ = e^{-2π² v²/(v+t)}.
-- * Smoothness: the series is a locally uniform limit of holomorphic functions of t on Re t > 0.
-- * Sign: if (-1)^m H^(m) ≥ 0 on (0,∞) then (-1)^m Δ_h^m H ≥ 0 (mean value theorem, induction).
--   As v → ∞ the 32nd alternating difference at t₀ = log 25 / (2π²), h = log(10/7) / (2π²)
--   tends to Σ_j c_j W_j with W_j = Σ_{zero-sum words} a^{n₁} b^{n₂} q₀^E (1 - r^E)^32, q₀ = 1/25,
--   r = 7/10, E = n₁ + 4 n₂.  The cubic term (resonance 1 + 1 - 2 = 0) is -a² b q₀⁶ (1 - r⁶)^32 and
--   beats W₂/2 + W₄/12 and the tail: the limit is negative (exact rational arithmetic), so the
--   difference is negative for some finite v.
-- Background: the entropy of the heat flow on the circle is Σ c_N e^{-4π² N t} with c₃ = -1/3 < 0.

section PartA

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real

namespace MO501605

noncomputable def coordinate : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

noncomputable def gauss (s x : ℝ) : ℝ := (√(2 * π * s))⁻¹ * Real.exp (-(x ^ 2) / (2 * s))

lemma gauss_shift_eq_pdf {s : ℝ} (hs : 0 < s) (c : ℝ) :
    (fun x => gauss s (x - c)) = gaussianPDFReal c s.toNNReal := by
  ext x
  simp [gauss, gaussianPDFReal, Real.coe_toNNReal _ hs.le, neg_div]

lemma gauss_pos {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 < gauss s x := by
  unfold gauss; positivity

lemma gauss_shift_integrable {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Integrable (fun x => gauss s (x - c)) := by
  rw [gauss_shift_eq_pdf hs]; exact integrable_gaussianPDFReal _ _

lemma gauss_integrable {s : ℝ} (hs : 0 < s) : Integrable (gauss s) := by
  simpa using gauss_shift_integrable hs 0

lemma toNNReal_ne_zero {s : ℝ} (hs : 0 < s) : s.toNNReal ≠ 0 := by
  simpa using hs

/-- Characteristic function of the Gaussian, real part. -/
lemma gauss_cos_integral {s : ℝ} (hs : 0 < s) (c k : ℝ) :
    ∫ x, gauss s (x - c) * Real.cos (k * x) = Real.cos (k * c) * Real.exp (-(k ^ 2 * s) / 2) := by
  have hv : s.toNNReal ≠ 0 := toNNReal_ne_zero hs
  have h := charFun_gaussianReal (μ := c) (v := s.toNNReal) k
  rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul hv] at h
  have hint : Integrable (fun x : ℝ => gaussianPDFReal c s.toNNReal x • Complex.exp (k * x * Complex.I)) := by
    refine (integrable_gaussianPDFReal c s.toNNReal).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [norm_smul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact le_of_eq (by simp [abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)])
  have h2 := Complex.reCLM.integral_comp_comm hint
  rw [h] at h2
  simp only [Complex.reCLM_apply] at h2
  have hp : ∀ x, gauss s (x - c) = gaussianPDFReal c s.toNNReal x :=
    congrFun (gauss_shift_eq_pdf hs c)
  simp only [hp]
  have e1 : ∀ x : ℝ, (gaussianPDFReal c s.toNNReal x • Complex.exp (k * x * Complex.I)).re
      = gaussianPDFReal c s.toNNReal x * Real.cos (k * x) := by
    intro x
    rw [Complex.smul_re, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re, smul_eq_mul]
  simp only [e1] at h2
  rw [h2, Complex.exp_re]
  have r1 : ((k : ℂ) * c * Complex.I - ((s.toNNReal : ℝ) : ℂ) * (k : ℂ) ^ 2 / 2).re
      = -(k ^ 2 * s) / 2 := by
    simp [Real.coe_toNNReal _ hs.le, ← Complex.ofReal_pow]; ring
  have r2 : ((k : ℂ) * c * Complex.I - ((s.toNNReal : ℝ) : ℂ) * (k : ℂ) ^ 2 / 2).im = k * c := by
    simp [← Complex.ofReal_pow]
  rw [r1, r2]; ring

lemma gauss_shift_integral {s : ℝ} (hs : 0 < s) (c : ℝ) : ∫ x, gauss s (x - c) = 1 := by
  simpa using gauss_cos_integral hs c 0

/-- Completing the square. -/
lemma gauss_mul_gauss {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x y : ℝ) :
    gauss v y * gauss t (x - y)
      = gauss (v + t) x * gauss (v * t / (v + t)) (y - v / (v + t) * x) := by
  have hvt : 0 < v + t := by positivity
  unfold gauss
  have hs : √(2 * π * v) * √(2 * π * t) = √(2 * π * (v + t)) * √(2 * π * (v * t / (v + t))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have he : -(y ^ 2) / (2 * v) + -((x - y) ^ 2) / (2 * t)
      = -(x ^ 2) / (2 * (v + t)) + -((y - v / (v + t) * x) ^ 2) / (2 * (v * t / (v + t))) := by
    field_simp
    ring
  calc _ = (√(2 * π * v) * √(2 * π * t))⁻¹ *
        Real.exp (-(y ^ 2) / (2 * v) + -((x - y) ^ 2) / (2 * t)) := by
        rw [Real.exp_add, mul_inv]; ring
    _ = _ := by rw [hs, he, Real.exp_add, mul_inv]; ring

end MO501605

end PartA

section PartB

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real

namespace MO501605

noncomputable def pa : ℝ := 1 / 10
noncomputable def pb : ℝ := 1 / 5

noncomputable def trig (A B θ : ℝ) : ℝ := 1 + 2 * A * Real.cos θ + 2 * B * Real.cos (2 * θ)

noncomputable def Zc (v : ℝ) : ℝ :=
  trig (pa * Real.exp (-((2 * π) ^ 2 * v) / 2)) (pb * Real.exp (-((2 * (2 * π)) ^ 2 * v) / 2)) 0

noncomputable def pdens (v y : ℝ) : ℝ := gauss v y * trig pa pb (2 * π * y) / Zc v

noncomputable def law (v : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (volume.withDensity (fun y => ENNReal.ofReal (pdens v y))).map coordinate

noncomputable def kap (v t : ℝ) : ℝ := v / (v + t)
noncomputable def wv (v t : ℝ) : ℝ := v * t / (v + t)
noncomputable def Aof (v t : ℝ) : ℝ := pa * Real.exp (-((2 * π) ^ 2 * wv v t) / 2)
noncomputable def Bof (v t : ℝ) : ℝ := pb * Real.exp (-((2 * (2 * π)) ^ 2 * wv v t) / 2)

lemma trig_bounds {A B : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ pa) (hB0 : 0 ≤ B) (hB : B ≤ pb) (θ : ℝ) :
    2 / 5 ≤ trig A B θ ∧ trig A B θ ≤ 8 / 5 := by
  unfold trig
  unfold pa at hA
  unfold pb at hB
  have h1 := Real.neg_one_le_cos θ
  have h2 := Real.cos_le_one θ
  have h3 := Real.neg_one_le_cos (2 * θ)
  have h4 := Real.cos_le_one (2 * θ)
  constructor <;> nlinarith

lemma pa_nonneg : 0 ≤ pa := by unfold pa; norm_num
lemma pb_nonneg : 0 ≤ pb := by unfold pb; norm_num

lemma Zc_ge_one (v : ℝ) : 1 ≤ Zc v := by
  unfold Zc trig
  have := pa_nonneg; have := pb_nonneg
  simp only [Real.cos_zero, mul_zero, mul_one]
  have : 0 ≤ pa * Real.exp (-((2 * π) ^ 2 * v) / 2) := by positivity
  have : 0 ≤ pb * Real.exp (-((2 * (2 * π)) ^ 2 * v) / 2) := by positivity
  linarith

lemma Zc_pos (v : ℝ) : 0 < Zc v := lt_of_lt_of_le one_pos (Zc_ge_one v)

lemma gauss_trig_integrable {s : ℝ} (hs : 0 < s) (c A B k : ℝ) :
    Integrable (fun u => gauss s (u - c) * trig A B (k * u)) := by
  have hg := gauss_shift_integrable hs c
  refine (hg.const_mul (1 + 2 * |A| + 2 * |B|)).mono' (by unfold gauss trig; fun_prop)
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss_pos hs _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (gauss_pos hs _).le
  unfold trig
  have h1 := Real.abs_cos_le_one (k * u)
  have h2 := Real.abs_cos_le_one (2 * (k * u))
  calc |1 + 2 * A * Real.cos (k * u) + 2 * B * Real.cos (2 * (k * u))|
      ≤ |(1 : ℝ)| + |2 * A * Real.cos (k * u)| + |2 * B * Real.cos (2 * (k * u))| := abs_add_three _ _ _
    _ ≤ 1 + 2 * |A| + 2 * |B| := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      simp only [abs_one, abs_two]
      nlinarith [abs_nonneg A, abs_nonneg B]

lemma gauss_trig_integral {s : ℝ} (hs : 0 < s) (c A B k : ℝ) :
    ∫ u, gauss s (u - c) * trig A B (k * u)
      = trig (A * Real.exp (-(k ^ 2 * s) / 2)) (B * Real.exp (-((2 * k) ^ 2 * s) / 2)) (k * c) := by
  have hg := gauss_shift_integrable hs c
  have icos : ∀ k' : ℝ, Integrable (fun u => gauss s (u - c) * Real.cos (k' * u)) := by
    intro k'
    refine hg.mono' (by unfold gauss; fun_prop) (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss_pos hs _)]
    exact mul_le_of_le_one_right (gauss_pos hs _).le (Real.abs_cos_le_one _)
  have i1 := icos k
  have i2 := icos (2 * k)
  have j1 : Integrable (fun u => (2 * A) * (gauss s (u - c) * Real.cos (k * u))) := i1.const_mul _
  have j2 : Integrable (fun u => (2 * B) * (gauss s (u - c) * Real.cos (2 * k * u))) :=
    i2.const_mul _
  have j12 : Integrable (fun u => gauss s (u - c) + (2 * A) * (gauss s (u - c) * Real.cos (k * u))) :=
    hg.add j1
  have e : (fun u => gauss s (u - c) * trig A B (k * u))
      = fun u => gauss s (u - c) + (2 * A) * (gauss s (u - c) * Real.cos (k * u))
        + (2 * B) * (gauss s (u - c) * Real.cos (2 * k * u)) := by
    funext u; unfold trig; rw [← mul_assoc 2 k u]; ring
  rw [e, integral_add j12 j2, integral_add hg j1,
    integral_const_mul, integral_const_mul, gauss_shift_integral hs, gauss_cos_integral hs,
    gauss_cos_integral hs]
  unfold trig
  rw [← mul_assoc 2 k c]; ring

lemma pdens_nonneg {v : ℝ} (hv : 0 < v) (y : ℝ) : 0 ≤ pdens v y := by
  unfold pdens
  have := (trig_bounds pa_nonneg le_rfl pb_nonneg le_rfl (2 * π * y)).1
  have := gauss_pos hv y
  have := Zc_pos v
  positivity

lemma pdens_measurable (v : ℝ) : Measurable (pdens v) := by
  unfold pdens gauss trig; fun_prop

lemma pdens_integrable {v : ℝ} (hv : 0 < v) : Integrable (pdens v) := by
  have h := (gauss_trig_integrable hv 0 pa pb (2 * π)).div_const (Zc v)
  exact h.congr (ae_of_all _ fun y => by simp [pdens])

lemma pdens_integral {v : ℝ} (hv : 0 < v) : ∫ y, pdens v y = 1 := by
  have h := gauss_trig_integral hv 0 pa pb (2 * π)
  simp only [sub_zero, mul_zero] at h
  unfold pdens
  rw [integral_div, h]
  exact div_self (Zc_pos v).ne'

/-- The density of `X + √t Z` in the real coordinate. -/
lemma conv_formula {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x : ℝ) :
    ∫ u, pdens v u * gauss t (x - u)
      = gauss (v + t) x * trig (Aof v t) (Bof v t) (2 * π * (kap v t * x)) / Zc v := by
  have hw : 0 < v * t / (v + t) := by positivity
  have h := gauss_trig_integral hw (v / (v + t) * x) pa pb (2 * π)
  have e : (fun u => pdens v u * gauss t (x - u)) = fun u =>
      (gauss (v + t) x / Zc v) *
        (gauss (v * t / (v + t)) (u - v / (v + t) * x) * trig pa pb (2 * π * u)) := by
    funext u
    unfold pdens
    have := gauss_mul_gauss hv ht x u
    calc gauss v u * trig pa pb (2 * π * u) / Zc v * gauss t (x - u)
        = (gauss v u * gauss t (x - u)) * trig pa pb (2 * π * u) / Zc v := by ring
      _ = _ := by rw [this]; ring
  rw [e, integral_const_mul, h]
  unfold Aof Bof wv kap
  ring

end MO501605

end PartB

section PartC

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real

namespace MO501605

/-- Second moment of a shifted Gaussian. -/
lemma gauss_sq {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Integrable (fun x => gauss t (x - u) * x ^ 2) ∧ ∫ x, gauss t (x - u) * x ^ 2 = t + u ^ 2 := by
  have hv : t.toNNReal ≠ 0 := toNNReal_ne_zero ht
  have hp : ∀ x, gauss t (x - u) = gaussianPDFReal u t.toNNReal x :=
    congrFun (gauss_shift_eq_pdf ht u)
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal u t.toNNReal) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hid : Integrable (fun x : ℝ => x) (gaussianReal u t.toNNReal) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hvar := variance_fun_id_gaussianReal (μ := u) (v := t.toNNReal)
  rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at hvar
  have e : ∀ x : ℝ, (x - u) ^ 2 = x ^ 2 - 2 * u * x + u ^ 2 := fun x => by ring
  simp only [e] at hvar
  have j1 : Integrable (fun x : ℝ => 2 * u * x) (gaussianReal u t.toNNReal) := hid.const_mul _
  have j2 : Integrable (fun x : ℝ => x ^ 2 - 2 * u * x) (gaussianReal u t.toNNReal) := hsq.sub j1
  rw [integral_add j2 (integrable_const _),
    integral_sub hsq j1, integral_const_mul, integral_id_gaussianReal] at hvar
  simp only [integral_const, probReal_univ, one_smul, Real.coe_toNNReal _ ht.le] at hvar
  have hI : ∫ x, x ^ 2 ∂(gaussianReal u t.toNNReal) = t + u ^ 2 := by linarith
  constructor
  · have := hsq
    rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF _ _) (by simp [gaussianPDF])] at this
    refine this.congr (ae_of_all _ fun x => ?_)
    simp [gaussianPDF, hp, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  · rw [← hI, integral_gaussianReal_eq_integral_smul hv]
    simp [hp]

lemma gauss_mul_sq_integrable {t : ℝ} (ht : 0 < t) : Integrable (fun x => gauss t x * x ^ 2) := by
  simpa using (gauss_sq ht 0).1

instance law_prob {v : ℝ} [Fact (0 < v)] : IsProbabilityMeasure (law v) := by
  have hv : 0 < v := Fact.out
  have : IsProbabilityMeasure (volume.withDensity (fun y => ENNReal.ofReal (pdens v y))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (pdens_integrable hv)
        (ae_of_all _ (pdens_nonneg hv)), pdens_integral hv]
    simp
  exact Measure.isProbabilityMeasure_map coordinate.continuous.measurable.aemeasurable

lemma pdens_le {v : ℝ} (hv : 0 < v) (y : ℝ) : pdens v y ≤ 8 / 5 * gauss v y := by
  unfold pdens
  have h1 := (trig_bounds pa_nonneg le_rfl pb_nonneg le_rfl (2 * π * y)).2
  have h2 := gauss_pos hv y
  rw [div_le_iff₀ (Zc_pos v)]
  have := Zc_ge_one v
  nlinarith [mul_le_mul_of_nonneg_left h1 h2.le]

/-- Integral against the law, in the real coordinate. -/
lemma law_integral {v : ℝ} (hv : 0 < v) (F : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ y, F y ∂(law v) = ∫ u, pdens v u * F (coordinate u) := by
  have hemb : MeasurableEmbedding (coordinate : ℝ → EuclideanSpace ℝ (Fin 1)) :=
    coordinate.toHomeomorph.measurableEmbedding
  unfold law
  rw [hemb.integral_map,
    integral_withDensity_eq_integral_toReal_smul₀ (by
      exact ((pdens_measurable v).ennreal_ofReal).aemeasurable) (by simp)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp [ENNReal.toReal_ofReal (pdens_nonneg hv u)]

noncomputable def Dens (v t x : ℝ) : ℝ :=
  gauss (v + t) x * trig (Aof v t) (Bof v t) (2 * π * (kap v t * x)) / Zc v

lemma density_coordinate {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x : ℝ) :
    OMA.S_mo_501605.density 1 (law v) t (coordinate x) = Dens v t x := by
  unfold OMA.S_mo_501605.density Dens
  rw [law_integral hv, ← conv_formula hv ht x]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [Nat.cast_one, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs]
  rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  unfold gauss; ring

lemma pdens_sq_integrable {v : ℝ} (hv : 0 < v) : Integrable (fun u => pdens v u * u ^ 2) := by
  refine ((gauss_mul_sq_integrable hv).const_mul (8 / 5)).mono'
    ((pdens_measurable v).mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pdens_nonneg hv u) (sq_nonneg u))]
  nlinarith [pdens_le hv u, sq_nonneg u]

lemma law_secondMoment {v : ℝ} (hv : 0 < v) : Integrable (fun y => ‖y‖ ^ 2) (law v) := by
  have hemb : MeasurableEmbedding (coordinate : ℝ → EuclideanSpace ℝ (Fin 1)) :=
    coordinate.toHomeomorph.measurableEmbedding
  unfold law
  rw [hemb.integrable_map_iff, integrable_withDensity_iff_integrable_smul'
    (pdens_measurable v).ennreal_ofReal (by simp)]
  refine (pdens_sq_integrable hv).congr (ae_of_all _ fun u => ?_)
  simp [ENNReal.toReal_ofReal (pdens_nonneg hv u)]

lemma negEntropy_eq {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    OMA.S_mo_501605.negEntropy 1 (law v) t = ∫ x, Dens v t x * Real.log (Dens v t x) := by
  unfold OMA.S_mo_501605.negEntropy
  rw [← coordinate.measurePreserving.integral_comp coordinate.toHomeomorph.measurableEmbedding]
  simp only [density_coordinate hv ht]

lemma wv_nonneg {v t : ℝ} (hv : 0 < v) (ht : 0 < t) : 0 ≤ wv v t := by unfold wv; positivity

lemma Aof_mem {v t : ℝ} (hv : 0 < v) (ht : 0 < t) : 0 ≤ Aof v t ∧ Aof v t ≤ pa := by
  unfold Aof
  have h := wv_nonneg hv ht
  have : Real.exp (-((2 * π) ^ 2 * wv v t) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ (2 * π) ^ 2 * wv v t := by positivity
    linarith)
  have := pa_nonneg
  exact ⟨by positivity, by nlinarith [Real.exp_pos (-((2 * π) ^ 2 * wv v t) / 2)]⟩

lemma Bof_mem {v t : ℝ} (hv : 0 < v) (ht : 0 < t) : 0 ≤ Bof v t ∧ Bof v t ≤ pb := by
  unfold Bof
  have h := wv_nonneg hv ht
  have : Real.exp (-((2 * (2 * π)) ^ 2 * wv v t) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ (2 * (2 * π)) ^ 2 * wv v t := by positivity
    linarith)
  have := pb_nonneg
  exact ⟨by positivity, by nlinarith [Real.exp_pos (-((2 * (2 * π)) ^ 2 * wv v t) / 2)]⟩

lemma Dens_integral {v t : ℝ} (hv : 0 < v) (ht : 0 < t) : ∫ x, Dens v t x = 1 := by
  have hs : 0 < v + t := by positivity
  have h := gauss_trig_integral hs 0 (Aof v t) (Bof v t) (2 * π * kap v t)
  simp only [sub_zero, mul_zero] at h
  have e : (fun x => Dens v t x) = fun x =>
      gauss (v + t) x * trig (Aof v t) (Bof v t) (2 * π * kap v t * x) / Zc v := by
    funext x; unfold Dens; rw [mul_assoc (2 * π)]
  rw [e, integral_div, h]
  have e1 : Aof v t * Real.exp (-((2 * π * kap v t) ^ 2 * (v + t)) / 2)
      = pa * Real.exp (-((2 * π) ^ 2 * v) / 2) := by
    unfold Aof
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    unfold wv kap
    field_simp
    ring
  have e2 : Bof v t * Real.exp (-((2 * (2 * π * kap v t)) ^ 2 * (v + t)) / 2)
      = pb * Real.exp (-((2 * (2 * π)) ^ 2 * v) / 2) := by
    unfold Bof
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    unfold wv kap
    field_simp
    ring
  rw [e1, e2]
  exact div_self (Zc_pos v).ne'

noncomputable def m2 (v : ℝ) : ℝ := ∫ u, pdens v u * u ^ 2

lemma Dens_eq_conv {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x : ℝ) :
    Dens v t x = ∫ u, pdens v u * gauss t (x - u) := by
  rw [conv_formula hv ht]; rfl

lemma Dens_sq_integral {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    ∫ x, Dens v t x * x ^ 2 = m2 v + t := by
  let F : ℝ → ℝ → ℝ := fun x u => pdens v u * (gauss t (x - u) * x ^ 2)
  have hmeas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
    have : Measurable (Function.uncurry F) := by
      have h1 : Measurable (fun p : ℝ × ℝ => pdens v p.2) := (pdens_measurable v).comp measurable_snd
      have h2 : Measurable (fun p : ℝ × ℝ => gauss t (p.1 - p.2) * p.1 ^ 2) := by
        unfold gauss; fun_prop
      exact h1.mul h2
    exact this.aestronglyMeasurable
  have hin : ∀ u, ∫ x, F x u = pdens v u * (t + u ^ 2) := by
    intro u
    simp only [F]
    rw [integral_const_mul, (gauss_sq ht u).2]
  have hint : Integrable (Function.uncurry F) (volume.prod volume) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨ae_of_all _ fun u => ?_, ?_⟩
    · exact ((gauss_sq ht u).1.const_mul (pdens v u))
    have e : (fun u => ∫ x, ‖Function.uncurry F (x, u)‖) = fun u => pdens v u * (t + u ^ 2) := by
      funext u
      rw [← hin u]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Function.uncurry, F]
      rw [Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (pdens_nonneg hv u) (mul_nonneg (gauss_pos ht _).le (sq_nonneg x))
    rw [e]
    have : (fun u => pdens v u * (t + u ^ 2)) = fun u => t * pdens v u + pdens v u * u ^ 2 := by
      funext u; ring
    rw [this]
    exact ((pdens_integrable hv).const_mul t).add (pdens_sq_integrable hv)
  have hswap := integral_integral_swap hint
  simp only [hin] at hswap
  have hl : ∀ x, ∫ u, F x u = Dens v t x * x ^ 2 := by
    intro x
    rw [Dens_eq_conv hv ht, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [F]; ring
  simp only [hl] at hswap
  rw [hswap]
  have : (fun u => pdens v u * (t + u ^ 2)) = fun u => t * pdens v u + pdens v u * u ^ 2 := by
    funext u; ring
  rw [this, integral_add ((pdens_integrable hv).const_mul t) (pdens_sq_integrable hv),
    integral_const_mul, pdens_integral hv, m2]
  ring

end MO501605

end PartC

section PartD

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real

namespace MO501605

/-- The periodic factor of the density. -/
noncomputable def Tf (v t x : ℝ) : ℝ := trig (Aof v t) (Bof v t) (2 * π * (kap v t * x))

noncomputable def Jint (v t : ℝ) : ℝ :=
  ∫ x, gauss (v + t) x * (Tf v t x * Real.log (Tf v t x))

lemma Tf_bounds {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x : ℝ) :
    2 / 5 ≤ Tf v t x ∧ Tf v t x ≤ 8 / 5 :=
  trig_bounds (Aof_mem hv ht).1 (Aof_mem hv ht).2 (Bof_mem hv ht).1 (Bof_mem hv ht).2 _

lemma Tf_measurable (v t : ℝ) : Measurable (Tf v t) := by
  unfold Tf trig; fun_prop

lemma abs_log_le_one {T : ℝ} (h1 : 2 / 5 ≤ T) (h2 : T ≤ 8 / 5) : |Real.log T| ≤ 3 / 2 := by
  have hT : 0 < T := by linarith
  rw [abs_le]
  constructor
  · have := Real.log_le_sub_one_of_pos (inv_pos.mpr hT)
    rw [Real.log_inv] at this
    have h3 : T⁻¹ ≤ 5 / 2 := by
      rw [inv_le_comm₀ hT (by norm_num)]; norm_num; linarith
    linarith
  · have := Real.log_le_sub_one_of_pos hT
    linarith

lemma Dens_eq {v t : ℝ} (x : ℝ) : Dens v t x = gauss (v + t) x * Tf v t x / Zc v := rfl

lemma gaussT_integrable {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (φ : ℝ → ℝ) (hφ : Measurable φ)
    (C : ℝ) (hC : ∀ x, |φ x| ≤ C) : Integrable (fun x => gauss (v + t) x * φ x) := by
  have hs : 0 < v + t := by positivity
  refine ((gauss_integrable hs).const_mul C).mono'
    (((by unfold gauss; fun_prop : Measurable (gauss (v + t))).mul hφ).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss_pos hs x), mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x) (gauss_pos hs x).le

theorem negEntropy_formula {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    OMA.S_mo_501605.negEntropy 1 (law v) t
      = -Real.log (√(2 * π * (v + t))) - (m2 v + t) / (2 * (v + t)) - Real.log (Zc v)
        + Jint v t / Zc v := by
  have hs : 0 < v + t := by positivity
  have hZ := Zc_pos v
  rw [negEntropy_eq hv ht]
  have hTabs : ∀ x, |Tf v t x| ≤ 8 / 5 := fun x => by
    rw [abs_of_nonneg (by linarith [(Tf_bounds hv ht x).1])]; exact (Tf_bounds hv ht x).2
  have iD : Integrable (fun x => Dens v t x) := by
    have := (gaussT_integrable hv ht (Tf v t) (Tf_measurable v t) (8 / 5) hTabs).div_const (Zc v)
    exact this
  have iD2 : Integrable (fun x => Dens v t x * x ^ 2) := by
    have h := ((gauss_mul_sq_integrable hs).const_mul (8 / 5))
    refine h.mono' (by unfold Dens gauss trig; fun_prop) (ae_of_all _ fun x => ?_)
    have hD : 0 ≤ Dens v t x := by
      rw [Dens_eq]
      have := (Tf_bounds hv ht x).1
      have := gauss_pos hs x
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD (sq_nonneg x))]
    have hle : Dens v t x ≤ 8 / 5 * gauss (v + t) x := by
      rw [Dens_eq, div_le_iff₀ hZ]
      have h1 := (Tf_bounds hv ht x).2
      have h2 := gauss_pos hs x
      have := Zc_ge_one v
      nlinarith [mul_le_mul_of_nonneg_left h1 h2.le]
    nlinarith [sq_nonneg x]
  have iJ : Integrable (fun x => gauss (v + t) x * (Tf v t x * Real.log (Tf v t x))) := by
    refine gaussT_integrable hv ht _ ((Tf_measurable v t).mul (Tf_measurable v t).log) (12 / 5)
      fun x => ?_
    rw [abs_mul]
    have := abs_log_le_one (Tf_bounds hv ht x).1 (Tf_bounds hv ht x).2
    nlinarith [hTabs x, abs_nonneg (Tf v t x), abs_nonneg (Real.log (Tf v t x))]
  have e : (fun x => Dens v t x * Real.log (Dens v t x)) = fun x =>
      (-Real.log (√(2 * π * (v + t))) - Real.log (Zc v)) * Dens v t x
        - (1 / (2 * (v + t))) * (Dens v t x * x ^ 2)
        + (1 / Zc v) * (gauss (v + t) x * (Tf v t x * Real.log (Tf v t x))) := by
    funext x
    have hT : 0 < Tf v t x := by linarith [(Tf_bounds hv ht x).1]
    have hg := gauss_pos hs x
    have hlg : Real.log (gauss (v + t) x)
        = -Real.log (√(2 * π * (v + t))) - x ^ 2 / (2 * (v + t)) := by
      rw [gauss, Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
      ring
    rw [Dens_eq, Real.log_div (by positivity) hZ.ne', Real.log_mul hg.ne' hT.ne', hlg]
    field_simp
    ring
  have j1 : Integrable (fun x => (-Real.log (√(2 * π * (v + t))) - Real.log (Zc v)) * Dens v t x) :=
    iD.const_mul _
  have j2 : Integrable (fun x => (1 / (2 * (v + t))) * (Dens v t x * x ^ 2)) := iD2.const_mul _
  have j3 : Integrable (fun x =>
      (1 / Zc v) * (gauss (v + t) x * (Tf v t x * Real.log (Tf v t x)))) := iJ.const_mul _
  have j12 : Integrable (fun x => (-Real.log (√(2 * π * (v + t))) - Real.log (Zc v)) * Dens v t x
      - (1 / (2 * (v + t))) * (Dens v t x * x ^ 2)) := j1.sub j2
  rw [e, integral_add j12 j3, integral_sub j1 j2, integral_const_mul, integral_const_mul,
    integral_const_mul, Dens_integral hv ht, Dens_sq_integral hv ht, Jint]
  field_simp
  ring

end MO501605

end PartD

section PartE

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real

namespace MO501605

def freq : Fin 4 → ℤ := ![1, -1, 2, -2]
def amp {K : Type*} (A B : K) : Fin 4 → K := ![A, A, B, B]
def wsum {j : ℕ} (s : Fin j → Fin 4) : ℤ := ∑ i, freq (s i)

/-- Word sum: Gaussian average of `(2A cos θ + 2B cos 2θ)^j`. -/
noncomputable def U {K : Type*} [CommRing K] (j : ℕ) (A B γ : K) : K :=
  ∑ s : Fin j → Fin 4, (∏ i, amp A B (s i)) * γ ^ ((wsum s).natAbs ^ 2)

noncomputable def dco (n : ℕ) : ℝ := (-1) ^ n / ((n + 1) * (n + 2))

lemma log_series {e : ℝ} (he : |e| < 1) :
    HasSum (fun n : ℕ => dco n * e ^ (n + 2)) ((1 + e) * Real.log (1 + e) - e) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := -e) (by simpa using he)
  rw [sub_neg_eq_add] at h
  have hL : HasSum (fun n : ℕ => -((-e) ^ (n + 1) / ((n : ℝ) + 1))) (Real.log (1 + e)) := by
    simpa using h.neg
  have h1 := (hasSum_nat_add_iff' 1).mpr hL
  have h2 := hL.mul_left e
  have h3 := h1.add h2
  have e0 : Real.log (1 + e) - ∑ i ∈ Finset.range 1, -((-e) ^ (i + 1) / ((i : ℝ) + 1))
      + e * Real.log (1 + e) = (1 + e) * Real.log (1 + e) - e := by
    simp; ring
  rw [e0] at h3
  refine h3.congr_fun ?_ |>.mono_left le_rfl
  intro n
  unfold dco
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  push_cast
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
  field_simp
  ring

lemma eps_cexp (A B θ : ℝ) :
    ((2 * A * Real.cos θ + 2 * B * Real.cos (2 * θ) : ℝ) : ℂ)
      = ∑ c : Fin 4, ((amp A B c : ℝ) : ℂ) * Complex.exp ((freq c : ℂ) * θ * Complex.I) := by
  simp only [Fin.sum_univ_four, amp, freq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

lemma eps_pow (A B θ : ℝ) (j : ℕ) :
    (2 * A * Real.cos θ + 2 * B * Real.cos (2 * θ)) ^ j
      = ∑ s : Fin j → Fin 4, (∏ i, amp A B (s i)) * Real.cos ((wsum s : ℝ) * θ) := by
  have h : (((2 * A * Real.cos θ + 2 * B * Real.cos (2 * θ)) ^ j : ℝ) : ℂ)
      = ∑ s : Fin j → Fin 4, (((∏ i, amp A B (s i) : ℝ)) : ℂ) *
          Complex.exp (((wsum s : ℝ) * θ : ℝ) * Complex.I) := by
    rw [Complex.ofReal_pow, eps_cexp, Fintype.sum_pow]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Complex.ofReal_prod]
    congr 2
    unfold wsum
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_sum] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma gauss_eps_pow_integral {s : ℝ} (hs : 0 < s) (A B c : ℝ) (j : ℕ) :
    ∫ x, gauss s x * (2 * A * Real.cos (c * x) + 2 * B * Real.cos (2 * (c * x))) ^ j
      = U j A B (Real.exp (-(c ^ 2 * s) / 2)) := by
  have hint : ∀ k : ℝ, Integrable (fun x => gauss s x * Real.cos (k * x)) := by
    intro k
    refine (gauss_integrable hs).mono' (by unfold gauss; fun_prop) (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss_pos hs _)]
    exact mul_le_of_le_one_right (gauss_pos hs _).le (Real.abs_cos_le_one _)
  simp only [eps_pow, Finset.mul_sum]
  rw [integral_finsetSum _ (fun w _ => by
    have := (hint ((wsum w : ℝ) * c)).const_mul (∏ i, amp A B (w i))
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only; ring_nf)]
  unfold U
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : (fun x => gauss s x * ((∏ i, amp A B (w i)) * Real.cos ((wsum w : ℝ) * (c * x))))
      = fun x => (∏ i, amp A B (w i)) * (gauss s (x - 0) * Real.cos (((wsum w : ℝ) * c) * x)) := by
    funext x; rw [sub_zero]; ring_nf
  rw [e, integral_const_mul, gauss_cos_integral hs]
  simp only [mul_zero, Real.cos_zero, one_mul]
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  ring

end MO501605

end PartE

section PartF

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real

namespace MO501605

noncomputable def Gof (v t : ℝ) : ℝ := Real.exp (-((2 * π * kap v t) ^ 2 * (v + t)) / 2)

noncomputable def epsf (v t x : ℝ) : ℝ :=
  2 * Aof v t * Real.cos (2 * π * kap v t * x) + 2 * Bof v t * Real.cos (2 * (2 * π * kap v t * x))

lemma Tf_eq (v t x : ℝ) : Tf v t x = 1 + epsf v t x := by
  unfold Tf trig epsf; rw [mul_assoc (2 * π)]; ring

lemma epsf_abs {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x : ℝ) : |epsf v t x| ≤ 3 / 5 := by
  have hA := Aof_mem hv ht
  have hB := Bof_mem hv ht
  unfold pa at hA; unfold pb at hB
  unfold epsf
  have h1 := Real.neg_one_le_cos (2 * π * kap v t * x)
  have h2 := Real.cos_le_one (2 * π * kap v t * x)
  have h3 := Real.neg_one_le_cos (2 * (2 * π * kap v t * x))
  have h4 := Real.cos_le_one (2 * (2 * π * kap v t * x))
  rw [abs_le]; constructor <;> nlinarith

lemma epsf_measurable (v t : ℝ) : Measurable (epsf v t) := by unfold epsf; fun_prop

lemma dco_abs (n : ℕ) : |dco n| ≤ 1 := by
  unfold dco
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem Jint_series {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    HasSum (fun n : ℕ => dco n * U (n + 2) (Aof v t) (Bof v t) (Gof v t))
      (Jint v t - U 1 (Aof v t) (Bof v t) (Gof v t)) := by
  have hs : 0 < v + t := by positivity
  set F : ℕ → ℝ → ℝ := fun n x => gauss (v + t) x * (dco n * epsf v t x ^ (n + 2)) with hF
  have hbound : ∀ n x, |dco n * epsf v t x ^ (n + 2)| ≤ (3 / 5 : ℝ) ^ (n + 2) := by
    intro n x
    rw [abs_mul, abs_pow]
    calc |dco n| * |epsf v t x| ^ (n + 2) ≤ 1 * (3 / 5 : ℝ) ^ (n + 2) := by
          gcongr
          · exact dco_abs n
          · exact epsf_abs hv ht x
      _ = _ := one_mul _
  have hF_int : ∀ n, Integrable (F n) := fun n =>
    gaussT_integrable hv ht _ (((epsf_measurable v t).pow_const _).const_mul _) _ (hbound n)
  have hgeo : Summable (fun n : ℕ => (3 / 5 : ℝ) ^ (n + 2)) := by
    have := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num))
    exact (summable_nat_add_iff 2).mpr this
  have hF_sum : Summable (fun n => ∫ x, ‖F n x‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_) hgeo
    have hi : Integrable (fun x => gauss (v + t) x * (3 / 5 : ℝ) ^ (n + 2)) :=
      (gauss_integrable hs).mul_const _
    calc ∫ x, ‖F n x‖ ≤ ∫ x, gauss (v + t) x * (3 / 5 : ℝ) ^ (n + 2) := by
          refine integral_mono (hF_int n).norm hi fun x => ?_
          simp only [hF, Real.norm_eq_abs, abs_mul, abs_of_pos (gauss_pos hs x)]
          rw [← abs_mul]
          exact mul_le_mul_of_nonneg_left (hbound n x) (gauss_pos hs x).le
      _ = (3 / 5 : ℝ) ^ (n + 2) := by
          rw [integral_mul_const]
          have := gauss_shift_integral hs 0
          simp only [sub_zero] at this
          rw [this, one_mul]
  have key := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hterm : ∀ n, ∫ x, F n x = dco n * U (n + 2) (Aof v t) (Bof v t) (Gof v t) := by
    intro n
    have := gauss_eps_pow_integral hs (Aof v t) (Bof v t) (2 * π * kap v t) (n + 2)
    unfold Gof
    rw [← this, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hF, epsf]; ring
  have hsum : ∀ x, ∑' n, F n x
      = gauss (v + t) x * (Tf v t x * Real.log (Tf v t x)) - gauss (v + t) x * epsf v t x := by
    intro x
    have he : |epsf v t x| < 1 := lt_of_le_of_lt (epsf_abs hv ht x) (by norm_num)
    have := ((log_series he).mul_left (gauss (v + t) x)).tsum_eq
    simp only [hF]
    rw [this, Tf_eq]; ring
  simp only [hterm, hsum] at key
  have i1 : Integrable (fun x => gauss (v + t) x * (Tf v t x * Real.log (Tf v t x))) := by
    refine gaussT_integrable hv ht _ ((Tf_measurable v t).mul (Tf_measurable v t).log) (12 / 5)
      fun x => ?_
    rw [abs_mul]
    have h1 := Tf_bounds hv ht x
    have := abs_log_le_one h1.1 h1.2
    have hT : |Tf v t x| ≤ 8 / 5 := by rw [abs_of_nonneg (by linarith)]; exact h1.2
    nlinarith [abs_nonneg (Tf v t x), abs_nonneg (Real.log (Tf v t x))]
  have i2 : Integrable (fun x => gauss (v + t) x * epsf v t x) :=
    gaussT_integrable hv ht _ (epsf_measurable v t) _ (epsf_abs hv ht)
  rw [integral_sub i1 i2] at key
  have h1 : ∫ x, gauss (v + t) x * epsf v t x = U 1 (Aof v t) (Bof v t) (Gof v t) := by
    have := gauss_eps_pow_integral hs (Aof v t) (Bof v t) (2 * π * kap v t) 1
    unfold Gof
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [epsf, pow_one]
  rw [h1] at key
  exact key

end MO501605

end PartF

section PartG

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real

namespace MO501605

lemma amp_norm_sum {K : Type*} [NormedField K] (A B : K) :
    ∑ c : Fin 4, ‖amp A B c‖ = 2 * ‖A‖ + 2 * ‖B‖ := by
  simp [Fin.sum_univ_four, amp]; ring

lemma U_norm_le {K : Type*} [NormedField K] (j : ℕ) (A B γ : K) (hγ : ‖γ‖ ≤ 1) :
    ‖U j A B γ‖ ≤ (2 * ‖A‖ + 2 * ‖B‖) ^ j := by
  unfold U
  rw [← amp_norm_sum, Fintype.sum_pow]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul, norm_prod, norm_pow]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hγ)

noncomputable def cA : ℝ := (2 * π) ^ 2 / 2
noncomputable def cB : ℝ := (2 * (2 * π)) ^ 2 / 2
noncomputable def cG (v : ℝ) : ℝ := (2 * π * v) ^ 2 / 2

noncomputable def wC (v : ℝ) (z : ℂ) : ℂ := v * z * (v + z)⁻¹
noncomputable def AC (v : ℝ) (z : ℂ) : ℂ := pa * Complex.exp (-(cA : ℂ) * wC v z)
noncomputable def BC (v : ℝ) (z : ℂ) : ℂ := pb * Complex.exp (-(cB : ℂ) * wC v z)
noncomputable def GC (v : ℝ) (z : ℂ) : ℂ := Complex.exp (-(cG v : ℂ) * (v + z)⁻¹)

noncomputable def SC (v : ℝ) (z : ℂ) : ℂ :=
  U 1 (AC v z) (BC v z) (GC v z) + ∑' n : ℕ, (dco n : ℂ) * U (n + 2) (AC v z) (BC v z) (GC v z)

noncomputable def Sser (v t : ℝ) : ℝ :=
  U 1 (Aof v t) (Bof v t) (Gof v t) + ∑' n : ℕ, dco n * U (n + 2) (Aof v t) (Bof v t) (Gof v t)

lemma vz_ne {v : ℝ} (hv : 0 < v) {z : ℂ} (hz : 0 < z.re) : (v : ℂ) + z ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

lemma inv_re_nonneg {v : ℝ} (hv : 0 < v) {z : ℂ} (hz : 0 < z.re) : 0 ≤ ((v : ℂ) + z)⁻¹.re := by
  rw [Complex.inv_re]
  have : 0 < ((v : ℂ) + z).re := by simp; linarith
  have h2 := Complex.normSq_nonneg ((v : ℂ) + z)
  positivity

lemma wC_re_nonneg {v : ℝ} (hv : 0 < v) {z : ℂ} (hz : 0 < z.re) : 0 ≤ (wC v z).re := by
  unfold wC
  have hN : 0 < Complex.normSq ((v : ℂ) + z) := Complex.normSq_pos.mpr (vz_ne hv hz)
  rw [Complex.mul_re, Complex.inv_re, Complex.inv_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, zero_mul, sub_zero, zero_add, add_zero]
  have e : v * z.re * ((v + z.re) / Complex.normSq (↑v + z))
      - v * z.im * (-z.im / Complex.normSq (↑v + z))
      = v * (z.re * (v + z.re) + z.im ^ 2) / Complex.normSq (↑v + z) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ z.re * (v + z.re) + z.im ^ 2 := by nlinarith [sq_nonneg z.im]
  positivity

lemma exp_neg_norm_le {c : ℝ} (hc : 0 ≤ c) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖Complex.exp (-(c : ℂ) * w)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have : (-(c : ℂ) * w).re = -(c * w.re) := by simp
  rw [this, Real.exp_le_one_iff]
  nlinarith

lemma cA_nonneg : 0 ≤ cA := by unfold cA; positivity
lemma cB_nonneg : 0 ≤ cB := by unfold cB; positivity
lemma cG_nonneg (v : ℝ) : 0 ≤ cG v := by unfold cG; positivity

lemma AC_norm {v : ℝ} (hv : 0 < v) {z : ℂ} (hz : 0 < z.re) : ‖AC v z‖ ≤ pa := by
  unfold AC
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg pa_nonneg]
  exact mul_le_of_le_one_right pa_nonneg (exp_neg_norm_le cA_nonneg (wC_re_nonneg hv hz))

lemma BC_norm {v : ℝ} (hv : 0 < v) {z : ℂ} (hz : 0 < z.re) : ‖BC v z‖ ≤ pb := by
  unfold BC
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg pb_nonneg]
  exact mul_le_of_le_one_right pb_nonneg (exp_neg_norm_le cB_nonneg (wC_re_nonneg hv hz))

lemma GC_norm {v : ℝ} (hv : 0 < v) {z : ℂ} (hz : 0 < z.re) : ‖GC v z‖ ≤ 1 :=
  exp_neg_norm_le (cG_nonneg v) (inv_re_nonneg hv hz)

lemma UC_norm {v : ℝ} (hv : 0 < v) {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    ‖U j (AC v z) (BC v z) (GC v z)‖ ≤ (3 / 5 : ℝ) ^ j := by
  refine (U_norm_le j _ _ _ (GC_norm hv hz)).trans ?_
  have h1 := AC_norm hv hz
  have h2 := BC_norm hv hz
  unfold pa at h1; unfold pb at h2
  exact pow_le_pow_left₀ (by positivity) (by linarith) j

def RH : Set ℂ := {z | 0 < z.re}

lemma RH_open : IsOpen RH := isOpen_lt continuous_const Complex.continuous_re

lemma inv_diff {v : ℝ} (hv : 0 < v) : DifferentiableOn ℂ (fun z : ℂ => ((v : ℂ) + z)⁻¹) RH := by
  intro z hz
  have : DifferentiableAt ℂ (fun z : ℂ => ((v : ℂ) + z)⁻¹) z :=
    (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (v : ℂ) + z) z).inv (vz_ne hv hz)
  exact this.differentiableWithinAt

lemma wC_diff {v : ℝ} (hv : 0 < v) : DifferentiableOn ℂ (wC v) RH := by
  unfold wC
  exact (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => (v : ℂ) * z) RH).mul (inv_diff hv)

lemma AC_diff {v : ℝ} (hv : 0 < v) : DifferentiableOn ℂ (AC v) RH := by
  unfold AC
  exact (((wC_diff hv).const_mul _).cexp).const_mul _

lemma BC_diff {v : ℝ} (hv : 0 < v) : DifferentiableOn ℂ (BC v) RH := by
  unfold BC
  exact (((wC_diff hv).const_mul _).cexp).const_mul _

lemma GC_diff {v : ℝ} (hv : 0 < v) : DifferentiableOn ℂ (GC v) RH := by
  unfold GC
  exact ((inv_diff hv).const_mul _).cexp

lemma U_diff {s : Set ℂ} {A B γ : ℂ → ℂ} (hA : DifferentiableOn ℂ A s)
    (hB : DifferentiableOn ℂ B s) (hγ : DifferentiableOn ℂ γ s) (j : ℕ) :
    DifferentiableOn ℂ (fun z => U j (A z) (B z) (γ z)) s := by
  unfold U
  refine DifferentiableOn.fun_sum fun w _ => ?_
  refine DifferentiableOn.mul ?_ (hγ.pow _)
  refine DifferentiableOn.fun_finsetProd fun i _ => ?_
  generalize w i = c
  fin_cases c <;> simpa [amp] using (by assumption)

lemma SC_diff {v : ℝ} (hv : 0 < v) : DifferentiableOn ℂ (SC v) RH := by
  unfold SC
  refine (U_diff (AC_diff hv) (BC_diff hv) (GC_diff hv) 1).add ?_
  have hgeo : Summable (fun n : ℕ => (3 / 5 : ℝ) ^ (n + 2)) :=
    (summable_nat_add_iff 2).mpr
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num))
  refine Complex.differentiableOn_tsum_of_summable_norm hgeo
    (fun n => (U_diff (AC_diff hv) (BC_diff hv) (GC_diff hv) (n + 2)).const_mul _) RH_open
    (fun n z hz => ?_)
  rw [norm_mul, Complex.norm_real]
  calc ‖dco n‖ * ‖U (n + 2) (AC v z) (BC v z) (GC v z)‖ ≤ 1 * (3 / 5 : ℝ) ^ (n + 2) := by
        gcongr
        · exact dco_abs n
        · exact UC_norm hv hz _
    _ = _ := one_mul _

end MO501605

end PartG

section PartH

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real

namespace MO501605

lemma amp_ofReal (A B : ℝ) (c : Fin 4) : amp (A : ℂ) (B : ℂ) c = ((amp A B c : ℝ) : ℂ) := by
  fin_cases c <;> simp [amp]

lemma U_ofReal (j : ℕ) (A B γ : ℝ) : U j (A : ℂ) (B : ℂ) (γ : ℂ) = ((U j A B γ : ℝ) : ℂ) := by
  unfold U
  push_cast
  simp only [amp_ofReal]

lemma AC_ofReal (v t : ℝ) : AC v (t : ℂ) = ((Aof v t : ℝ) : ℂ) := by
  simp only [AC, Aof, wC, wv, cA]
  push_cast
  ring_nf

lemma BC_ofReal (v t : ℝ) : BC v (t : ℂ) = ((Bof v t : ℝ) : ℂ) := by
  simp only [BC, Bof, wC, wv, cB]
  push_cast
  ring_nf

lemma Gof_eq {v t : ℝ} (hv : 0 < v) (ht : 0 < t) : Gof v t = Real.exp (-(cG v) * (v + t)⁻¹) := by
  have : v + t ≠ 0 := by positivity
  unfold Gof kap cG
  congr 1
  field_simp

lemma GC_ofReal {v t : ℝ} (hv : 0 < v) (ht : 0 < t) : GC v (t : ℂ) = ((Gof v t : ℝ) : ℂ) := by
  rw [Gof_eq hv ht]
  simp only [GC]
  push_cast
  ring_nf

lemma SC_ofReal {v t : ℝ} (hv : 0 < v) (ht : 0 < t) : SC v (t : ℂ) = ((Sser v t : ℝ) : ℂ) := by
  unfold SC Sser
  rw [AC_ofReal, BC_ofReal, GC_ofReal hv ht]
  push_cast
  simp only [U_ofReal]

lemma Jint_eq_Sser {v t : ℝ} (hv : 0 < v) (ht : 0 < t) : Jint v t = Sser v t := by
  have := (Jint_series hv ht).tsum_eq
  unfold Sser
  rw [this]; ring

theorem negEntropy_explicit {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    OMA.S_mo_501605.negEntropy 1 (law v) t
      = -(Real.log (2 * π * (v + t))) / 2 - (m2 v + t) / (2 * (v + t)) - Real.log (Zc v)
        + Sser v t / Zc v := by
  rw [negEntropy_formula hv ht, Jint_eq_Sser hv ht, Real.log_sqrt (by positivity)]
  ring

lemma SC_re_contDiffAt {v : ℝ} (hv : 0 < v) (n : ℕ) {t0 : ℝ} (ht0 : 0 < t0) :
    ContDiffAt ℝ n (fun t : ℝ => (SC v (t : ℂ)).re) t0 := by
  have hA : AnalyticAt ℂ (SC v) (t0 : ℂ) :=
    (SC_diff hv).analyticAt (RH_open.mem_nhds (by simpa [RH] using ht0))
  have h1 : ContDiffAt ℂ n (SC v) (t0 : ℂ) := hA.contDiffAt
  have h2 : ContDiffAt ℝ n (SC v) (t0 : ℂ) := h1.restrict_scalars ℝ
  have h3 : ContDiffAt ℝ n (fun t : ℝ => SC v (t : ℂ)) t0 :=
    h2.comp t0 Complex.ofRealCLM.contDiff.contDiffAt
  exact Complex.reCLM.contDiff.contDiffAt.comp t0 h3

theorem negEntropy_contDiffOn {v : ℝ} (hv : 0 < v) (n : ℕ) :
    ContDiffOn ℝ n (OMA.S_mo_501605.negEntropy 1 (law v)) (Ioi 0) := by
  intro t0 ht0
  have ht0' : (0 : ℝ) < t0 := ht0
  apply ContDiffAt.contDiffWithinAt
  have hS := SC_re_contDiffAt hv n ht0'
  have hZ := (Zc_pos v).ne'
  have hlog : ContDiffAt ℝ n (fun t : ℝ => Real.log (2 * π * (v + t))) t0 :=
    ContDiffAt.log (by fun_prop) (by positivity)
  have hdiv : ContDiffAt ℝ n (fun t : ℝ => (m2 v + t) / (2 * (v + t))) t0 :=
    ContDiffAt.div (by fun_prop) (by fun_prop) (by positivity)
  have h : ContDiffAt ℝ n (fun t : ℝ =>
      -(Real.log (2 * π * (v + t))) / 2 - (m2 v + t) / (2 * (v + t)) - Real.log (Zc v)
        + (SC v (t : ℂ)).re / Zc v) t0 :=
    (((hlog.neg.div_const 2).sub hdiv).sub contDiffAt_const).add (hS.div_const _)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht0'] with t ht
  rw [negEntropy_explicit hv ht, SC_ofReal hv ht, Complex.ofReal_re]

end MO501605

end PartH

section PartI

open Finset

namespace MO501605

lemma alt_binom (m : ℕ) (y : ℝ) :
    ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * (m.choose k) * y ^ k = (1 - y) ^ m := by
  have := add_pow (-y) 1 m
  rw [show (-y + 1) = 1 - y by ring] at this
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [neg_pow]; ring

lemma sum_coef_pow (m E : ℕ) (q0 rq : ℝ) :
    ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * (m.choose k) * (q0 * rq ^ k) ^ E
      = q0 ^ E * (1 - rq ^ E) ^ m := by
  rw [← alt_binom m (rq ^ E), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm E k]
  ring

lemma sum_words_succ {n : ℕ} (F : (Fin (n + 1) → Fin 4) → ℝ) :
    ∑ s, F s = ∑ c : Fin 4, ∑ s' : Fin n → Fin 4, F (Fin.cons c s') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin 4)) _ _ (fun p => rfl)).symm

lemma sum_words_zero (F : (Fin 0 → Fin 4) → ℝ) : ∑ s, F s = F Fin.elim0 :=
  (Fintype.sum_unique F).trans (congrArg F (Subsingleton.elim _ _))

lemma U1 (A B : ℝ) : U 1 A B 0 = 0 := by
  unfold U
  simp only [sum_words_succ, sum_words_zero, Fin.sum_univ_four]
  simp [wsum, amp, freq]

lemma U2 (A B : ℝ) : U 2 A B 0 = 2 * A ^ 2 + 2 * B ^ 2 := by
  unfold U
  simp only [sum_words_succ, sum_words_zero, Fin.sum_univ_four]
  simp [wsum, Fin.sum_univ_succ, Fin.prod_univ_succ, amp, freq]
  ring

lemma U3 (A B : ℝ) : U 3 A B 0 = 6 * A ^ 2 * B := by
  unfold U
  simp only [sum_words_succ, sum_words_zero, Fin.sum_univ_four]
  simp [wsum, Fin.sum_univ_succ, Fin.prod_univ_succ, amp, freq]
  ring

lemma U4 (A B : ℝ) : U 4 A B 0 = 6 * A ^ 4 + 24 * A ^ 2 * B ^ 2 + 6 * B ^ 4 := by
  unfold U
  simp only [sum_words_succ, sum_words_zero, Fin.sum_univ_four]
  simp [wsum, Fin.sum_univ_succ, Fin.prod_univ_succ, amp, freq]
  ring

def ee : Fin 4 → ℕ := ![1, 1, 4, 4]
def Esum {j : ℕ} (s : Fin j → Fin 4) : ℕ := ∑ i, ee (s i)

lemma amp_scale (q : ℝ) (c : Fin 4) : amp (pa * q) (pb * q ^ 4) c = amp pa pb c * q ^ ee c := by
  fin_cases c <;> simp [amp, ee]

lemma amp_nonneg (c : Fin 4) : 0 ≤ amp pa pb c := by
  fin_cases c <;> simp [amp, pa, pb]

lemma U_zero_scale (j : ℕ) (q : ℝ) :
    U j (pa * q) (pb * q ^ 4) 0
      = ∑ s : Fin j → Fin 4, if wsum s = 0 then (∏ i, amp pa pb (s i)) * q ^ Esum s else 0 := by
  unfold U
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [amp_scale, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  split_ifs with h
  · simp [h, Esum]
  · have : (wsum s).natAbs ^ 2 ≠ 0 := pow_ne_zero _ (Int.natAbs_ne_zero.mpr h)
    simp [zero_pow this]

noncomputable def Tw (m j : ℕ) (q0 rq : ℝ) : ℝ :=
  ∑ s : Fin j → Fin 4,
    if wsum s = 0 then (∏ i, amp pa pb (s i)) * (q0 ^ Esum s * (1 - rq ^ Esum s) ^ m) else 0

lemma sum_coef_U (m j : ℕ) (q0 rq : ℝ) :
    ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * (m.choose k) *
        U j (pa * (q0 * rq ^ k)) (pb * (q0 * rq ^ k) ^ 4) 0 = Tw m j q0 rq := by
  simp only [U_zero_scale, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold Tw
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rw [← sum_coef_pow m (Esum s) q0 rq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · simp

lemma Tw_nonneg (m j : ℕ) {q0 rq : ℝ} (hq0 : 0 ≤ q0) (hr0 : 0 ≤ rq) (hr1 : rq ≤ 1) :
    0 ≤ Tw m j q0 rq := by
  unfold Tw
  refine Finset.sum_nonneg fun s _ => ?_
  split_ifs
  · have h1 : 0 ≤ ∏ i, amp pa pb (s i) := Finset.prod_nonneg fun i _ => amp_nonneg _
    have h2 : rq ^ Esum s ≤ 1 := pow_le_one₀ hr0 hr1
    have h3 : (0 : ℝ) ≤ (1 - rq ^ Esum s) ^ m := pow_nonneg (by linarith) _
    positivity
  · exact le_rfl

lemma Tw_le (m j : ℕ) {q0 rq : ℝ} (hq0 : 0 ≤ q0) (hr0 : 0 ≤ rq) (hr1 : rq ≤ 1) :
    Tw m j q0 rq ≤ (2 * pa * q0 + 2 * pb * q0 ^ 4) ^ j := by
  have e : (2 * pa * q0 + 2 * pb * q0 ^ 4) ^ j
      = ∑ s : Fin j → Fin 4, ∏ i, (amp pa pb (s i) * q0 ^ ee (s i)) := by
    rw [← Fintype.sum_pow (fun c : Fin 4 => amp pa pb c * q0 ^ ee c)]
    congr 1
    simp [Fin.sum_univ_four, amp, ee]; ring
  rw [e]
  unfold Tw
  refine Finset.sum_le_sum fun s _ => ?_
  have h1 : 0 ≤ ∏ i, amp pa pb (s i) := Finset.prod_nonneg fun i _ => amp_nonneg _
  have hp : ∏ i, (amp pa pb (s i) * q0 ^ ee (s i)) = (∏ i, amp pa pb (s i)) * q0 ^ Esum s := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
  rw [hp]
  have hq : 0 ≤ q0 ^ Esum s := pow_nonneg hq0 _
  split_ifs
  · have h2 : rq ^ Esum s ≤ 1 := pow_le_one₀ hr0 hr1
    have h2' : 0 ≤ rq ^ Esum s := pow_nonneg hr0 _
    have h3 : (1 - rq ^ Esum s) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hq h3) h1
  · positivity

end MO501605

end PartI

section PartJ

open Finset

namespace MO501605

noncomputable def Sinf (q : ℝ) : ℝ :=
  U 1 (pa * q) (pb * q ^ 4) 0 + ∑' n : ℕ, dco n * U (n + 2) (pa * q) (pb * q ^ 4) 0

lemma U_real_bound (j : ℕ) {A B γ : ℝ} (hA : |A| ≤ pa) (hB : |B| ≤ pb) (hγ : |γ| ≤ 1) :
    |U j A B γ| ≤ (3 / 5 : ℝ) ^ j := by
  have h := U_norm_le j A B γ (by simpa using hγ)
  simp only [Real.norm_eq_abs] at h
  refine h.trans (pow_le_pow_left₀ (by positivity) ?_ j)
  unfold pa at hA; unfold pb at hB
  linarith

lemma scaled_bounds {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : |pa * q| ≤ pa ∧ |pb * q ^ 4| ≤ pb := by
  have h4 : q ^ 4 ≤ 1 := pow_le_one₀ hq0 hq1
  have h40 : 0 ≤ q ^ 4 := pow_nonneg hq0 _
  rw [abs_of_nonneg (mul_nonneg pa_nonneg hq0), abs_of_nonneg (mul_nonneg pb_nonneg h40)]
  exact ⟨mul_le_of_le_one_right pa_nonneg hq1, mul_le_of_le_one_right pb_nonneg h4⟩

lemma series_summable_of_bound {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ (3 / 5 : ℝ) ^ (n + 2)) :
    Summable (fun n => dco n * f n) := by
  have hgeo : Summable (fun n : ℕ => (3 / 5 : ℝ) ^ (n + 2)) :=
    (summable_nat_add_iff 2).mpr
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num))
  refine Summable.of_norm_bounded hgeo fun n => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc |dco n| * |f n| ≤ 1 * (3 / 5 : ℝ) ^ (n + 2) := by
        gcongr
        · exact dco_abs n
        · exact hf n
    _ = _ := one_mul _

lemma Sinf_hasSum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    HasSum (fun n : ℕ => dco n * U (n + 2) (pa * q) (pb * q ^ 4) 0) (Sinf q) := by
  have hs : Summable (fun n : ℕ => dco n * U (n + 2) (pa * q) (pb * q ^ 4) 0) :=
    series_summable_of_bound fun n =>
      U_real_bound _ (scaled_bounds hq0 hq1).1 (scaled_bounds hq0 hq1).2 (by simp)
  have := hs.hasSum
  unfold Sinf
  rwa [U1, zero_add]

lemma Tw2 (m : ℕ) (q0 rq : ℝ) :
    Tw m 2 q0 rq = 2 * pa ^ 2 * (q0 ^ 2 * (1 - rq ^ 2) ^ m)
      + 2 * pb ^ 2 * (q0 ^ 8 * (1 - rq ^ 8) ^ m) := by
  rw [← sum_coef_U, ← sum_coef_pow m 2, ← sum_coef_pow m 8, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [U2]; ring

lemma Tw3 (m : ℕ) (q0 rq : ℝ) :
    Tw m 3 q0 rq = 6 * pa ^ 2 * pb * (q0 ^ 6 * (1 - rq ^ 6) ^ m) := by
  rw [← sum_coef_U, ← sum_coef_pow m 6, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [U3]; ring

lemma Tw4 (m : ℕ) (q0 rq : ℝ) :
    Tw m 4 q0 rq = 6 * pa ^ 4 * (q0 ^ 4 * (1 - rq ^ 4) ^ m)
      + 24 * pa ^ 2 * pb ^ 2 * (q0 ^ 10 * (1 - rq ^ 10) ^ m)
      + 6 * pb ^ 4 * (q0 ^ 16 * (1 - rq ^ 16) ^ m) := by
  rw [← sum_coef_U, ← sum_coef_pow m 4, ← sum_coef_pow m 10, ← sum_coef_pow m 16, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [U4]; ring

/-- The limiting 32nd alternating difference is negative. -/
theorem Sinf_cert :
    ∑ k ∈ range (32 + 1), (-1 : ℝ) ^ k * (Nat.choose 32 k) * Sinf (1 / 25 * (7 / 10) ^ k) < 0 := by
  set S := ∑ k ∈ range (32 + 1), (-1 : ℝ) ^ k * (Nat.choose 32 k) * Sinf (1 / 25 * (7 / 10) ^ k)
    with hSdef
  set a : ℕ → ℝ := fun n => dco n * Tw 32 (n + 2) (1 / 25) (7 / 10) with ha
  have hS : HasSum a S := by
    have h1 : ∀ k ∈ range (32 + 1), HasSum (fun n : ℕ => (-1 : ℝ) ^ k * (Nat.choose 32 k) *
        (dco n * U (n + 2) (pa * (1 / 25 * (7 / 10) ^ k)) (pb * (1 / 25 * (7 / 10) ^ k) ^ 4) 0))
        ((-1 : ℝ) ^ k * (Nat.choose 32 k) * Sinf (1 / 25 * (7 / 10) ^ k)) := by
      intro k _
      have hq0 : (0 : ℝ) ≤ 1 / 25 * (7 / 10) ^ k := by positivity
      have hq1 : (1 / 25 * (7 / 10) ^ k : ℝ) ≤ 1 := by
        have : ((7 / 10 : ℝ)) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      exact (Sinf_hasSum hq0 hq1).mul_left _
    have h2 := hasSum_sum h1
    refine h2.congr_fun ?_ |>.mono_left le_rfl
    intro n
    simp only [ha]
    rw [← sum_coef_U, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hx : (2 * pa * (1 / 25) + 2 * pb * (1 / 25 : ℝ) ^ 4) = 15627 / 1953125 := by
    unfold pa pb; norm_num
  have htail : HasSum (fun n => a (n + 4)) (S - ∑ i ∈ range 4, a i) :=
    (hasSum_nat_add_iff' 4).mpr hS
  set x : ℝ := 15627 / 1953125 with hxdef
  have hgeo : HasSum (fun n : ℕ => x ^ 6 / 30 * x ^ n) (x ^ 6 / 30 * (1 - x)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num [hxdef]) (by norm_num [hxdef])).mul_left _
  have hle : S - ∑ i ∈ range 4, a i ≤ x ^ 6 / 30 * (1 - x)⁻¹ := by
    refine hasSum_le (fun n => ?_) htail hgeo
    simp only [ha]
    have h0 := Tw_nonneg 32 (n + 4 + 2) (q0 := 1 / 25) (rq := 7 / 10) (by norm_num) (by norm_num)
      (by norm_num)
    have h1 := Tw_le 32 (n + 4 + 2) (q0 := 1 / 25) (rq := 7 / 10) (by norm_num) (by norm_num)
      (by norm_num)
    rw [hx] at h1
    have hd : |dco (n + 4)| ≤ 1 / 30 := by
      unfold dco
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    calc dco (n + 4) * Tw 32 (n + 4 + 2) (1 / 25) (7 / 10)
        ≤ |dco (n + 4)| * Tw 32 (n + 4 + 2) (1 / 25) (7 / 10) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ 1 / 30 * x ^ (n + 4 + 2) := by gcongr
      _ = x ^ 6 / 30 * x ^ n := by ring
  have h5 := Tw_nonneg 32 5 (q0 := 1 / 25) (rq := 7 / 10) (by norm_num) (by norm_num)
    (by norm_num)
  have hfin : ∑ i ∈ range 4, a i + x ^ 6 / 30 * (1 - x)⁻¹ < 0 := by
    simp only [ha, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have d3 : dco 3 * Tw 32 (3 + 2) (1 / 25) (7 / 10) ≤ 0 := by
      have : dco 3 = -(1 / 20) := by unfold dco; norm_num
      rw [this]; nlinarith
    have main : dco 0 * Tw 32 (0 + 2) (1 / 25) (7 / 10) + dco 1 * Tw 32 (1 + 2) (1 / 25) (7 / 10)
        + dco 2 * Tw 32 (2 + 2) (1 / 25) (7 / 10) + x ^ 6 / 30 * (1 - x)⁻¹ < 0 := by
      rw [Tw2, Tw3, Tw4]
      unfold dco pa pb
      norm_num [hxdef]
    linarith
  linarith

end MO501605

end PartJ

section PartK

open MeasureTheory Set Filter Finset
open scoped Real Topology

namespace MO501605

lemma wv_tendsto (t : ℝ) (ht : 0 < t) : Tendsto (fun v : ℝ => wv v t) atTop (𝓝 t) := by
  have h : Tendsto (fun v : ℝ => t - t * t / (v + t)) atTop (𝓝 (t - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with v hv
  unfold wv
  have : v + t ≠ 0 := by positivity
  field_simp
  ring

lemma exp_neg_half_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun v : ℝ => Real.exp (-(c * v) / 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun v : ℝ => c * v / 2) atTop atTop :=
    (tendsto_id.const_mul_atTop hc).atTop_div_const (by norm_num)
  have := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  refine this.congr fun v => ?_
  simp only [Function.comp]
  congr 1; ring

lemma Zc_tendsto : Tendsto Zc atTop (𝓝 1) := by
  unfold Zc trig
  have h1 := exp_neg_half_tendsto (c := (2 * π) ^ 2) (by positivity)
  have h2 := exp_neg_half_tendsto (c := (2 * (2 * π)) ^ 2) (by positivity)
  have := ((tendsto_const_nhds (x := (1 : ℝ))).add
    (((h1.const_mul pa).const_mul 2).mul_const (Real.cos 0))).add
    (((h2.const_mul pb).const_mul 2).mul_const (Real.cos (2 * 0)))
  simp only [mul_zero, zero_mul, add_zero] at this
  refine this.congr fun v => ?_
  ring_nf

lemma Aof_tendsto (t : ℝ) (ht : 0 < t) :
    Tendsto (fun v : ℝ => Aof v t) atTop (𝓝 (pa * Real.exp (-(cA * t)))) := by
  unfold Aof
  have h := wv_tendsto t ht
  have hc : Continuous (fun w : ℝ => pa * Real.exp (-((2 * π) ^ 2 * w) / 2)) := by fun_prop
  have e : pa * Real.exp (-(cA * t)) = pa * Real.exp (-((2 * π) ^ 2 * t) / 2) := by
    unfold cA; congr 2; ring
  rw [e]
  exact (hc.tendsto t).comp h

lemma Bof_tendsto (t : ℝ) (ht : 0 < t) :
    Tendsto (fun v : ℝ => Bof v t) atTop (𝓝 (pb * Real.exp (-(cA * t)) ^ 4)) := by
  unfold Bof
  have h := wv_tendsto t ht
  have hc : Continuous (fun w : ℝ => pb * Real.exp (-((2 * (2 * π)) ^ 2 * w) / 2)) := by fun_prop
  have e : pb * Real.exp (-(cA * t)) ^ 4 = pb * Real.exp (-((2 * (2 * π)) ^ 2 * t) / 2) := by
    rw [← Real.exp_nat_mul]; unfold cA; congr 2; push_cast; ring_nf
  rw [e]
  exact (hc.tendsto t).comp h

lemma Gof_tendsto (t : ℝ) (ht : 0 < t) : Tendsto (fun v : ℝ => Gof v t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun v : ℝ => cG v * (v + t)⁻¹) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop t] with v hv
    have hv0 : 0 < v := lt_of_lt_of_le ht hv
    simp only [id]
    unfold cG
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hpi : (1 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [mul_pos hv0 hv0]
  have := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with v hv
  simp only [Function.comp]
  rw [Gof_eq hv ht]; congr 1; ring

lemma U_tendsto' {l : Filter ℝ} {A B G : ℝ → ℝ} {a b g : ℝ} (hA : Tendsto A l (𝓝 a))
    (hB : Tendsto B l (𝓝 b)) (hG : Tendsto G l (𝓝 g)) (j : ℕ) :
    Tendsto (fun v => U j (A v) (B v) (G v)) l (𝓝 (U j a b g)) := by
  unfold U
  refine tendsto_finsetSum _ fun s _ => ?_
  refine Tendsto.mul (tendsto_finsetProd _ fun i _ => ?_) (hG.pow _)
  generalize s i = c
  fin_cases c <;> simpa [amp] using (by assumption)

lemma U_tendsto (j : ℕ) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun v : ℝ => U j (Aof v t) (Bof v t) (Gof v t)) atTop
      (𝓝 (U j (pa * Real.exp (-(cA * t))) (pb * Real.exp (-(cA * t)) ^ 4) 0)) :=
  U_tendsto' (Aof_tendsto t ht) (Bof_tendsto t ht) (Gof_tendsto t ht) j

lemma Gof_abs_le (v t : ℝ) (hv : 0 < v) (ht : 0 < t) : |Gof v t| ≤ 1 := by
  unfold Gof
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have : 0 ≤ (2 * π * kap v t) ^ 2 * (v + t) := by positivity
  linarith

lemma Sser_tendsto (t : ℝ) (ht : 0 < t) :
    Tendsto (fun v : ℝ => Sser v t) atTop (𝓝 (Sinf (Real.exp (-(cA * t))))) := by
  unfold Sser Sinf
  refine (U_tendsto 1 t ht).add ?_
  have hgeo : Summable (fun n : ℕ => (3 / 5 : ℝ) ^ (n + 2)) :=
    (summable_nat_add_iff 2).mpr
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num))
  refine tendsto_tsum_of_dominated_convergence hgeo
    (fun n => (U_tendsto (n + 2) t ht).const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0] with v hv n
  rw [Real.norm_eq_abs, abs_mul]
  have hA := Aof_mem hv ht
  have hB := Bof_mem hv ht
  have hU := U_real_bound (n + 2) (A := Aof v t) (B := Bof v t) (γ := Gof v t)
    (by rw [abs_of_nonneg hA.1]; exact hA.2) (by rw [abs_of_nonneg hB.1]; exact hB.2)
    (Gof_abs_le v t hv ht)
  calc |dco n| * |U (n + 2) (Aof v t) (Bof v t) (Gof v t)| ≤ 1 * (3 / 5 : ℝ) ^ (n + 2) := by
        gcongr
        exact dco_abs n
    _ = _ := one_mul _

lemma log_diff_tendsto (t : ℝ) :
    Tendsto (fun v : ℝ => Real.log (2 * π * (v + t)) - Real.log (2 * π * v)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun v : ℝ => 1 + t / v) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at h1
  have h2 := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
  rw [Real.log_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-t))] with v hv
  have hv0 : 0 < v := lt_of_le_of_lt (le_max_left _ _) hv
  have hvt : 0 < v + t := by linarith [le_max_right 0 (-t)]
  simp only [Function.comp]
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp

lemma m2_bounds {v : ℝ} (hv : 0 < v) : 0 ≤ m2 v ∧ m2 v ≤ 2 * v := by
  unfold m2
  constructor
  · exact integral_nonneg fun u => mul_nonneg (pdens_nonneg hv u) (sq_nonneg u)
  · have h1 : ∫ u, pdens v u * u ^ 2 ≤ ∫ u, 8 / 5 * (gauss v u * u ^ 2) := by
      refine integral_mono (pdens_sq_integrable hv) ((gauss_mul_sq_integrable hv).const_mul _)
        fun u => ?_
      nlinarith [pdens_le hv u, sq_nonneg u]
    have h2 := (gauss_sq hv 0).2
    simp only [sub_zero] at h2
    rw [integral_const_mul, h2] at h1
    nlinarith

lemma m2_diff_tendsto (t : ℝ) (ht : 0 < t) :
    Tendsto (fun v : ℝ => (m2 v + t) / (2 * (v + t)) - m2 v / (2 * v)) atTop (𝓝 0) := by
  have hb : Tendsto (fun v : ℝ => t / (v + t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_gt_atTop 0] with v hv
  have hm := m2_bounds hv
  have e : (m2 v + t) / (2 * (v + t)) - m2 v / (2 * v) = t * (v - m2 v) / (2 * v * (v + t)) := by
    field_simp; ring
  rw [e, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ht,
    abs_of_pos (by positivity : 0 < 2 * v * (v + t)), div_le_div_iff₀ (by positivity) (by positivity)]
  have habs : |v - m2 v| ≤ v := by rw [abs_le]; constructor <;> linarith [hm.1, hm.2]
  nlinarith [mul_le_mul_of_nonneg_left habs ht.le, mul_pos ht hv, mul_pos hv hv]

end MO501605

end PartK

section PartL

open MeasureTheory Set Filter Finset
open scoped Real Topology

namespace MO501605

/-- If `F` is `C^m` on `(0,∞)` and `σ * F^(m) ≥ 0` there, then `σ * Δ_h^m F ≥ 0` there. -/
lemma fwdDiff_iter_sign (m : ℕ) : ∀ (F : ℝ → ℝ) (σ h : ℝ), 0 < h →
    ContDiffOn ℝ m F (Ioi 0) →
    (∀ t, 0 < t → 0 ≤ σ * iteratedDeriv m F t) →
    ∀ t, 0 < t → 0 ≤ σ * (fwdDiff h)^[m] F t := by
  induction m with
  | zero =>
    intro F σ h _ _ hs t ht
    simpa using hs t ht
  | succ m ih =>
    intro F σ h hh hF hs t ht
    have hopen : IsOpen (Ioi (0:ℝ)) := isOpen_Ioi
    rw [Function.iterate_succ_apply]
    have hshift : ContDiffOn ℝ (m + 1 : ℕ) (fun x => F (x + h)) (Ioi 0) := by
      have : ContDiffOn ℝ (m + 1 : ℕ) (fun x : ℝ => x + h) (Ioi 0) := by fun_prop
      exact hF.comp this (fun x hx => mem_Ioi.2 (by linarith [mem_Ioi.1 hx]))
    have hG : ContDiffOn ℝ m (fwdDiff h F) (Ioi 0) := by
      have h1 : ContDiffOn ℝ (m + 1 : ℕ) (fwdDiff h F) (Ioi 0) := hshift.sub hF
      exact h1.of_le (by norm_cast; omega)
    refine ih (fwdDiff h F) σ h hh hG ?_ t ht
    intro s hs0
    -- φ = m-th derivative of F, differentiable on (0,∞)
    have hφd : DifferentiableOn ℝ (iteratedDeriv m F) (Ioi 0) := by
      have := hF.differentiableOn_iteratedDerivWithin (m := m) (by norm_cast; omega)
        (uniqueDiffOn_Ioi 0)
      exact this.congr (fun x hx => (iteratedDerivWithin_of_isOpen hopen hx).symm)
    have hsub : Icc s (s + h) ⊆ Ioi 0 := fun x hx => mem_Ioi.2 (by linarith [hx.1])
    obtain ⟨ξ, hξ, hξe⟩ := exists_deriv_eq_slope (iteratedDeriv m F) (a := s) (b := s + h)
      (by linarith) (hφd.continuousOn.mono hsub)
      (hφd.mono (fun x hx => hsub ⟨hx.1.le, hx.2.le⟩))
    have hξ0 : 0 < ξ := by linarith [hξ.1]
    have e1 : iteratedDeriv m (fwdDiff h F) s
        = iteratedDeriv m F (s + h) - iteratedDeriv m F s := by
      have hs' : s ∈ Ioi (0:ℝ) := hs0
      have hsh : s + h ∈ Ioi (0:ℝ) := mem_Ioi.2 (by linarith)
      have c1 : ContDiffAt ℝ m (fun x => F (x + h)) s :=
        ((hshift.of_le (by norm_cast; omega)).contDiffAt (hopen.mem_nhds hs'))
      have c2 : ContDiffAt ℝ m F s :=
        ((hF.of_le (by norm_cast; omega)).contDiffAt (hopen.mem_nhds hs'))
      have : fwdDiff h F = (fun x => F (x + h)) - F := by
        funext x; simp [fwdDiff]
      rw [this, iteratedDeriv_sub c1 c2, iteratedDeriv_comp_add_const]
    rw [e1]
    have e2 : iteratedDeriv m F (s + h) - iteratedDeriv m F s
        = h * iteratedDeriv (m + 1) F ξ := by
      rw [iteratedDeriv_succ, hξe, add_sub_cancel_left]
      field_simp
    rw [e2]
    have := hs ξ hξ0
    nlinarith [mul_nonneg hh.le this]

/-- Reduction: `¬ main` follows from smoothness of `negEntropy 1 μ` on `(0,∞)` and one strict
inequality between the `m+1` values `negEntropy 1 μ (t + k h)`, `k = 0..m`. -/
theorem not_main_of_fwdDiff (μ : Measure (EuclideanSpace ℝ (Fin 1))) (hμ : IsProbabilityMeasure μ)
    (h2 : Integrable (fun y => ‖y‖ ^ 2) μ) (m : ℕ) (hm : 1 ≤ m) (t h : ℝ) (ht : 0 < t)
    (hh : 0 < h)
    (hsm : ContDiffOn ℝ m (OMA.S_mo_501605.negEntropy 1 μ) (Ioi 0))
    (hneg : (-1 : ℝ) ^ m * (fwdDiff h)^[m] (OMA.S_mo_501605.negEntropy 1 μ) t < 0) :
    ¬ (type_of% @OMA.S_mo_501605.main) := by
  intro hmain
  have := fwdDiff_iter_sign m (OMA.S_mo_501605.negEntropy 1 μ) ((-1) ^ m) h hh hsm
    (fun s hs => hmain 1 μ le_rfl hμ h2 m hm s hs) t ht
  linarith

/-- The same with the finite difference written out as a binomial sum. -/
theorem not_main_of_values (μ : Measure (EuclideanSpace ℝ (Fin 1))) (hμ : IsProbabilityMeasure μ)
    (h2 : Integrable (fun y => ‖y‖ ^ 2) μ) (m : ℕ) (hm : 1 ≤ m) (t h : ℝ) (ht : 0 < t)
    (hh : 0 < h)
    (hsm : ContDiffOn ℝ m (OMA.S_mo_501605.negEntropy 1 μ) (Ioi 0))
    (hneg : ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k) *
        OMA.S_mo_501605.negEntropy 1 μ (t + k * h) < 0) :
    ¬ (type_of% @OMA.S_mo_501605.main) := by
  refine not_main_of_fwdDiff μ hμ h2 m hm t h ht hh hsm ?_
  rw [fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
  refine lt_of_eq_of_lt (Finset.sum_congr rfl fun k hk => ?_) hneg
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have e : (-1 : ℝ) ^ m * (-1) ^ (m - k) = (-1) ^ k := by
    rw [← pow_add]
    have : m + (m - k) = k + 2 * (m - k) := by omega
    rw [this, pow_add, pow_mul]; norm_num
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, nsmul_eq_mul]
  rw [← e]; ring


noncomputable def Hn (v t : ℝ) : ℝ :=
  -(Real.log (2 * π * (v + t)) - Real.log (2 * π * v)) / 2
    - ((m2 v + t) / (2 * (v + t)) - m2 v / (2 * v)) + Sser v t / Zc v

noncomputable def Cv (v : ℝ) : ℝ :=
  -(Real.log (2 * π * v)) / 2 - m2 v / (2 * v) - Real.log (Zc v)

lemma Hn_tendsto (t : ℝ) (ht : 0 < t) :
    Tendsto (fun v : ℝ => Hn v t) atTop (𝓝 (Sinf (Real.exp (-(cA * t))))) := by
  have h := (((log_diff_tendsto t).neg.div_const 2).sub (m2_diff_tendsto t ht)).add
    ((Sser_tendsto t ht).div Zc_tendsto one_ne_zero)
  simp only [neg_zero, zero_div, sub_zero, zero_add, div_one] at h
  exact h

lemma negEntropy_split {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    OMA.S_mo_501605.negEntropy 1 (law v) t = Hn v t + Cv v := by
  rw [negEntropy_explicit hv ht]; unfold Hn Cv; ring

lemma coef_sum_zero : ∑ k ∈ range (32 + 1), (-1 : ℝ) ^ k * (Nat.choose 32 k) = 0 := by
  have := alt_binom 32 1
  simpa using this

lemma cA_pos : 0 < cA := by unfold cA; positivity

end MO501605

end PartL

open MeasureTheory Set Filter Finset in
open scoped Real Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501605.main) := by
  have hc := MO501605.cA_pos
  set t0 : ℝ := Real.log 25 / MO501605.cA with ht0def
  set h : ℝ := Real.log (10 / 7) / MO501605.cA with hhdef
  have ht0 : 0 < t0 := div_pos (Real.log_pos (by norm_num)) hc
  have hh : 0 < h := div_pos (Real.log_pos (by norm_num)) hc
  have hq : ∀ k : ℕ, Real.exp (-(MO501605.cA * (t0 + k * h))) = 1 / 25 * (7 / 10) ^ k := by
    intro k
    have e : -(MO501605.cA * (t0 + k * h)) = Real.log (1 / 25) + (k : ℝ) * Real.log (7 / 10) := by
      rw [ht0def, hhdef, show (1 / 25 : ℝ) = (25 : ℝ)⁻¹ by norm_num,
        show (7 / 10 : ℝ) = (10 / 7 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_inv]
      field_simp
      ring
    rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  have hT : Tendsto (fun v : ℝ => ∑ k ∈ range (32 + 1), (-1 : ℝ) ^ k * (Nat.choose 32 k) *
      MO501605.Hn v (t0 + k * h)) atTop
      (𝓝 (∑ k ∈ range (32 + 1), (-1 : ℝ) ^ k * (Nat.choose 32 k) *
        MO501605.Sinf (1 / 25 * (7 / 10) ^ k))) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    have hpos : 0 < t0 + k * h := by positivity
    have := (MO501605.Hn_tendsto (t0 + k * h) hpos).const_mul ((-1 : ℝ) ^ k * (Nat.choose 32 k))
    rwa [hq k] at this
  have hev := (tendsto_order.1 hT).2 0 MO501605.Sinf_cert
  obtain ⟨v, hneg, hv0⟩ := (hev.and (eventually_gt_atTop 0)).exists
  have : Fact (0 < v) := ⟨hv0⟩
  refine MO501605.not_main_of_values (MO501605.law v) MO501605.law_prob
    (MO501605.law_secondMoment hv0) 32 (by norm_num) t0 h ht0 hh
    (MO501605.negEntropy_contDiffOn hv0 32) ?_
  have e : ∑ k ∈ range (32 + 1), (-1 : ℝ) ^ k * (Nat.choose 32 k) *
        OMA.S_mo_501605.negEntropy 1 (MO501605.law v) (t0 + k * h)
      = ∑ k ∈ range (32 + 1), (-1 : ℝ) ^ k * (Nat.choose 32 k) * MO501605.Hn v (t0 + k * h) := by
    have : ∀ k ∈ range (32 + 1), (-1 : ℝ) ^ k * (Nat.choose 32 k) *
        OMA.S_mo_501605.negEntropy 1 (MO501605.law v) (t0 + k * h)
        = (-1 : ℝ) ^ k * (Nat.choose 32 k) * MO501605.Hn v (t0 + k * h)
          + ((-1 : ℝ) ^ k * (Nat.choose 32 k)) * MO501605.Cv v := by
      intro k _
      have hpos : 0 < t0 + k * h := by positivity
      rw [MO501605.negEntropy_split hv0 hpos]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul,
      MO501605.coef_sum_zero, zero_mul, add_zero]
  rw [e]
  exact hneg
