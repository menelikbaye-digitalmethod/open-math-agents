import OMAStatements.S_mo_368693
import Mathlib

open Filter Topology MeasureTheory Complex
open OMA.S_mo_368693

namespace OMA.P_mo_368693


/-- The integrand: `exp (exp s * (z - s) + s)`. -/
noncomputable def h (z s : ℂ) : ℂ := cexp (cexp s * (z - s) + s)

/-- The entire function: the Laplace transform of `t ^ (-t)` after the substitution `t = exp s`. -/
noncomputable def F (z : ℂ) : ℂ := ∫ σ : ℝ, h z (σ : ℂ)

/-- `exp σ * (A - σ)` is bounded above. -/
lemma L1 (A : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, Real.exp σ * (A - σ) ≤ C := by
  refine ⟨Real.exp |A| * |A| + |A| + 1, by positivity, fun σ => ?_⟩
  have hA := le_abs_self A
  have hA0 := abs_nonneg A
  have he := Real.exp_pos σ
  have hP : 0 ≤ Real.exp |A| * |A| := by positivity
  rcases le_or_gt A σ with h1 | h1
  · have : Real.exp σ * (A - σ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)
    linarith
  · rcases le_or_gt 0 σ with h2 | h2
    · have h3 : Real.exp σ ≤ Real.exp |A| := Real.exp_le_exp.mpr (by linarith)
      have : Real.exp σ * (A - σ) ≤ Real.exp |A| * |A| :=
        mul_le_mul h3 (by linarith) (by linarith) (Real.exp_pos _).le
      linarith
    · have h3 : Real.exp σ ≤ 1 := Real.exp_le_one_iff.mpr h2.le
      have h4 : Real.exp σ * Real.exp (-σ) = 1 := by rw [← Real.exp_add]; simp
      have h5 : -σ ≤ Real.exp (-σ) := by have := Real.add_one_le_exp (-σ); linarith
      have h6 : Real.exp σ * (-σ) ≤ Real.exp σ * Real.exp (-σ) :=
        mul_le_mul_of_nonneg_left h5 he.le
      have h7 : Real.exp σ * A ≤ |A| := by
        have : Real.exp σ * A ≤ Real.exp σ * |A| := mul_le_mul_of_nonneg_left hA he.le
        have : Real.exp σ * |A| ≤ 1 * |A| := mul_le_mul_of_nonneg_right h3 hA0
        linarith
      have : Real.exp σ * (A - σ) = Real.exp σ * A + Real.exp σ * (-σ) := by ring
      linarith

/-- `exp (-|σ|)` is integrable on the real line. -/
lemma integrable_G : Integrable (fun σ : ℝ => Real.exp (-|σ|)) := by
  have hb : Integrable (fun σ : ℝ => 2 * (1 + σ ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul 2
  refine hb.mono' (by fun_prop) (Eventually.of_forall fun σ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg]
  have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg σ)
  have h2 : |σ| ^ 2 = σ ^ 2 := sq_abs σ
  have h3 : (0:ℝ) < 1 + σ ^ 2 := by positivity
  rw [show (2:ℝ) * (1 + σ ^ 2)⁻¹ = ((1 + σ ^ 2) / 2)⁻¹ by field_simp]
  apply inv_anti₀ (by positivity)
  have := abs_nonneg σ
  nlinarith

/-- The real part of the exponent of `h`. -/
lemma h_norm (z : ℂ) (σ τ : ℝ) : ‖h z (σ + τ * I)‖ =
    Real.exp (Real.exp σ * (Real.cos τ * (z.re - σ) - Real.sin τ * (z.im - τ)) + σ) := by
  unfold h
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.exp_re, Complex.exp_im]
  ring

/-- Uniform bound of `h` and of `exp s * h` on horizontal strips of height less than `π / 2`. -/
lemma NB (R φ : ℝ) (hφ0 : 0 ≤ φ) (hφ : φ < Real.pi / 2) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ σ τ : ℝ, |τ| ≤ φ →
    ‖h z (σ + τ * I)‖ ≤ K * Real.exp (-|σ|) ∧
    ‖cexp (σ + τ * I) * h z (σ + τ * I)‖ ≤ K * Real.exp (-|σ|) := by
  have hc : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ⟩
  obtain ⟨C1, hC1, h1⟩ := L1 ((2 * R + 5) / Real.cos φ)
  obtain ⟨C2, hC2, h2⟩ := L1 (2 * R + 5)
  refine ⟨Real.exp (Real.cos φ * C1 + C2), (Real.exp_pos _).le, fun z hz σ τ hτ => ?_⟩
  have hx : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz
  have hy : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hz
  have hτ0 := abs_nonneg τ
  have hpi := Real.pi_lt_four
  have hcτ : Real.cos φ ≤ Real.cos τ := by
    rw [← Real.cos_abs τ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hτ0 (by linarith) hτ
  have hcτ1 : Real.cos τ ≤ 1 := Real.cos_le_one τ
  have hcx : Real.cos τ * z.re ≤ R := by
    have : |Real.cos τ * z.re| ≤ 1 * R := by
      rw [abs_mul]; exact mul_le_mul (Real.abs_cos_le_one τ) hx (abs_nonneg _) zero_le_one
    linarith [le_abs_self (Real.cos τ * z.re)]
  have hsy : -(Real.sin τ * z.im) ≤ R := by
    have : |Real.sin τ * z.im| ≤ 1 * R := by
      rw [abs_mul]; exact mul_le_mul (Real.abs_sin_le_one τ) hy (abs_nonneg _) zero_le_one
    linarith [neg_abs_le (Real.sin τ * z.im)]
  have hst : Real.sin τ * τ ≤ 2 := by
    have : |Real.sin τ * τ| ≤ 1 * 2 := by
      rw [abs_mul]; exact mul_le_mul (Real.abs_sin_le_one τ) (by linarith) (abs_nonneg _) zero_le_one
    linarith [le_abs_self (Real.sin τ * τ)]
  have he := Real.exp_pos σ
  set B := Real.cos τ * (z.re - σ) - Real.sin τ * (z.im - τ) with hB
  have hB3 : B + 3 ≤ 2 * R + 5 - Real.cos τ * σ := by rw [hB]; nlinarith
  have key : Real.exp σ * (B + 3) ≤ Real.cos φ * C1 + C2 := by
    rcases le_or_gt 0 σ with h0 | h0
    · have e1 : Real.exp σ * (B + 3) ≤ Real.exp σ * (2 * R + 5 - Real.cos φ * σ) := by
        apply mul_le_mul_of_nonneg_left _ he.le
        nlinarith
      have e2 : Real.exp σ * (2 * R + 5 - Real.cos φ * σ) =
          Real.cos φ * (Real.exp σ * ((2 * R + 5) / Real.cos φ - σ)) := by
        field_simp
      have e3 := mul_le_mul_of_nonneg_left (h1 σ) hc.le
      linarith
    · have e1 : Real.exp σ * (B + 3) ≤ Real.exp σ * (2 * R + 5 - σ) := by
        apply mul_le_mul_of_nonneg_left _ he.le
        nlinarith
      have e3 : 0 ≤ Real.cos φ * C1 := by positivity
      linarith [h2 σ]
  have hex : Real.exp σ * B + σ ≤ (Real.cos φ * C1 + C2) + (σ - 3 * Real.exp σ) := by
    have : Real.exp σ * (B + 3) = Real.exp σ * B + 3 * Real.exp σ := by ring
    linarith
  have hσ1 : σ - 3 * Real.exp σ ≤ -|σ| := by
    have := Real.add_one_le_exp σ
    rcases le_or_gt 0 σ with h0 | h0
    · rw [abs_of_nonneg h0]; linarith
    · rw [abs_of_neg h0]; linarith
  have hσ2 : σ + (σ - 3 * Real.exp σ) ≤ -|σ| := by
    have := Real.add_one_le_exp σ
    rcases le_or_gt 0 σ with h0 | h0
    · rw [abs_of_nonneg h0]; linarith
    · rw [abs_of_neg h0]; linarith
  have hn := h_norm z σ τ
  rw [← hB] at hn
  constructor
  · rw [hn, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [norm_mul, hn, Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp
    linarith

/-- `h z` is entire in the second variable. -/
lemma h_diff (z : ℂ) : Differentiable ℂ (h z) := by
  unfold h
  fun_prop

/-- Continuity of `h` along horizontal lines. -/
lemma h_cont (z : ℂ) (τ : ℝ) : Continuous (fun σ : ℝ => h z (σ + τ * I)) := by
  have := (h_diff z).continuous
  fun_prop

/-- Integrability of `h` along horizontal lines. -/
lemma h_int (z : ℂ) (φ : ℝ) (hφ : |φ| < Real.pi / 2) :
    Integrable (fun σ : ℝ => h z (σ + φ * I)) := by
  obtain ⟨K, _, hK⟩ := NB ‖z‖ |φ| (abs_nonneg φ) hφ
  refine (integrable_G.const_mul K).mono' (h_cont z φ).aestronglyMeasurable
    (Eventually.of_forall fun σ => ?_)
  exact (hK z le_rfl σ φ le_rfl).1

/-- Shifting the contour of integration from the real line to a horizontal line. -/
lemma shift (z : ℂ) (φ : ℝ) (hφ : |φ| < Real.pi / 2) :
    ∫ σ : ℝ, h z (σ : ℂ) = ∫ σ : ℝ, h z (σ + φ * I) := by
  obtain ⟨K, hK0, hK⟩ := NB ‖z‖ |φ| (abs_nonneg φ) hφ
  have hrect : ∀ T : ℝ, (∫ x : ℝ in (-T)..T, h z (x + (0:ℝ) * I)) -
      (∫ x : ℝ in (-T)..T, h z (x + φ * I)) +
      I • (∫ y : ℝ in (0:ℝ)..φ, h z ((T:ℝ) + y * I)) -
      I • (∫ y : ℝ in (0:ℝ)..φ, h z ((-T : ℝ) + y * I)) = 0 := by
    intro T
    have := integral_boundary_rect_eq_zero_of_differentiableOn (h z) ⟨-T, 0⟩ ⟨T, φ⟩
      (h_diff z).differentiableOn
    exact this
  have hpi : |(0:ℝ)| < Real.pi / 2 := by simpa using Real.pi_div_two_pos
  have t1 : Tendsto (fun T : ℝ => ∫ x : ℝ in (-T)..T, h z (x + (0:ℝ) * I)) atTop
      (𝓝 (∫ x : ℝ, h z (x + (0:ℝ) * I))) :=
    intervalIntegral_tendsto_integral (h_int z 0 hpi) tendsto_neg_atTop_atBot tendsto_id
  have t2 : Tendsto (fun T : ℝ => ∫ x : ℝ in (-T)..T, h z (x + φ * I)) atTop
      (𝓝 (∫ x : ℝ, h z (x + φ * I))) :=
    intervalIntegral_tendsto_integral (h_int z φ hφ) tendsto_neg_atTop_atBot tendsto_id
  have hGT : Tendsto (fun T : ℝ => K * Real.exp (-|T|) * |φ - 0|) atTop (𝓝 0) := by
    have : Tendsto (fun T : ℝ => Real.exp (-|T|)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_abs_atTop_atTop)
    simpa using (this.const_mul K).mul_const |φ - 0|
  have vb : ∀ S : ℝ, ‖∫ y : ℝ in (0:ℝ)..φ, h z ((S:ℝ) + y * I)‖ ≤ K * Real.exp (-|S|) * |φ - 0| := by
    intro S
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    refine (hK z le_rfl S y ?_).1
    rcases Set.mem_uIoc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1]; exact h2.trans (le_abs_self φ)
    · rw [abs_of_nonpos h2]; linarith [neg_abs_le φ]
  have t3 : Tendsto (fun T : ℝ => ∫ y : ℝ in (0:ℝ)..φ, h z ((T:ℝ) + y * I)) atTop (𝓝 0) :=
    squeeze_zero_norm vb hGT
  have t4 : Tendsto (fun T : ℝ => ∫ y : ℝ in (0:ℝ)..φ, h z ((-T:ℝ) + y * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) hGT
    simpa using vb (-T)
  have t5 := ((t1.sub t2).add (t3.const_smul I)).sub (t4.const_smul I)
  have t6 : Tendsto (fun _ : ℝ => (0:ℂ)) atTop (𝓝 ((∫ x : ℝ, h z (x + (0:ℝ) * I)) -
      (∫ x : ℝ, h z (x + φ * I)) + I • 0 - I • 0)) := by
    refine t5.congr fun T => ?_
    exact hrect T
  have t7 := tendsto_nhds_unique t6 tendsto_const_nhds
  simp at t7
  have : (∫ σ : ℝ, h z (σ : ℂ)) - ∫ σ : ℝ, h z (σ + φ * I) = 0 := by
    simpa using t7
  exact sub_eq_zero.mp this

/-- `F` is entire. -/
lemma F_diff : Differentiable ℂ F := by
  intro z0
  obtain ⟨K, hK0, hK⟩ := NB (‖z0‖ + 1) 0 le_rfl Real.pi_div_two_pos
  have hpi : |(0:ℝ)| < Real.pi / 2 := by simpa using Real.pi_div_two_pos
  have e0 : ∀ (z : ℂ) (σ : ℝ), h z (σ + (0:ℝ) * I) = h z σ := by intro z σ; simp
  have hint : ∀ z : ℂ, Integrable (fun σ : ℝ => h z (σ : ℂ)) := by
    intro z
    have := h_int z 0 hpi
    simpa using this
  have hcont : ∀ z : ℂ, Continuous (fun σ : ℝ => h z (σ : ℂ)) := by
    intro z
    have := h_cont z 0
    simpa using this
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (z : ℂ) (σ : ℝ) => h z (σ : ℂ)) (x₀ := z0) (s := Metric.ball z0 1)
    (bound := fun σ : ℝ => K * Real.exp (-|σ|))
    (F' := fun (z : ℂ) (σ : ℝ) => cexp (σ : ℂ) * h z (σ : ℂ))
    (Metric.ball_mem_nhds z0 one_pos)
    (Eventually.of_forall fun z => (hcont z).aestronglyMeasurable) (hint z0)
    (((Complex.continuous_exp.comp Complex.continuous_ofReal).mul (hcont z0)).aestronglyMeasurable)
    (Eventually.of_forall fun σ z hz => by
      have hz' : ‖z‖ ≤ ‖z0‖ + 1 := by
        have h1 : ‖z - z0‖ < 1 := by simpa [dist_eq_norm] using hz
        have h2 : ‖z‖ ≤ ‖z - z0‖ + ‖z0‖ := by simpa using norm_add_le (z - z0) z0
        linarith
      have := (hK z hz' σ 0 (by simp)).2
      simpa using this)
    (integrable_G.const_mul K)
    (Eventually.of_forall fun σ z _ => by
      unfold h
      have h1 : HasDerivAt (fun w : ℂ => cexp (σ : ℂ) * (w - σ) + σ) (cexp (σ : ℂ)) z := by
        have := (((hasDerivAt_id z).sub_const (σ : ℂ)).const_mul (cexp (σ : ℂ))).add_const (σ : ℂ)
        simpa using this
      exact h1.cexp.congr_deriv (mul_comm _ _))
  exact key.2.differentiableAt

/-- Decay of `F` along a ray, given a suitable angle of contour shift. -/
lemma decay (w : ℂ) (φ : ℝ) (hφ : |φ| < Real.pi / 2)
    (ha : Real.cos φ * w.re - Real.sin φ * w.im < 0) :
    Tendsto (fun r : ℝ => F ((r : ℂ) * w)) atTop (𝓝 0) := by
  have hF : ∀ r : ℝ, F ((r : ℂ) * w) = ∫ σ : ℝ, h ((r : ℂ) * w) (σ + φ * I) := fun r => shift _ φ hφ
  have hsplit : ∀ (r σ : ℝ), ‖h ((r : ℂ) * w) (σ + φ * I)‖ =
      Real.exp (r * (Real.exp σ * (Real.cos φ * w.re - Real.sin φ * w.im))) *
        ‖h 0 (σ + φ * I)‖ := by
    intro r σ
    rw [h_norm, h_norm, ← Real.exp_add]
    congr 1
    simp
    ring
  have key := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ))
    (l := (atTop : Filter ℝ))
    (F := fun (r : ℝ) (σ : ℝ) => h ((r : ℂ) * w) (σ + φ * I)) (f := fun _ => (0:ℂ))
    (fun σ : ℝ => ‖h 0 (σ + φ * I)‖)
    (Eventually.of_forall fun r => (h_cont _ φ).aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
      refine Eventually.of_forall fun σ => ?_
      rw [hsplit]
      have : Real.exp (r * (Real.exp σ * (Real.cos φ * w.re - Real.sin φ * w.im))) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact mul_nonpos_of_nonneg_of_nonpos hr
          (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos σ).le ha.le)
      exact mul_le_of_le_one_left (norm_nonneg _) this)
    (h_int 0 φ hφ).norm
    (Eventually.of_forall fun σ => by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [hsplit]
      have hneg : Real.exp σ * (Real.cos φ * w.re - Real.sin φ * w.im) < 0 :=
        mul_neg_of_pos_of_neg (Real.exp_pos σ) ha
      have t1 : Tendsto (fun r : ℝ => r * (Real.exp σ * (Real.cos φ * w.re - Real.sin φ * w.im)))
          atTop atBot := tendsto_id.atTop_mul_const_of_neg hneg
      have t2 := (Real.tendsto_exp_atBot.comp t1).mul_const ‖h 0 (σ + φ * I)‖
      simpa using t2)
  simp only [integral_zero] at key
  exact key.congr fun r => (hF r).symm

/-- Every direction other than the positive real axis admits a suitable angle. -/
lemma angle (w : ℂ) (hw : ‖w‖ = 1) (hw1 : w ≠ 1) : ∃ φ : ℝ, |φ| < Real.pi / 2 ∧
    Real.cos φ * w.re - Real.sin φ * w.im < 0 := by
  by_cases hy : w.im = 0
  · refine ⟨0, by simpa using Real.pi_div_two_pos, ?_⟩
    have h1 : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := Complex.sq_norm w
      rw [hw, Complex.normSq_apply] at this
      nlinarith
    rw [hy] at h1
    have h2 : w.re = 1 ∨ w.re = -1 := by
      have : (w.re - 1) * (w.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases h2 with h | h
    · exact absurd (Complex.ext (by simpa using h) (by simpa using hy)) hw1
    · simp [h]
  · set M : ℝ := (|w.re| + 1) / w.im with hM
    refine ⟨Real.arctan M, ?_, ?_⟩
    · rw [abs_lt]
      exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan M], Real.arctan_lt_pi_div_two M⟩
    · rw [Real.cos_arctan, Real.sin_arctan]
      have hs : 0 < Real.sqrt (1 + M ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hMy : M * w.im = |w.re| + 1 := by rw [hM]; field_simp
      have : 1 / Real.sqrt (1 + M ^ 2) * w.re - M / Real.sqrt (1 + M ^ 2) * w.im =
          (w.re - M * w.im) / Real.sqrt (1 + M ^ 2) := by field_simp
      rw [this, hMy]
      apply div_neg_of_neg_of_pos _ hs
      linarith [le_abs_self w.re]

/-- Growth of `F` along the positive real axis. -/
lemma growth : Tendsto (fun r : ℝ => ‖F (r : ℂ)‖) atTop atTop := by
  have hpi : |(0:ℝ)| < Real.pi / 2 := by simpa using Real.pi_div_two_pos
  have hlow : ∀ᶠ r : ℝ in atTop, Real.exp (r - 1) ≤ ‖F (r : ℂ)‖ := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    set g : ℝ → ℝ := fun σ => Real.exp (Real.exp σ * (r - σ) + σ) with hg
    have hgh : ∀ σ : ℝ, h (r : ℂ) (σ : ℂ) = ((g σ : ℝ) : ℂ) := by
      intro σ
      simp only [h, hg]
      push_cast
      rfl
    have hgint : Integrable g := by
      have h1 : Integrable (fun σ : ℝ => h (r : ℂ) (σ : ℂ)) := by
        simpa using h_int (r : ℂ) 0 hpi
      have h2 := h1.re
      refine h2.congr (Eventually.of_forall fun σ => ?_)
      simp [hgh]
    have hFr : F (r : ℂ) = ((∫ σ : ℝ, g σ : ℝ) : ℂ) := by
      unfold F
      simp_rw [hgh]
      exact integral_ofReal
    rw [hFr, Complex.norm_real, Real.norm_eq_abs]
    have hg0 : ∀ σ, 0 ≤ g σ := fun σ => (Real.exp_pos _).le
    have s1 : ∫ σ in (0:ℝ)..1, g σ ≤ ∫ σ : ℝ, g σ := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_le_integral hgint (Eventually.of_forall hg0)
    have s2 : ∫ σ in (0:ℝ)..1, Real.exp (r - 1) ≤ ∫ σ in (0:ℝ)..1, g σ := by
      apply intervalIntegral.integral_mono_on zero_le_one (by simp)
        (hgint.intervalIntegrable)
      intro σ hσ
      apply Real.exp_le_exp.mpr
      have h1 : 1 ≤ Real.exp σ := Real.one_le_exp hσ.1
      have h2 : 0 ≤ r - σ := by linarith [hσ.2]
      nlinarith [hσ.1, hσ.2]
    have s3 : ∫ σ in (0:ℝ)..1, Real.exp (r - 1) = Real.exp (r - 1) := by simp
    linarith [le_abs_self (∫ σ : ℝ, g σ)]
  refine tendsto_atTop_mono' atTop hlow ?_
  exact Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)

end OMA.P_mo_368693

open OMA.P_mo_368693 in
theorem OMA.solution : type_of% @OMA.S_mo_368693.main := by
  refine ⟨F, F_diff, fun w hw hw1 => ?_, growth⟩
  obtain ⟨φ, hφ, ha⟩ := angle w hw hw1
  exact decay w φ hφ ha
