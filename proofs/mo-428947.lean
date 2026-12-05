import OMAStatements.S_mo_428947
import Mathlib

/-!
Credit: André Schlichting's answer on https://mathoverflow.net/questions/428947
(the jump of `V` across the sphere `|x| = R` destroys any uniform LSI constant).
Here `d = 1`, `R = 1`, `ρ = 0`, `V ≡ -a` (constant, hence `Hess V = 0 ≥ 0`), and `f` a fixed bump
supported in `|x| < 1/2`.  Then `Z = ∫ e^{-u} ≥ e^a ∫_{|x|≥1} e^{-|x|²}` is huge while the
numerator/denominator integrals against `e^{-|x|²}` do not depend on `a`.
-/

open MeasureTheory OMA.S_mo_428947

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428947.main) := by
  intro h
  obtain ⟨C, hC, hall⟩ := h 1 le_rfl 1 0 one_pos le_rfl
  obtain ⟨b, hin, hout⟩ : ∃ b : ContDiffBump (0 : E 1), b.rIn = 1/4 ∧ b.rOut = 1/2 :=
    ⟨⟨1/4, 1/2, by norm_num, by norm_num⟩, rfl, rfl⟩
  have hG : Integrable (fun x : E 1 => Real.exp (-‖x‖^2)) := by
    first
    | (have h1 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 1)
          (b := (1:ℂ)) (by norm_num) 0 0
       have h2 := h1.norm
       refine h2.congr (ae_of_all _ fun x => ?_)
       simp [Complex.norm_exp, ← Complex.ofReal_pow])
    | (have h1 : Integrable (fun x : E 1 => Real.exp (-1 * ‖x‖^2)) :=
          integrable_exp_neg_mul_sq_norm one_pos
       simpa using h1)
    | (have h1 : Integrable (fun x : E 1 => Real.exp (-1 * ‖x‖^2)) :=
          Real.integrable_exp_neg_mul_sq_norm one_pos
       simpa using h1)
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = ∫ x : E 1, b x ^ 2 * Real.log (b x ^ 2) * Real.exp (-‖x‖^2) :=
    ⟨_, rfl⟩
  obtain ⟨M0, hM0def⟩ : ∃ M0 : ℝ, M0 = ∫ x : E 1, b x ^ 2 * Real.exp (-‖x‖^2) := ⟨_, rfl⟩
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℝ, D0 = ∫ x : E 1, ‖fderiv ℝ b x‖ ^ 2 * Real.exp (-‖x‖^2) :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : E 1 → ℝ,
      g = Set.indicator {y : E 1 | 1 ≤ ‖y‖} (fun y => Real.exp (-‖y‖^2)) := ⟨_, rfl⟩
  have gin : ∀ y : E 1, 1 ≤ ‖y‖ → g y = Real.exp (-‖y‖^2) := by
    intro y hy; rw [hg]; simp [Set.indicator, hy]
  have gout : ∀ y : E 1, ¬ 1 ≤ ‖y‖ → g y = 0 := by
    intro y hy; rw [hg]; simp [Set.indicator, hy]
  have hg0 : ∀ y, 0 ≤ g y := by
    intro y
    by_cases hy : 1 ≤ ‖y‖
    · rw [gin y hy]; exact (Real.exp_pos _).le
    · rw [gout y hy]
  have hgint : Integrable g := by
    rw [hg]
    exact hG.indicator (measurableSet_le measurable_const measurable_norm)
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = ∫ y, g y := ⟨_, rfl⟩
  have hpos : 0 < volume {y : E 1 | 1 < ‖y‖} := by
    refine (isOpen_lt continuous_const continuous_norm).measure_pos volume
      ⟨EuclideanSpace.single 0 2, ?_⟩
    show 1 < ‖EuclideanSpace.single (0 : Fin 1) (2 : ℝ)‖
    norm_num [EuclideanSpace.norm_single]
  have hs : {y : E 1 | 1 < ‖y‖} ⊆ Function.support g := by
    intro y hy
    have h1 : (1:ℝ) ≤ ‖y‖ := le_of_lt hy
    rw [Function.mem_support, gin y h1]
    exact (Real.exp_pos _).ne'
  have hGpos : 0 < G := by
    rw [hGdef]
    exact (integral_pos_iff_support_of_nonneg (fun y => hg0 y) hgint).mpr
      (lt_of_lt_of_le hpos (measure_mono hs))
  have hmint : Integrable (fun x : E 1 => b x ^ 2 * Real.exp (-‖x‖^2)) := by
    refine Integrable.mono' hG ((b.continuous.pow 2).mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hb2 : b x ^ 2 ≤ 1 := pow_le_one₀ (b.nonneg' x) b.le_one
    nlinarith [mul_nonneg (sub_nonneg.2 hb2) (Real.exp_pos (-‖x‖^2)).le]
  have hpos2 : 0 < volume (Metric.ball (0 : E 1) (1/4)) :=
    Metric.measure_ball_pos volume (0 : E 1) (by norm_num)
  have hs2 : Metric.ball (0 : E 1) (1/4) ⊆
      Function.support (fun x : E 1 => b x ^ 2 * Real.exp (-‖x‖^2)) := by
    intro y hy
    have h1 : b y = 1 := b.one_of_mem_closedBall (by rw [hin]; exact Metric.ball_subset_closedBall hy)
    simp [Function.mem_support, h1]
  have hM0 : 0 < M0 := by
    rw [hM0def]
    exact (integral_pos_iff_support_of_nonneg
      (fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hmint).mpr
      (lt_of_lt_of_le hpos2 (measure_mono hs2))
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = (2 * C * D0 - A0 + M0 * Real.log M0) / M0 := ⟨_, rfl⟩
  have hT : T * M0 = 2 * C * D0 - A0 + M0 * Real.log M0 := by
    rw [hTdef]; exact div_mul_cancel₀ _ hM0.ne'
  obtain ⟨a, ha0, ha1⟩ : ∃ a : ℝ, 0 ≤ a ∧ T - Real.log G + 1 ≤ a :=
    ⟨max 0 (T - Real.log G + 1), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨V, hV⟩ : ∃ V : E 1 → ℝ, V = fun _ => -a := ⟨_, rfl⟩
  have hVy : ∀ y, V y = -a := by intro y; rw [hV]
  have hu1 : ∀ y : E 1, u 1 V y = ‖y‖^2 + (if 1 ≤ ‖y‖ then -a else 0) := by
    intro y; unfold u; rw [hVy]
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∫ y : E 1, Real.exp (-u 1 V y) := ⟨_, rfl⟩
  have hmeas : Measurable (fun y : E 1 => Real.exp (-u 1 V y)) := by
    have : (fun y : E 1 => Real.exp (-u 1 V y)) =
        fun y => Real.exp (-(‖y‖^2 + if 1 ≤ ‖y‖ then -a else 0)) := by
      funext y; rw [hu1 y]
    rw [this]
    exact Real.measurable_exp.comp (Measurable.neg ((measurable_norm.pow_const 2).add
      (Measurable.ite (measurableSet_le measurable_const measurable_norm)
        measurable_const measurable_const)))
  have hint : Integrable (fun y : E 1 => Real.exp (-u 1 V y)) := by
    refine Integrable.mono' (hG.const_mul (Real.exp a)) hmeas.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hu1 y]
    split_ifs <;> linarith
  have hpt : ∀ y : E 1, Real.exp a * g y ≤ Real.exp (-u 1 V y) := by
    intro y
    by_cases hy : 1 ≤ ‖y‖
    · rw [gin y hy, hu1 y, if_pos hy, ← Real.exp_add]
      apply le_of_eq
      congr 1
      ring
    · rw [gout y hy, mul_zero]; exact (Real.exp_pos _).le
  have hZge : Real.exp a * G ≤ Z := by
    rw [hZ, hGdef, ← integral_const_mul]
    exact integral_mono (hgint.const_mul _) hint hpt
  have hZpos : 0 < Z := lt_of_lt_of_le (mul_pos (Real.exp_pos a) hGpos) hZge
  have hlogZ : a + Real.log G ≤ Real.log Z := by
    have := Real.log_le_log (mul_pos (Real.exp_pos a) hGpos) hZge
    rwa [Real.log_mul (Real.exp_pos a).ne' hGpos.ne', Real.log_exp] at this
  have hdens : ∀ x : E 1, ‖x‖ < 1 → dens 1 V x = Real.exp (-‖x‖^2) / Z := by
    intro x hx
    unfold dens
    rw [← hZ, hu1 x, if_neg (not_le.mpr hx)]
    simp
  have hdens0 : ∀ x : E 1, ¬ ‖x‖ < 1 → b x = 0 ∧ fderiv ℝ b x = 0 := by
    intro x hx
    have hx' : 1 ≤ ‖x‖ := not_lt.mp hx
    constructor
    · by_contra hne
      have hmem : x ∈ Function.support b := hne
      rw [b.support_eq, mem_ball_zero_iff, hout] at hmem
      linarith
    · have hev : (⇑b) =ᶠ[nhds x] fun _ => (0:ℝ) := by
        have hopen : IsOpen {y : E 1 | 1/2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds (show 1/2 < ‖x‖ by linarith)] with y hy
        by_contra hne
        have hmem : y ∈ Function.support b := hne
        rw [b.support_eq, mem_ball_zero_iff, hout] at hmem
        have hy' : 1/2 < ‖y‖ := hy
        linarith
      rw [hev.fderiv_eq]
      simp
  have p1 : ∀ x : E 1, b x ^ 2 * Real.log (b x ^ 2) * dens 1 V x
      = Z⁻¹ * (b x ^ 2 * Real.log (b x ^ 2) * Real.exp (-‖x‖^2)) := by
    intro x
    by_cases hx : ‖x‖ < 1
    · rw [hdens x hx]; ring
    · obtain ⟨h0, _⟩ := hdens0 x hx
      simp [h0]
  have p2 : ∀ x : E 1, b x ^ 2 * dens 1 V x = Z⁻¹ * (b x ^ 2 * Real.exp (-‖x‖^2)) := by
    intro x
    by_cases hx : ‖x‖ < 1
    · rw [hdens x hx]; ring
    · obtain ⟨h0, _⟩ := hdens0 x hx
      simp [h0]
  have p3 : ∀ x : E 1, ‖fderiv ℝ b x‖ ^ 2 * dens 1 V x
      = Z⁻¹ * (‖fderiv ℝ b x‖ ^ 2 * Real.exp (-‖x‖^2)) := by
    intro x
    by_cases hx : ‖x‖ < 1
    · rw [hdens x hx]; ring
    · obtain ⟨_, h1⟩ := hdens0 x hx
      simp [h1]
  have e1 : ∫ x : E 1, b x ^ 2 * Real.log (b x ^ 2) * dens 1 V x = Z⁻¹ * A0 := by
    rw [hA0, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ p1)
  have e2 : ∫ x : E 1, b x ^ 2 * dens 1 V x = Z⁻¹ * M0 := by
    rw [hM0def, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ p2)
  have e3 : ∫ x : E 1, ‖fderiv ℝ b x‖ ^ 2 * dens 1 V x = Z⁻¹ * D0 := by
    rw [hD0, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ p3)
  have hVc : ContDiff ℝ 2 V := by rw [hV]; exact contDiff_const
  have hH : ∀ x : E 1, 1 < ‖x‖ → ∀ v : E 1,
      (0:ℝ) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v := by
    intro x _ v
    rw [hV]
    simp
  have key := hall V hVc hH b b.contDiff b.hasCompactSupport
  rw [e1, e2, e3] at key
  rw [Real.log_mul (inv_ne_zero hZpos.ne') hM0.ne', Real.log_inv] at key
  have k2 : A0 - M0 * (-Real.log Z + Real.log M0) ≤ 2 * C * D0 := by
    have hm := mul_le_mul_of_nonneg_left key hZpos.le
    have l1 : Z * (Z⁻¹ * A0 - Z⁻¹ * M0 * (-Real.log Z + Real.log M0))
        = A0 - M0 * (-Real.log Z + Real.log M0) := by
      field_simp
    have l2 : Z * (2 * C * (Z⁻¹ * D0)) = 2 * C * D0 := by
      field_simp
    rw [l1, l2] at hm
    exact hm
  have k3 : M0 * Real.log Z ≤ M0 * T := by nlinarith
  have k4 : 0 < Real.log Z - T := by linarith
  nlinarith [mul_pos hM0 k4]
