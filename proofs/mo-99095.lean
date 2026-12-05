import OMAStatements.S_mo_99095

open MeasureTheory Filter Topology Complex

theorem OMA.solution : type_of% @OMA.S_mo_99095.main := by
  intro σ x a hσ hx ha
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  set c : ℝ := min σ (a - σ) with hc
  have hc0 : 0 < c := lt_min hσ (by linarith)
  have hcσ : c ≤ σ := min_le_left _ _
  have hca : c ≤ a - σ := min_le_right _ _
  set m : ℝ := min (a ^ 2) 1 with hm
  have hm0 : 0 < m := lt_min (by positivity) one_pos
  set K : ℝ := 2 + 2 * (a ^ 2 + 1) / c ^ 2 with hK
  have hK0 : 0 < K := by positivity
  -- the dominating function
  set g : ℝ → ℝ := fun t => x ^ a * (2 * K ^ (1/4 : ℝ) / m) * (1 + ‖t‖ ^ 2) ^ (-(3/2 : ℝ) / 2)
      + x ^ a * (2 * Real.pi / m) * (1 + t ^ 2)⁻¹ with hg
  have hg_int : Integrable g := by
    refine Integrable.add ?_ ?_
    · exact (integrable_rpow_neg_one_add_norm_sq (by norm_num)).const_mul _
    · exact integrable_inv_one_add_sq.const_mul _
  have hmeas : ∀ τ : ℝ, AEStronglyMeasurable (OMA.S_mo_99095.integrand σ τ x a) := by
    intro τ
    unfold OMA.S_mo_99095.integrand
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hbound : ∀ τ t : ℝ, ‖OMA.S_mo_99095.integrand σ τ x a t‖ ≤ g t := by
    intro τ t
    set s : ℂ := (a : ℂ) + (t : ℂ) * I with hs
    set β : ℂ := (σ : ℂ) + (τ : ℂ) * I with hβ
    set N : ℝ := ‖s‖ with hN
    set A : ℝ := ‖s - β‖ with hA
    set B : ℝ := ‖-β‖ with hB
    set u : ℝ := 1 + t ^ 2 with hu
    have hu0 : 0 < u := by positivity
    have hN2 : N ^ 2 = a ^ 2 + t ^ 2 := by
      rw [hN, Complex.sq_norm, Complex.normSq_apply]; simp [hs]; ring
    have hN0 : 0 ≤ N := norm_nonneg _
    have hAlow : a - σ ≤ A := by
      have := Complex.abs_re_le_norm (s - β)
      have hre : (s - β).re = a - σ := by simp [hs, hβ]
      rw [hre] at this
      exact le_trans (le_abs_self _) this
    have hBlow : σ ≤ B := by
      have := Complex.abs_re_le_norm (-β)
      have hre : (-β).re = -σ := by simp [hβ]
      rw [hre, abs_neg] at this
      exact le_trans (le_abs_self _) this
    have hA0 : 0 < A := by linarith
    have hB0 : 0 < B := by linarith
    have hAB : A ≤ B + N := by
      have := norm_sub_le s β
      rw [hA, hB, norm_neg]; linarith
    have hBA : B ≤ A + N := by
      have h := norm_sub_le s (s - β)
      have e : s - (s - β) = β := by ring
      rw [e] at h
      rw [hA, hB, norm_neg]; linarith
    set R : ℝ := 1 + N / c with hR
    have hR1 : 1 ≤ R := by
      have : 0 ≤ N / c := div_nonneg hN0 hc0.le
      linarith
    have hR0 : 0 < R := by linarith
    have hNc : N ≤ N / c * B := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
      exact mul_le_mul_of_nonneg_left (by linarith) hN0
    have hNc' : N ≤ N / c * A := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
      exact mul_le_mul_of_nonneg_left (by linarith) hN0
    have hre_bd : |Real.log A - Real.log B| ≤ Real.log R := by
      have h1 : Real.log A ≤ Real.log R + Real.log B := by
        rw [← Real.log_mul hR0.ne' hB0.ne']
        exact Real.log_le_log hA0 (by rw [hR]; nlinarith)
      have h2 : Real.log B ≤ Real.log R + Real.log A := by
        rw [← Real.log_mul hR0.ne' hA0.ne']
        exact Real.log_le_log hB0 (by rw [hR]; nlinarith)
      rw [abs_sub_le_iff]; constructor <;> linarith
    have hRK : R ^ 2 ≤ K * u := by
      have hq : (N / c) ^ 2 = (a ^ 2 + t ^ 2) / c ^ 2 := by rw [div_pow, hN2]
      have hq2 : (a ^ 2 + t ^ 2) / c ^ 2 ≤ (a ^ 2 + 1) * u / c ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [hu]; nlinarith [sq_nonneg a, sq_nonneg t, sq_nonneg (a * t)]
      have hKu : K * u = 2 * u + 2 * ((a ^ 2 + 1) * u / c ^ 2) := by
        rw [hK]; field_simp
      rw [hKu, hR]
      nlinarith [sq_nonneg (N / c - 1)]
    have hlogR : Real.log R ≤ 2 * K ^ (1/4 : ℝ) * u ^ (1/4 : ℝ) := by
      have h1 := Real.log_le_rpow_div (sq_nonneg R) (show (0:ℝ) < 1/4 by norm_num)
      rw [Real.log_pow] at h1
      have h2 : (R ^ 2) ^ (1/4 : ℝ) ≤ K ^ (1/4 : ℝ) * u ^ (1/4 : ℝ) := by
        rw [← Real.mul_rpow hK0.le hu0.le]
        exact Real.rpow_le_rpow (sq_nonneg R) hRK (by norm_num)
      push_cast at h1
      linarith
    set L : ℂ := Complex.log (s - β) - Complex.log (-β) with hL
    have hLre : L.re = Real.log A - Real.log B := by simp [hL, Complex.log_re, hA, hB]
    have hLim : |L.im| ≤ 2 * Real.pi := by
      have : L.im = arg (s - β) - arg (-β) := by simp [hL, Complex.log_im]
      rw [this]
      have h1 := Complex.abs_arg_le_pi (s - β)
      have h2 := Complex.abs_arg_le_pi (-β)
      calc |arg (s - β) - arg (-β)| ≤ |arg (s - β)| + |arg (-β)| := abs_sub _ _
        _ ≤ 2 * Real.pi := by linarith
    have hLbd : ‖L‖ ≤ 2 * K ^ (1/4 : ℝ) * u ^ (1/4 : ℝ) + 2 * Real.pi := by
      have := Complex.norm_le_abs_re_add_abs_im L
      rw [hLre] at this
      linarith
    have hnorm : ‖OMA.S_mo_99095.integrand σ τ x a t‖ = ‖L‖ / N ^ 2 * x ^ a := by
      simp only [OMA.S_mo_99095.integrand]
      rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
        Complex.norm_I]
      simp [hs, hβ, hL, hN]
    have hmu : m * u ≤ N ^ 2 := by
      rw [hN2, hu, mul_add, mul_one]
      have h1 : m ≤ a ^ 2 := min_le_left _ _
      have h2 : m ≤ 1 := min_le_right _ _
      nlinarith [sq_nonneg t]
    have hmu0 : 0 < m * u := by positivity
    have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
    rw [hnorm]
    have step : ‖L‖ / N ^ 2 ≤ (2 * K ^ (1/4 : ℝ) * u ^ (1/4 : ℝ) + 2 * Real.pi) / (m * u) :=
      div_le_div₀ (by positivity) hLbd hmu0 hmu
    have hgt : g t = (2 * K ^ (1/4 : ℝ) * u ^ (1/4 : ℝ) + 2 * Real.pi) / (m * u) * x ^ a := by
      have hn : (1 + ‖t‖ ^ 2) = u := by rw [hu, Real.norm_eq_abs, sq_abs]
      have hr : u ^ (-(3/2 : ℝ) / 2) = u ^ (1/4 : ℝ) / u := by
        rw [show -(3/2 : ℝ) / 2 = 1/4 - 1 by norm_num, Real.rpow_sub hu0, Real.rpow_one]
      simp only [hg]
      rw [hn, hr, ← hu]
      field_simp
    rw [hgt]
    exact mul_le_mul_of_nonneg_right step hxa.le
  have hlim : ∀ t : ℝ, Tendsto (fun τ : ℝ => OMA.S_mo_99095.integrand σ τ x a t) atTop (𝓝 0) := by
    intro t
    have hinv : Tendsto (fun τ : ℝ => ((τ : ℂ))⁻¹) atTop (𝓝 0) := by
      have := ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero)
      simpa [Function.comp_def] using this
    have hlimI : ∀ w : ℂ, Tendsto (fun τ : ℝ => w * ((τ : ℂ))⁻¹ - I) atTop (𝓝 (-I)) := by
      intro w
      have := (hinv.const_mul w).sub_const I
      simpa using this
    have hslit : -I ∈ slitPlane := by simp [mem_slitPlane_iff]
    have hlogc := (continuousAt_clog hslit).tendsto
    have hL : Tendsto (fun τ : ℝ => Complex.log (((a : ℂ) + (t : ℂ) * I) - ((σ : ℂ) + (τ : ℂ) * I))
        - Complex.log (-((σ : ℂ) + (τ : ℂ) * I))) atTop (𝓝 0) := by
      have h1 := hlogc.comp (hlimI ((a : ℂ) - σ + t * I))
      have h2 := hlogc.comp (hlimI (-(σ : ℂ)))
      have h3 := h1.sub h2
      rw [sub_self] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with τ hτ
      have hτc : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
      have e1 : ((a : ℂ) + (t : ℂ) * I) - ((σ : ℂ) + (τ : ℂ) * I)
          = (τ : ℂ) * (((a : ℂ) - σ + t * I) * ((τ : ℂ))⁻¹ - I) := by
        field_simp; ring
      have e2 : -((σ : ℂ) + (τ : ℂ) * I) = (τ : ℂ) * (-(σ : ℂ) * ((τ : ℂ))⁻¹ - I) := by
        field_simp; ring
      have n1 : ((a : ℂ) - σ + t * I) * ((τ : ℂ))⁻¹ - I ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        rcases this with h | h <;> [linarith; linarith]
      have n2 : -(σ : ℂ) * ((τ : ℂ))⁻¹ - I ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp at this
      simp only [Function.comp_apply]
      rw [e1, e2, Complex.log_ofReal_mul hτ n1, Complex.log_ofReal_mul hτ n2]
      ring
    have := ((hL.div_const (((a : ℂ) + (t : ℂ) * I) ^ 2)).mul_const
      ((x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I))).mul_const I
    simpa [OMA.S_mo_99095.integrand] using this
  refine ⟨fun τ => hg_int.mono' (hmeas τ) (Eventually.of_forall (hbound τ)), ?_⟩
  have := tendsto_integral_filter_of_dominated_convergence (l := atTop) g
    (Eventually.of_forall hmeas) (Eventually.of_forall fun τ => Eventually.of_forall (hbound τ))
    hg_int (Eventually.of_forall hlim)
  simpa [OMA.S_mo_99095.contourIntegral] using this
