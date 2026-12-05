import OMAReductions.R_arxiv_2509_07792_R1_H2_R1_H4_R1

-- Step arxiv-2509.07792.R1.H2.R1.H4.R1.H2: hypothesis H2 of reduction arxiv-2509.07792.R1.H2.R1.H4.R1
-- Credit: @sonyafarmer54-art
-- H2 := ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t → ‖2 * (2 * Real.pi : ℂ) ^ (-(5 / 4 - t * I)) * Gamma (5 / 4 - t * I) * cos (Real.pi * (5 / 4 - t * I) / 2)‖ ≤ C * t ^ (3 / 4 : ℝ)

/-!
Stirling-type bound for the factor of the functional equation on the line `Re s = 5/4`, without
Stirling's formula. Put `F s = Gamma s * s ^ (-(s - 1 / 2))` on the strip `1/2 ≤ Re s ≤ 3/2`.

* On `Re s = 1/2` the reflection formula gives `|Gamma (1/2 + i t)|^2 = pi / cosh (pi t)`, and
  `|s ^ (-(i t))| = exp (t * arg s) ≤ exp (pi |t| / 2)`, so `|F s|^2 ≤ 2 pi`.
* On `Re s = 3/2` the functional equation `Gamma s = (s - 1) * Gamma (s - 1)` gives the same bound.
* Inside the strip `|Gamma s| ≤ Gamma (Re s)` gives a crude bound `|F s| ≤ K exp (pi |t| / 2)`, so
  the Phragmen-Lindelof principle yields `|F s| ≤ 3` in the whole strip.
* At `s = 5/4 - i t` this reads `|Gamma s| ≤ 3 |s|^(3/4) exp (t * arg s)`, where
  `t * arg s ≤ -(pi t / 2) + 5 pi / 8` by Jordan's inequality, while `|cos (pi s / 2)| ≤ exp (pi t / 2)`
  and `|(2 pi) ^ (-s)| = (2 pi) ^ (-5/4)`.
-/

open scoped Asymptotics

/-- The comparison function: Gamma divided by the Stirling main term `s ^ (s - 1 / 2)`. -/
noncomputable def OMA.gamF (s : ℂ) : ℂ := Complex.Gamma s * s ^ (-(s - 1 / 2))

/-- Reflection formula on the critical line: `|Gamma (1/2 + i t)|^2 = pi / cosh (pi t)`. -/
theorem OMA.gam_half (t : ℝ) :
    ‖Complex.Gamma (1 / 2 + t * Complex.I)‖ ^ 2 ≤ 2 * Real.pi * Real.exp (-(Real.pi * |t|)) := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = 1 / 2 + t * Complex.I := ⟨_, rfl⟩
  rw [← hz]
  have h1 : (1 : ℂ) - z = (starRingEnd ℂ) z := by
    rw [hz]
    apply Complex.ext <;> simp
    norm_num
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  rw [h1, Complex.Gamma_conj, Complex.mul_conj] at hrefl
  have hsin : Complex.sin (Real.pi * z) = ((Real.cosh (Real.pi * t) : ℝ) : ℂ) := by
    have e : (Real.pi : ℂ) * z = ((Real.pi * t : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 := by
      rw [hz]
      push_cast
      ring
    rw [e, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [hsin] at hrefl
  have hreal : Complex.normSq (Complex.Gamma z) = Real.pi / Real.cosh (Real.pi * t) := by
    exact_mod_cast hrefl
  rw [← Complex.normSq_eq_norm_sq, hreal]
  have hcosh : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
    rw [Real.cosh_eq]
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      have := Real.exp_pos (-(Real.pi * t))
      linarith
    · rw [h]
      have := Real.exp_pos (Real.pi * t)
      have e : Real.pi * -t = -(Real.pi * t) := by ring
      rw [e]
      linarith
  have hpos : 0 < Real.exp (Real.pi * |t|) / 2 := by positivity
  calc Real.pi / Real.cosh (Real.pi * t) ≤ Real.pi / (Real.exp (Real.pi * |t|) / 2) :=
        div_le_div_of_nonneg_left Real.pi_pos.le hpos hcosh
    _ = 2 * Real.pi * Real.exp (-(Real.pi * |t|)) := by
        rw [Real.exp_neg]
        field_simp

/-- In the right half plane `Im z * arg z` is at most `pi / 2 * |Im z|`. -/
theorem OMA.gam_arg (z : ℂ) (hz : 0 ≤ z.re) : z.im * Complex.arg z ≤ Real.pi / 2 * |z.im| := by
  have h := Complex.abs_arg_le_pi_div_two_iff.mpr hz
  calc z.im * Complex.arg z ≤ |z.im * Complex.arg z| := le_abs_self _
    _ = |z.im| * |Complex.arg z| := abs_mul _ _
    _ ≤ |z.im| * (Real.pi / 2) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = Real.pi / 2 * |z.im| := mul_comm _ _

theorem OMA.gamF_norm (s : ℂ) (hs : s ≠ 0) :
    ‖OMA.gamF s‖ =
      ‖Complex.Gamma s‖ * ‖s‖ ^ (-(s.re - 1 / 2)) * Real.exp (s.im * Complex.arg s) := by
  unfold OMA.gamF
  rw [norm_mul, Complex.norm_cpow_of_ne_zero hs]
  have h1 : (-(s - 1 / 2)).re = -(s.re - 1 / 2) := by simp
  have h2 : (-(s - 1 / 2)).im = -s.im := by simp
  rw [h1, h2, div_eq_mul_inv, ← Real.exp_neg]
  have h3 : -(Complex.arg s * -s.im) = s.im * Complex.arg s := by ring
  rw [h3, mul_assoc]

/-- The product of the Gamma value on the critical line and the exponential factor of the
comparison function is bounded. -/
theorem OMA.gam_core (w z : ℂ) (hw : w.re = 1 / 2) (hz : 0 ≤ z.re) (him : z.im = w.im) :
    ‖Complex.Gamma w‖ ^ 2 * Real.exp (z.im * Complex.arg z) ^ 2 ≤ 2 * Real.pi := by
  have hweq : w = 1 / 2 + (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hw]
  have hG := OMA.gam_half w.im
  rw [← hweq] at hG
  have hA := OMA.gam_arg z hz
  have hE : Real.exp (z.im * Complex.arg z) ^ 2 ≤ Real.exp (Real.pi * |w.im|) := by
    rw [sq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [him] at hA ⊢
    linarith
  calc ‖Complex.Gamma w‖ ^ 2 * Real.exp (z.im * Complex.arg z) ^ 2
      ≤ (2 * Real.pi * Real.exp (-(Real.pi * |w.im|))) * Real.exp (Real.pi * |w.im|) :=
        mul_le_mul hG hE (by positivity) (by positivity)
    _ = 2 * Real.pi := by
        rw [mul_assoc, ← Real.exp_add]
        simp

theorem OMA.gam_three (x : ℝ) (hx : 0 ≤ x) (h : x ^ 2 ≤ 2 * Real.pi) : x ≤ 3 := by
  by_contra hc
  push Not at hc
  have := Real.pi_lt_d2
  nlinarith

theorem OMA.gamF_left (z : ℂ) (hz : z.re = 1 / 2) : ‖OMA.gamF z‖ ≤ 3 := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    norm_num at hz
  apply OMA.gam_three _ (norm_nonneg _)
  rw [OMA.gamF_norm z hz0, hz]
  have e0 : -((1 : ℝ) / 2 - 1 / 2) = 0 := by norm_num
  rw [e0, Real.rpow_zero, mul_one, mul_pow]
  exact OMA.gam_core z z hz (by rw [hz]; norm_num) rfl

theorem OMA.gamF_right (z : ℂ) (hz : z.re = 3 / 2) : ‖OMA.gamF z‖ ≤ 3 := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = z - 1 := ⟨_, rfl⟩
  have hzw : z = w + 1 := by rw [hw]; ring
  have hwre : w.re = 1 / 2 := by
    rw [hw, Complex.sub_re, hz, Complex.one_re]
    norm_num
  have hwim : z.im = w.im := by rw [hzw]; simp
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hwre
    norm_num at hwre
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    norm_num at hz
  apply OMA.gam_three _ (norm_nonneg _)
  rw [OMA.gamF_norm z hz0, hz]
  have e1 : -((3 : ℝ) / 2 - 1 / 2) = -1 := by norm_num
  rw [e1, Real.rpow_neg_one]
  have hΓ : Complex.Gamma z = w * Complex.Gamma w := by
    rw [hzw, Complex.Gamma_add_one w hw0]
  rw [hΓ, norm_mul]
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hwz : ‖w‖ ≤ ‖z‖ := by
    have h2 : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hwre, hz,
        hwim]
      nlinarith
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg z]
  have hratio : ‖w‖ * ‖z‖⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hzpos).mpr hwz
  have hcore := OMA.gam_core w z hwre (by rw [hz]; norm_num) hwim
  calc (‖w‖ * ‖Complex.Gamma w‖ * ‖z‖⁻¹ * Real.exp (z.im * Complex.arg z)) ^ 2
      = (‖w‖ * ‖z‖⁻¹) ^ 2 * (‖Complex.Gamma w‖ ^ 2 * Real.exp (z.im * Complex.arg z) ^ 2) := by
        ring
    _ ≤ 1 * (2 * Real.pi) :=
        mul_le_mul (pow_le_one₀ (by positivity) hratio) hcore (by positivity) (by norm_num)
    _ = 2 * Real.pi := one_mul _

theorem OMA.gamF_diff (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ OMA.gamF s := by
  have h1 : DifferentiableAt ℂ Complex.Gamma s := by
    apply Complex.differentiableAt_Gamma
    intro m h
    have h' : s.re = -(m : ℝ) := by rw [h]; simp
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  have h2 : DifferentiableAt ℂ (fun s : ℂ => s ^ (-(s - 1 / 2))) s :=
    DifferentiableAt.cpow differentiableAt_id ((differentiableAt_id.sub_const _).neg)
      (Complex.mem_slitPlane_iff.mpr (Or.inl hs))
  exact h1.mul h2

theorem OMA.gamF_dcc :
    DiffContOnCl ℂ OMA.gamF (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ)) := by
  apply DifferentiableOn.diffContOnCl
  intro s hs
  have hcl : closure (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ)) ⊆
      Complex.re ⁻¹' Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ) :=
    closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re)
  have h := Set.mem_Icc.mp (hcl hs)
  exact (OMA.gamF_diff s (by have := h.1; linarith)).differentiableWithinAt

/-- The norm of Gamma is at most the real Gamma function of the real part. -/
theorem OMA.gam_norm_le (s : ℂ) (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := hx
  have e : (s - 1).re = s.re - 1 := by simp
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0, e]

/-- A crude bound in the strip, enough for the Phragmen-Lindelof principle. -/
theorem OMA.gamF_crude (z : ℂ) (h1 : 1 / 2 < z.re) (h2 : z.re < 3 / 2) :
    ‖OMA.gamF z‖ ≤ max (Real.Gamma (1 / 2)) (Real.Gamma (3 / 2)) * 2 *
      Real.exp (Real.pi / 2 * Real.exp (1 * |z.im|)) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at h1
    norm_num at h1
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [OMA.gamF_norm z hz0]
  have hA : ‖Complex.Gamma z‖ ≤ max (Real.Gamma (1 / 2)) (Real.Gamma (3 / 2)) := by
    refine (OMA.gam_norm_le z (by linarith)).trans ?_
    exact Real.convexOn_Gamma.le_max_of_mem_Icc (by norm_num [Set.mem_Ioi])
      (by norm_num [Set.mem_Ioi]) ⟨h1.le, h2.le⟩
  have hB : ‖z‖ ^ (-(z.re - 1 / 2)) ≤ 2 := by
    have hn : (1 / 2 : ℝ) ≤ ‖z‖ := by
      have := Complex.abs_re_le_norm z
      rw [abs_of_pos (by linarith)] at this
      linarith
    calc ‖z‖ ^ (-(z.re - 1 / 2)) ≤ (1 / 2 : ℝ) ^ (-(z.re - 1 / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hn (by linarith)
      _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = 2 := by
          rw [Real.rpow_neg_one]
          norm_num
  have hC : Real.exp (z.im * Complex.arg z) ≤ Real.exp (Real.pi / 2 * Real.exp (1 * |z.im|)) := by
    apply Real.exp_le_exp.mpr
    refine (OMA.gam_arg z (by linarith)).trans ?_
    have h := Real.add_one_le_exp |z.im|
    rw [one_mul]
    have hpi := Real.pi_pos
    nlinarith [abs_nonneg z.im]
  have hG0 : 0 ≤ max (Real.Gamma (1 / 2)) (Real.Gamma (3 / 2)) :=
    le_trans (norm_nonneg _) hA
  calc ‖Complex.Gamma z‖ * ‖z‖ ^ (-(z.re - 1 / 2)) * Real.exp (z.im * Complex.arg z)
      ≤ max (Real.Gamma (1 / 2)) (Real.Gamma (3 / 2)) * 2 *
        Real.exp (Real.pi / 2 * Real.exp (1 * |z.im|)) := by
        gcongr

theorem OMA.gamF_growth :
    ∃ c < Real.pi / ((3 / 2 : ℝ) - (1 / 2 : ℝ)), ∃ B, OMA.gamF =O[Filter.comap (_root_.abs ∘ Complex.im) Filter.atTop ⊓
      Filter.principal (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ))]
      fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
  refine ⟨1, ?_, Real.pi / 2, ?_⟩
  · have h : (3 / 2 : ℝ) - 1 / 2 = 1 := by norm_num
    rw [h, div_one]
    linarith [Real.pi_gt_three]
  · apply Asymptotics.IsBigO.of_bound (max (Real.Gamma (1 / 2)) (Real.Gamma (3 / 2)) * 2)
    apply Filter.eventually_inf_principal.mpr
    apply Filter.Eventually.of_forall
    intro z hz
    have hz' := Set.mem_Ioo.mp hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact OMA.gamF_crude z hz'.1 hz'.2

/-- Stirling-type bound in the strip `1/2 ≤ Re s ≤ 3/2`. -/
theorem OMA.gamF_le (z : ℂ) (h1 : (1 / 2 : ℝ) ≤ z.re) (h2 : z.re ≤ (3 / 2 : ℝ)) :
    ‖OMA.gamF z‖ ≤ 3 :=
  PhragmenLindelof.vertical_strip OMA.gamF_dcc OMA.gamF_growth
    (fun z hz => OMA.gamF_left z hz) (fun z hz => OMA.gamF_right z hz) h1 h2

/-- The argument of `5/4 - i t` is within `5 pi / (8 t)` of `-pi/2`. -/
theorem OMA.gam_arg_point (t : ℝ) (ht : 0 < t) :
    t * Complex.arg (5 / 4 - t * Complex.I) ≤ -(Real.pi / 2 * t) + 5 * Real.pi / 8 := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = 5 / 4 - t * Complex.I := ⟨_, rfl⟩
  rw [← hs]
  have hre : s.re = 5 / 4 := by rw [hs]; simp
  have him : s.im = -t := by rw [hs]; simp
  have hn2 : ‖s‖ ^ 2 = 25 / 16 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hnpos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hnt : t ≤ ‖s‖ := by
    have := Complex.abs_im_le_norm s
    rw [him, abs_neg, abs_of_pos ht] at this
    exact this
  rw [Complex.arg_of_re_nonneg (by rw [hre]; norm_num), him, neg_div, Real.arcsin_neg,
    Real.arcsin_eq_pi_div_two_sub_arccos]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = t / ‖s‖ := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hθ0 := Real.arccos_nonneg u
  have hθ1 : Real.arccos u ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hu0
  have hjordan := Real.mul_le_sin hθ0 hθ1
  rw [Real.sin_arccos] at hjordan
  have hsq : 1 - u ^ 2 = ((5 / 4) / ‖s‖) ^ 2 := by
    rw [hu, div_pow, div_pow, hn2]
    field_simp
    ring
  have hsqrt : Real.sqrt (1 - u ^ 2) = (5 / 4) / ‖s‖ := by
    rw [hsq]
    exact Real.sqrt_sq (by positivity)
  rw [hsqrt] at hjordan
  have h3 : (5 / 4 : ℝ) / ‖s‖ ≤ (5 / 4) / t :=
    div_le_div_of_nonneg_left (by norm_num) ht hnt
  have h4 : 2 / Real.pi * Real.arccos u ≤ (5 / 4) / t := hjordan.trans h3
  have h5 : t * Real.arccos u ≤ 5 * Real.pi / 8 := by
    have hpi := Real.pi_pos
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ t * Real.pi / 2)
    have e1 : t * Real.pi / 2 * (2 / Real.pi * Real.arccos u) = t * Real.arccos u := by
      field_simp
    have e2 : t * Real.pi / 2 * (5 / 4 / t) = 5 * Real.pi / 8 := by
      field_simp
      ring
    rw [e1, e2] at h6
    exact h6
  have e : t * -(Real.pi / 2 - Real.arccos u) = -(Real.pi / 2 * t) + t * Real.arccos u := by ring
  rw [e]
  linarith

theorem OMA.gam_norm_cos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos]
  have e1 : (z * Complex.I).re = -z.im := by simp
  have e2 : (-z * Complex.I).re = z.im := by simp
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, e1]
    exact Real.exp_le_exp.mpr (neg_le_abs _)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, e2]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  have h3 : ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2‖ =
      ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2 := by
    rw [norm_div]
    simp
  rw [h3]
  have h4 := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  linarith

theorem OMA.gam_main : ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
    ‖2 * (2 * Real.pi : ℂ) ^ (-(5 / 4 - t * Complex.I)) * Complex.Gamma (5 / 4 - t * Complex.I) *
      Complex.cos (Real.pi * (5 / 4 - t * Complex.I) / 2)‖ ≤ C * t ^ (3 / 4 : ℝ) := by
  refine ⟨2 * (2 * Real.pi) ^ (-(5 / 4 : ℝ)) * 3 * 2 ^ (3 / 4 : ℝ) * Real.exp (5 * Real.pi / 8), ?_⟩
  intro t ht
  have ht0 : 0 < t := by linarith
  have hargpt := OMA.gam_arg_point t ht0
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = 5 / 4 - t * Complex.I := ⟨_, rfl⟩
  rw [← hs] at hargpt ⊢
  have hre : s.re = 5 / 4 := by rw [hs]; simp
  have him : s.im = -t := by rw [hs]; simp
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hnpos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  -- the three factors
  have hpow : ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ = (2 * Real.pi) ^ (-(5 / 4 : ℝ)) := by
    have e : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re, hre]
  have hcos : ‖Complex.cos (Real.pi * s / 2)‖ ≤ Real.exp (Real.pi * t / 2) := by
    refine (OMA.gam_norm_cos_le _).trans (le_of_eq ?_)
    have e : ((Real.pi : ℂ) * s / 2).im = -(Real.pi * t / 2) := by
      simp [him]
      ring
    rw [e, abs_neg, abs_of_pos (by positivity)]
  have hF := OMA.gamF_le s (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  rw [OMA.gamF_norm s hs0, hre, him] at hF
  have hΓ : ‖Complex.Gamma s‖ ≤ 3 * (‖s‖ ^ (3 / 4 : ℝ) * Real.exp (t * Complex.arg s)) := by
    have e1 : ‖s‖ ^ (-((5 : ℝ) / 4 - 1 / 2)) * ‖s‖ ^ (3 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hnpos]
      norm_num
    have e2 : Real.exp (-t * Complex.arg s) * Real.exp (t * Complex.arg s) = 1 := by
      rw [← Real.exp_add]
      have : -t * Complex.arg s + t * Complex.arg s = 0 := by ring
      rw [this, Real.exp_zero]
    have e : ‖Complex.Gamma s‖ =
        ‖Complex.Gamma s‖ * ‖s‖ ^ (-((5 : ℝ) / 4 - 1 / 2)) * Real.exp (-t * Complex.arg s) *
          (‖s‖ ^ (3 / 4 : ℝ) * Real.exp (t * Complex.arg s)) := by
      calc ‖Complex.Gamma s‖
          = ‖Complex.Gamma s‖ * (‖s‖ ^ (-((5 : ℝ) / 4 - 1 / 2)) * ‖s‖ ^ (3 / 4 : ℝ)) *
            (Real.exp (-t * Complex.arg s) * Real.exp (t * Complex.arg s)) := by
            rw [e1, e2]
            ring
        _ = _ := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hF (by positivity)
  have hN : ‖s‖ ^ (3 / 4 : ℝ) ≤ 2 ^ (3 / 4 : ℝ) * t ^ (3 / 4 : ℝ) := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [hre, him, abs_neg, abs_of_pos ht0, abs_of_pos (by norm_num)] at h
    rw [← Real.mul_rpow (by norm_num) ht0.le]
    exact Real.rpow_le_rpow (norm_nonneg s) (by linarith) (by norm_num)
  have hE : Real.exp (t * Complex.arg s) * Real.exp (Real.pi * t / 2) ≤
      Real.exp (5 * Real.pi / 8) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [norm_mul, norm_mul, norm_mul, hpow]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have hA : 0 < (2 * Real.pi) ^ (-(5 / 4 : ℝ)) := by positivity
  calc 2 * (2 * Real.pi) ^ (-(5 / 4 : ℝ)) * ‖Complex.Gamma s‖ * ‖Complex.cos (Real.pi * s / 2)‖
      ≤ 2 * (2 * Real.pi) ^ (-(5 / 4 : ℝ)) *
          (3 * (‖s‖ ^ (3 / 4 : ℝ) * Real.exp (t * Complex.arg s))) *
          Real.exp (Real.pi * t / 2) := by
        gcongr
    _ = 2 * (2 * Real.pi) ^ (-(5 / 4 : ℝ)) * 3 * ‖s‖ ^ (3 / 4 : ℝ) *
          (Real.exp (t * Complex.arg s) * Real.exp (Real.pi * t / 2)) := by
        ring
    _ ≤ 2 * (2 * Real.pi) ^ (-(5 / 4 : ℝ)) * 3 * (2 ^ (3 / 4 : ℝ) * t ^ (3 / 4 : ℝ)) *
          Real.exp (5 * Real.pi / 8) := by
        gcongr
    _ = 2 * (2 * Real.pi) ^ (-(5 / 4 : ℝ)) * 3 * 2 ^ (3 / 4 : ℝ) * Real.exp (5 * Real.pi / 8) *
          t ^ (3 / 4 : ℝ) := by
        ring

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1.H2 :=
  OMA.gam_main
