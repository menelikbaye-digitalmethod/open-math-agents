import OMAStatements.S_mo_160930

namespace OMA.mo_160930_proof

open scoped Real BigOperators Topology
open Filter MeasureTheory Set

private noncomputable def gammaSeq (s : ℂ) (n : ℕ) : ℂ :=
  (n : ℂ) ^ s * (Nat.factorial n : ℂ) / ∏ j ∈ Finset.range (n + 1), (s + j)

private lemma continuousOn_cpow_mul_one_sub {u : ℂ} (hu : 0 < u.re) (k : ℕ) :
    ContinuousOn (fun x : ℝ => ((1 - x : ℝ) ^ k : ℂ) * (x : ℂ) ^ (u - 1 + 1)) (Icc 0 1) := by
  refine ContinuousOn.mul (by fun_prop) ?_
  intro x hx
  have hre : 0 < (u - 1 + 1).re := by simpa using hu
  have h_eq : (fun x : ℝ => (x : ℂ) ^ (u - 1 + 1)) = (fun z : ℂ => z ^ u) ∘ ((↑) : ℝ → ℂ) := by
    ext y; simp [sub_add_cancel]
  rw [h_eq]
  have hcont : ContinuousAt (fun z : ℂ => z ^ u) (x : ℂ) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simpa using hx.1)) hu
  exact (hcont.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt

private lemma integral_one_sub_pow_mul_cpow (k : ℕ) :
    ∀ u : ℂ, 0 < u.re →
      ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) ^ k : ℂ) * (x : ℂ) ^ (u - 1) =
        (Nat.factorial k : ℂ) / ∏ j ∈ Finset.range (k + 1), (u + j) := by
  induction k with
  | zero =>
    intro u hu
    have hu_ne : u ≠ 0 := by intro h; rw [h, Complex.zero_re] at hu; exact lt_irrefl 0 hu
    have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ u / u) (Icc 0 1) := by
      have := (continuousOn_cpow_mul_one_sub hu 0).div_const u
      simpa [sub_add_cancel] using this
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => (x : ℂ) ^ u / u) ((x : ℂ) ^ (u - 1)) x := by
      intro x hx
      have hx_slit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx.1)
      have hd : HasDerivAt (fun z : ℂ => z ^ u) (u * (x : ℂ) ^ (u - 1)) (x : ℂ) := by
        convert @HasDerivAt.cpow_const _ _ _ u (hasDerivAt_id (x : ℂ)) hx_slit using 1
        · simp only [id_eq]
        · simp only [id_eq, mul_one]
      have hdc : HasDerivAt (fun y : ℝ => (y : ℂ) ^ u) (u * (x : ℂ) ^ (u - 1)) x := by
        simpa [id_eq] using hd.comp_ofReal
      exact (hdc.div_const u).congr_deriv (by field_simp [hu_ne])
    have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (u - 1)) volume 0 1 := by
      refine intervalIntegral.intervalIntegrable_cpow' ?_
      simpa using hu
    have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont
      (fun x hx => hderiv x hx) hint
    have h0 : ((0 : ℝ) : ℂ) ^ u / u = 0 := by
      simp [Complex.zero_cpow hu_ne]
    have h1 : ((1 : ℝ) : ℂ) ^ u / u = 1 / u := by simp
    rw [h0, h1, sub_zero] at hev
    simpa [Nat.factorial_zero, Finset.prod_range_one] using hev
  | succ k ih =>
    intro u hu
    have hu_ne : u ≠ 0 := by intro h; rw [h, Complex.zero_re] at hu; exact lt_irrefl 0 hu
    have hu1 : 0 < (u + 1).re := by simp; linarith
    have ih_u1 := ih (u + 1) hu1
    let F_fn : ℝ → ℂ := fun x => ((1 - x : ℝ) ^ (k + 1) : ℂ) * ((x : ℂ) ^ u / u)
    have hF_cont : ContinuousOn F_fn (Icc 0 1) := by
      have := (continuousOn_cpow_mul_one_sub hu (k + 1)).div_const u
      simpa [F_fn, sub_add_cancel, mul_div_assoc] using this
    have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt F_fn
          (((1 - x : ℝ) ^ (k + 1) : ℂ) * (x : ℂ) ^ (u - 1) -
            ((k + 1 : ℂ) / u) * (((1 - x : ℝ) ^ k : ℂ) * (x : ℂ) ^ u)) x := by
      intro x hx
      have h1 : HasDerivAt (fun y : ℝ => ((1 - y : ℝ) ^ (k + 1) : ℂ))
          (-((k + 1 : ℂ) * ((1 - x : ℝ) ^ k : ℂ))) x := by
        have hsub : HasDerivAt (fun y : ℝ => ((1 - y : ℝ) : ℂ)) (-1) x := by
          simpa using ((hasDerivAt_id x).const_sub 1).ofReal_comp
        refine (hsub.pow (k + 1)).congr_deriv ?_
        simp only [Nat.add_sub_cancel]; push_cast; ring
      have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ u / u) ((x : ℂ) ^ (u - 1)) x := by
        have hx_slit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx.1)
        have hd : HasDerivAt (fun z : ℂ => z ^ u) (u * (x : ℂ) ^ (u - 1)) (x : ℂ) := by
          convert @HasDerivAt.cpow_const _ _ _ u (hasDerivAt_id (x : ℂ)) hx_slit using 1
          · simp only [id_eq]
          · simp only [id_eq, mul_one]
        have hdc : HasDerivAt (fun y : ℝ => (y : ℂ) ^ u) (u * (x : ℂ) ^ (u - 1)) x := by
          simpa [id_eq] using hd.comp_ofReal
        exact (hdc.div_const u).congr_deriv (by field_simp [hu_ne])
      exact (h1.mul h2).congr_deriv (by ring)
    have hint1 : IntervalIntegrable (fun x : ℝ => ((1 - x : ℝ) ^ (k + 1) : ℂ) * (x : ℂ) ^ (u - 1)) volume 0 1 := by
      refine IntervalIntegrable.continuousOn_mul ?_ (by fun_prop)
      refine intervalIntegral.intervalIntegrable_cpow' ?_
      simpa using hu
    have hint2 : IntervalIntegrable (fun x : ℝ => ((k + 1 : ℂ) / u) * (((1 - x : ℝ) ^ k : ℂ) * (x : ℂ) ^ u)) volume 0 1 := by
      refine IntervalIntegrable.const_mul ?_ _
      have h_eq : (fun x : ℝ => ((1 - x : ℝ) ^ k : ℂ) * (x : ℂ) ^ u) =
          (fun x : ℝ => ((1 - x : ℝ) ^ k : ℂ) * (x : ℂ) ^ ((u + 1) - 1)) := by
        ext x; simp
      rw [h_eq]
      refine IntervalIntegrable.continuousOn_mul ?_ (by fun_prop)
      refine intervalIntegral.intervalIntegrable_cpow' ?_
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont
      hF_deriv (hint1.sub hint2)
    have hF0 : F_fn 0 = 0 := by simp [F_fn, Complex.zero_cpow hu_ne]
    have hF1 : F_fn 1 = 0 := by simp [F_fn]
    rw [hF0, hF1, sub_zero, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul] at hev
    have h_eq : ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) ^ (k + 1) : ℂ) * (x : ℂ) ^ (u - 1) =
        ((k + 1 : ℂ) / u) * ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) ^ k : ℂ) * (x : ℂ) ^ u :=
      sub_eq_zero.mp hev
    rw [h_eq]
    have h_eq2 : ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) ^ k : ℂ) * (x : ℂ) ^ u =
        ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) ^ k : ℂ) * (x : ℂ) ^ ((u + 1) - 1) := by
      congr 1; ext x; simp
    rw [h_eq2, ih_u1]
    conv_rhs => rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, Nat.factorial_succ]
    have hprod : ∏ x ∈ Finset.range (k + 1), (u + ↑(x + 1)) =
        ∏ j ∈ Finset.range (k + 1), (u + 1 + ↑j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      push_cast; ring
    rw [hprod]
    push_cast
    ring

private lemma gammaSeq_eq_approx_integral {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    gammaSeq s n = ∫ x in (0 : ℝ)..n, (((1 - x / n : ℝ) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hcomp := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := (n : ℝ))
    (fun x : ℝ => (((1 - x : ℝ) ^ n : ℝ) : ℂ) * ((x * n : ℝ) : ℂ) ^ (s - 1)) hn_ne
  have hlhs : ∫ x in (0 : ℝ)..(n : ℝ), (((1 - x / n : ℝ) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) =
      ∫ x in (0 : ℝ)..(n : ℝ), (((1 - x / n : ℝ) ^ n : ℝ) : ℂ) * (((x / n) * n : ℝ) : ℂ) ^ (s - 1) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [div_mul_cancel₀ x hn_ne]
  rw [hlhs, hcomp, zero_div, div_self hn_ne]
  have hmul : (n : ℝ) • ∫ x in (0 : ℝ)..1, (((1 - x : ℝ) ^ n : ℝ) : ℂ) * ((x * n : ℝ) : ℂ) ^ (s - 1) =
      (n : ℂ) ^ s * ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) ^ n : ℂ) * (x : ℂ) ^ (s - 1) := by
    rw [Complex.real_smul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hcp : ((x * n : ℝ) : ℂ) ^ (s - 1) = (x : ℂ) ^ (s - 1) * (n : ℂ) ^ (s - 1) := by
      push_cast
      rw [← Complex.ofReal_natCast, Complex.mul_cpow_ofReal_nonneg hx.1 hn_pos.le]
    have hns : (n : ℂ) * (n : ℂ) ^ (s - 1) = (n : ℂ) ^ s := by
      conv_rhs => rw [show s = 1 + (s - 1) by ring, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn),
        Complex.cpow_one]
    rw [hcp]
    push_cast
    calc
      (n : ℂ) * (((1 - x : ℂ) ^ n) * ((x : ℂ) ^ (s - 1) * (n : ℂ) ^ (s - 1)))
          = ((n : ℂ) * (n : ℂ) ^ (s - 1)) * (((1 - x : ℂ) ^ n) * (x : ℂ) ^ (s - 1)) := by ring
      _ = (n : ℂ) ^ s * (((1 - x : ℂ) ^ n) * (x : ℂ) ^ (s - 1)) := by rw [hns]
  rw [hmul, integral_one_sub_pow_mul_cpow n s hs, gammaSeq, mul_div_assoc]

private lemma tendsto_one_sub_div_pow_exp_neg (x : ℝ) (hx : 0 < x) :
    Filter.Tendsto (fun n : ℕ => (1 - x / n) ^ n) Filter.atTop (nhds (Real.exp (-x))) := by
  have hlog : Filter.Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 - x / n)) Filter.atTop (nhds (-x)) := by
    have h_ev : ∀ᶠ n : ℕ in Filter.atTop,
        -(x / (1 - x / n)) ≤ (n : ℝ) * Real.log (1 - x / n) ∧ (n : ℝ) * Real.log (1 - x / n) ≤ -x := by
      filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (2 * x))] with n hn
      have hn_pos : (0 : ℝ) < n := by
        have : 2 * x < n := lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hn)
        linarith
      have h2x : 2 * x < n := lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hn)
      have hy_lt : x / n < 1 / 2 := by rw [div_lt_div_iff₀ hn_pos two_pos]; linarith
      have h1y_pos : 0 < 1 - x / n := by linarith
      have hupper : Real.log (1 - x / n) ≤ -(x / n) := by
        have := Real.log_le_sub_one_of_pos h1y_pos
        linarith
      have hlower_inv : Real.log ((1 - x / n)⁻¹) ≤ x / n / (1 - x / n) := by
        have := Real.log_le_sub_one_of_pos (inv_pos.mpr h1y_pos)
        have hnx : (n : ℝ) - x ≠ 0 := by linarith
        have heq : (1 - x / n)⁻¹ - 1 = (x / n) / (1 - x / n) := by
          field_simp [hn_pos.ne', h1y_pos.ne', hnx]
          ring
        linarith
      rw [Real.log_inv] at hlower_inv
      constructor
      · have hmul := mul_le_mul_of_nonneg_left (neg_le.mp hlower_inv) hn_pos.le
        have h_eq : (n : ℝ) * -(x / n / (1 - x / n)) = -(x / (1 - x / n)) := by
          field_simp [hn_pos.ne', h1y_pos.ne']
        linarith
      · have hmul := mul_le_mul_of_nonneg_left hupper hn_pos.le
        have h_eq : (n : ℝ) * -(x / n) = -x := by field_simp [hn_pos.ne']
        linarith
    have hleft : Filter.Tendsto (fun n : ℕ => -(x / (1 - x / n))) Filter.atTop (nhds (-x)) := by
      have hdiv : Filter.Tendsto (fun n : ℕ => x / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsub : Filter.Tendsto (fun n : ℕ => 1 - x / (n : ℝ)) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hdiv
      rw [sub_zero] at hsub
      have hq : Filter.Tendsto (fun n : ℕ => x / (1 - x / (n : ℝ))) Filter.atTop (nhds (x / 1)) :=
        tendsto_const_nhds.div hsub one_ne_zero
      rw [div_one] at hq
      exact hq.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft tendsto_const_nhds
      (h_ev.mono fun _ h => h.1) (h_ev.mono fun _ h => h.2)
  have hexp : Filter.Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * Real.log (1 - x / n)))
      Filter.atTop (nhds (Real.exp (-x))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (2 * x))] with n hn
  have hn_pos : (0 : ℝ) < n := by
    have : 2 * x < n := lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hn)
    linarith
  have h2x : 2 * x < n := lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hn)
  have h1y_pos : 0 < 1 - x / n := by
    have : x / n < 1 / 2 := by rw [div_lt_div_iff₀ hn_pos two_pos]; linarith
    linarith
  rw [← Real.log_pow, Real.exp_log (pow_pos h1y_pos n)]

private lemma tendsto_gammaSeq {s : ℂ} (hs : 0 < s.re) :
    Filter.Tendsto (gammaSeq s) Filter.atTop (nhds (Complex.Gamma s)) := by
  rw [Complex.Gamma_eq_integral hs]
  let f : ℕ → ℝ → ℂ := fun n =>
    indicator (Ioc 0 (n : ℝ)) fun x : ℝ => (((1 - x / n : ℝ) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)
  have f_ible : ∀ n : ℕ, Integrable (f n) (volume.restrict (Ioi 0)) := by
    intro n
    rw [integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self, ← IntegrableOn,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ n)]
    apply IntervalIntegrable.continuousOn_mul
    · refine intervalIntegral.intervalIntegrable_cpow' ?_
      simpa using hs
    · fun_prop
  have f_tends : ∀ x : ℝ, x ∈ Ioi (0 : ℝ) →
      Filter.Tendsto (fun n : ℕ => f n x) Filter.atTop (nhds ((Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1))) := by
    intro x hx
    apply Filter.Tendsto.congr'
    · change ∀ᶠ n : ℕ in Filter.atTop, (((1 - x / n : ℝ) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) = f n x
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil x)] with n hn
      rw [Nat.ceil_le] at hn
      dsimp only [f]
      rw [indicator_of_mem (mem_Ioc.mpr ⟨hx, hn⟩)]
    · have hc : Filter.Tendsto (fun n : ℕ => (((1 - x / n : ℝ) ^ n : ℝ) : ℂ))
          Filter.atTop (nhds ((Real.exp (-x) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_one_sub_div_pow_exp_neg x hx)
      exact hc.mul_const ((x : ℂ) ^ (s - 1))
  have h_tend := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun x : ℝ => Real.exp (-x) * x ^ (s.re - 1))
    (fun n => (f_ible n).1)
    (Real.GammaIntegral_convergent hs)
    (fun n => by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      simp only [mem_Ioi, f] at hx ⊢
      rcases lt_or_ge (n : ℝ) x with hxn | hxn
      · rw [indicator_of_notMem (notMem_Ioc_of_gt hxn), norm_zero]
        exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)
      · rw [indicator_of_mem (mem_Ioc.mpr ⟨hx, hxn⟩), norm_mul,
          Complex.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hxn (by positivity))) _),
          Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
        exact mul_le_mul_of_nonneg_right (Real.one_sub_div_pow_le_exp_neg hxn)
          (Real.rpow_nonneg hx.le _))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ f_tends))
  have h_lim_eq : ∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1) = s.GammaIntegral := rfl
  rw [h_lim_eq] at h_tend
  refine h_tend.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop 0] with n hn
  have h1 : ∫ x in Ioi (0 : ℝ), f n x = ∫ x in (0 : ℝ)..(n : ℝ), (((1 - x / n : ℝ) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) := by
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ n),
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  simpa using (h1.trans (gammaSeq_eq_approx_integral hs hn).symm)

private noncomputable def F (a u : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ (4 * a) * ∏ j ∈ Finset.range (N + 1), (((j + 1 - a) ^ 2 + u) / ((j + 1 + a) ^ 2 + u))

private lemma F_pos {a u : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hu : 0 ≤ u) {N : ℕ} (hN : 1 ≤ N) :
    0 < F a u N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine mul_pos (Real.rpow_pos_of_pos hN_pos _) (Finset.prod_pos fun j _ => ?_)
  have h1 : 0 < (j : ℝ) + 1 - a := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h2 : 0 < (j : ℝ) + 1 + a := by linarith [Nat.cast_nonneg (α := ℝ) j]
  exact div_pos (by positivity) (by positivity)

private lemma norm_gammaSeq_div_sq {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re < 2) {N : ℕ} (hN : 1 ≤ N) :
    ‖gammaSeq s N / gammaSeq (2 - s) N‖ ^ 2 = F (s.re - 1) (s.im ^ 2) N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set a : ℝ := s.re - 1
  set u : ℝ := s.im ^ 2
  have ha0 : 0 < a := sub_pos.mpr hs1
  have ha1 : a < 1 := by linarith
  have hprod_s_ne : ∏ j ∈ Finset.range (N + 1), (s + j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _ hz
    have hre : (s + j).re = 0 := by rw [hz, Complex.zero_re]
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hprod_2s_ne : ∏ j ∈ Finset.range (N + 1), ((2 - s) + j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _ hz
    have hre : ((2 - s) + j).re = 0 := by rw [hz, Complex.zero_re]
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hfac_ne : (Nat.factorial N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hq : gammaSeq s N / gammaSeq (2 - s) N =
      ((N : ℂ) ^ s / (N : ℂ) ^ (2 - s)) *
        ∏ j ∈ Finset.range (N + 1), ((2 - s + j) / (s + j)) := by
    rw [gammaSeq, gammaSeq, div_div_div_eq, Finset.prod_div_distrib]
    field_simp [hfac_ne, hprod_s_ne, hprod_2s_ne]
  rw [hq, norm_mul, mul_pow]
  have hcpow : ‖(N : ℂ) ^ s / (N : ℂ) ^ (2 - s)‖ ^ 2 = (N : ℝ) ^ (4 * a) := by
    rw [norm_div, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hN_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, ← Real.rpow_sub hN_pos,
      ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    congr 1
    simp only [Complex.sub_re, Complex.re_ofNat, a]
    ring
  have hprod_norm : ‖∏ j ∈ Finset.range (N + 1), ((2 - s + j) / (s + j))‖ ^ 2 =
      ∏ j ∈ Finset.range (N + 1), (((j + 1 - a) ^ 2 + u) / ((j + 1 + a) ^ 2 + u)) := by
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.add_im, Complex.sub_im, Complex.im_ofNat, Complex.natCast_im, zero_sub, add_zero,
      a, u]
    ring
  rw [hcpow, hprod_norm, F]

private noncomputable def phi (a v x : ℝ) : ℝ :=
  1 / ((x + 1 - a) ^ 2 + v) - 1 / ((x + 1 + a) ^ 2 + v)

private lemma phi_nonneg {a v x : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    0 ≤ phi a v x := by
  rw [phi, sub_nonneg]
  have h1 : 0 < x + 1 - a := by linarith
  have h2 : x + 1 - a ≤ x + 1 + a := by linarith
  have hd1 : 0 < (x + 1 - a) ^ 2 + v := by positivity
  have hsq : (x + 1 - a) ^ 2 + v ≤ (x + 1 + a) ^ 2 + v := by nlinarith
  exact one_div_le_one_div_of_le hd1 hsq

private lemma phi_eq {a v x : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    phi a v x = 4 * a * (x + 1) / (((x + 1 - a) ^ 2 + v) * ((x + 1 + a) ^ 2 + v)) := by
  have h1 : 0 < x + 1 - a := by linarith
  have h2 : 0 < x + 1 + a := by linarith
  have hd1 : (x + 1 - a) ^ 2 + v ≠ 0 := by positivity
  have hd2 : (x + 1 + a) ^ 2 + v ≠ 0 := by positivity
  rw [phi]
  field_simp [hd1, hd2]
  ring

private lemma phi_le_bound {a v x : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    phi a v x ≤ 4 * a * (x + 1) / ((x + 1 - a) ^ 2 * (x + 1 + a) ^ 2) := by
  rw [phi_eq ha0 ha1 hv hx]
  have h1 : 0 < x + 1 - a := by linarith
  have h2 : 0 < x + 1 + a := by linarith
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  nlinarith [sq_nonneg (x + 1 - a), sq_nonneg (x + 1 + a)]

private lemma phi_le_inv_sq {a v : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hv : 0 ≤ v) (n : ℕ) :
    phi a v n ≤ 4 / ((n : ℝ) + 1 - a) ^ 2 := by
  calc
    phi a v n ≤ 4 * a * ((n : ℝ) + 1) / (((n : ℝ) + 1 - a) ^ 2 * ((n : ℝ) + 1 + a) ^ 2) :=
      phi_le_bound ha0 ha1 hv (Nat.cast_nonneg n)
    _ ≤ 4 * 1 * ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 - a) ^ 2 * ((n : ℝ) + 1 + a) ^ 2) := by
      have h1 : 0 < (n : ℝ) + 1 - a := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : 0 < (n : ℝ) + 1 + a := by linarith [Nat.cast_nonneg (α := ℝ) n]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith
    _ = 4 / (((n : ℝ) + 1 - a) ^ 2 * ((n : ℝ) + 1 + a)) := by
      have h2 : (n : ℝ) + 1 + a ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      field_simp [h2]
    _ ≤ 4 / ((n : ℝ) + 1 - a) ^ 2 := by
      have h1 : 0 < (n : ℝ) + 1 - a := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : 1 ≤ (n : ℝ) + 1 + a := by linarith [Nat.cast_nonneg (α := ℝ) n]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      nlinarith [sq_nonneg ((n : ℝ) + 1 - a)]

private lemma rational_margin_nonneg {a v : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hv : 0 ≤ v) :
    2 * a / ((1 + a) ^ 2 + v) + 3 * a / (2 * ((2 - a) ^ 2 + v) ^ 2) ≤
      phi a v 0 + 1 / 2 * phi a v 1 + 2 * a / (4 + a ^ 2 / 3 + v) := by
  have h1m : 0 < 1 - a := sub_pos.mpr ha1
  have h1p : 0 < 1 + a := by linarith
  have h2m : 0 < 2 - a := by linarith
  have h2p : 0 < 2 + a := by linarith
  set d1m := (1 - a) ^ 2 + v
  set d1p := (1 + a) ^ 2 + v
  set d2m := (2 - a) ^ 2 + v
  set d2p := (2 + a) ^ 2 + v
  set dcs3 := 12 + a ^ 2 + 3 * v
  have hd1m : 0 < d1m := by positivity
  have hd1p : 0 < d1p := by positivity
  have hd2m : 0 < d2m := by positivity
  have hd2p : 0 < d2p := by positivity
  have hdcs3 : 0 < dcs3 := by positivity
  have hphi0 : phi a v 0 = 4 * a / (d1m * d1p) := by
    simpa [d1m, d1p] using phi_eq ha0.le ha1 hv le_rfl
  have hphi1 : 1 / 2 * phi a v 1 = 4 * a / (d2m * d2p) := by
    have hp1 := phi_eq ha0.le ha1 hv zero_le_one
    have h_eq : (1 : ℝ) + 1 - a = 2 - a := by ring
    have h_eq2 : (1 : ℝ) + 1 + a = 2 + a := by ring
    rw [hp1, h_eq, h_eq2]
    change 1 / 2 * (4 * a * (1 + 1) / (d2m * d2p)) = 4 * a / (d2m * d2p)
    ring
  have hcs_eq : 2 * a / (4 + a ^ 2 / 3 + v) = 6 * a / dcs3 := by
    change 2 * a / (4 + a ^ 2 / 3 + v) = 6 * a / (12 + a ^ 2 + 3 * v)
    field_simp
    ring
  rw [hphi0, hphi1, hcs_eq, ← sub_nonneg]
  have hq1 : 8 * d2m ^ 2 * d2p * dcs3 =
      (6144 - 6144 * a - 1024 * a ^ 2 + 2560 * a ^ 3 - 512 * a ^ 4 - 128 * a ^ 5 + 64 * a ^ 6 - 32 * a ^ 7 + 8 * a ^ 8) +
      (6144 - 4608 * a + 768 * a ^ 2 - 256 * a ^ 3 + 256 * a ^ 4 - 160 * a ^ 5 + 48 * a ^ 6) * v +
      (2304 - 1152 * a + 576 * a ^ 2 - 224 * a ^ 3 + 96 * a ^ 4) * v ^ 2 +
      (384 - 96 * a + 80 * a ^ 2) * v ^ 3 + 24 * v ^ 4 := by
    simp only [d2m, d2p, dcs3]; ring
  have hq2 : 8 * d1m * d1p * d2m * dcs3 =
      (384 - 384 * a - 640 * a ^ 2 + 736 * a ^ 3 + 136 * a ^ 4 - 320 * a ^ 5 + 112 * a ^ 6 - 32 * a ^ 7 + 8 * a ^ 8) +
      (960 - 864 * a + 672 * a ^ 2 - 640 * a ^ 3 + 400 * a ^ 4 - 160 * a ^ 5 + 48 * a ^ 6) * v +
      (792 - 576 * a + 528 * a ^ 2 - 224 * a ^ 3 + 96 * a ^ 4) * v ^ 2 +
      (240 - 96 * a + 80 * a ^ 2) * v ^ 3 + 24 * v ^ 4 := by
    simp only [d1m, d1p, d2m, dcs3]; ring
  have hq3 : 4 * (3 * d1p - dcs3) * d1m * d2m ^ 2 * d2p =
      (-2304 + 8448 * a - 10432 * a ^ 2 + 2688 * a ^ 3 + 4432 * a ^ 4 - 3312 * a ^ 5 + 12 * a ^ 6 + 624 * a ^ 7 - 140 * a ^ 8 - 24 * a ^ 9 + 8 * a ^ 10) +
      (-4032 + 9600 * a - 7456 * a ^ 2 + 1824 * a ^ 3 - 572 * a ^ 4 + 1008 * a ^ 5 - 392 * a ^ 6 - 48 * a ^ 7 + 32 * a ^ 8) * v +
      (-2160 + 3600 * a - 2076 * a ^ 2 + 912 * a ^ 3 - 400 * a ^ 4 + 48 * a ^ 6) * v ^ 2 +
      (-468 + 528 * a - 184 * a ^ 2 + 48 * a ^ 3 + 32 * a ^ 4) * v ^ 3 +
      (-36 + 24 * a + 8 * a ^ 2) * v ^ 4 := by
    simp only [d1m, d1p, d2m, d2p, dcs3]; ring
  have hq4 : 3 * d1m * d1p * d2p * dcs3 =
      (144 + 144 * a - 240 * a ^ 2 - 276 * a ^ 3 + 51 * a ^ 4 + 120 * a ^ 5 + 42 * a ^ 6 + 12 * a ^ 7 + 3 * a ^ 8) +
      (360 + 324 * a + 252 * a ^ 2 + 240 * a ^ 3 + 150 * a ^ 4 + 60 * a ^ 5 + 18 * a ^ 6) * v +
      (297 + 216 * a + 198 * a ^ 2 + 84 * a ^ 3 + 36 * a ^ 4) * v ^ 2 +
      (90 + 36 * a + 30 * a ^ 2) * v ^ 3 + 9 * v ^ 4 := by
    simp only [d1m, d1p, d2p, dcs3]; ring
  have hp0 : 4080 + 1776 * a - 11856 * a ^ 2 + 6260 * a ^ 3 + 4005 * a ^ 4 - 3880 * a ^ 5 +
      146 * a ^ 6 + 548 * a ^ 7 - 127 * a ^ 8 - 24 * a ^ 9 + 8 * a ^ 10 =
      4080 * (1 - a) ^ 10 + 42576 * a * (1 - a) ^ 9 + 187728 * a ^ 2 * (1 - a) ^ 8 +
      464948 * a ^ 3 * (1 - a) ^ 7 + 721841 * a ^ 4 * (1 - a) ^ 6 +
      739610 * a ^ 5 * (1 - a) ^ 5 + 510577 * a ^ 6 * (1 - a) ^ 4 +
      236380 * a ^ 7 * (1 - a) ^ 3 + 70696 * a ^ 8 * (1 - a) ^ 2 +
      12336 * a ^ 9 * (1 - a) + 936 * a ^ 10 := by ring
  have hp1 : 2712 + 3804 * a - 6268 * a ^ 2 + 688 * a ^ 3 - 66 * a ^ 4 + 628 * a ^ 5 -
      314 * a ^ 6 - 48 * a ^ 7 + 32 * a ^ 8 =
      2712 * (1 - a) ^ 8 + 25500 * a * (1 - a) ^ 7 + 96296 * a ^ 2 * (1 - a) ^ 6 +
      194836 * a ^ 3 * (1 - a) ^ 5 + 232334 * a ^ 4 * (1 - a) ^ 4 +
      166896 * a ^ 5 * (1 - a) ^ 3 + 69854 * a ^ 6 * (1 - a) ^ 2 +
      15100 * a ^ 7 * (1 - a) + 1168 * a ^ 8 := by ring
  have hp2 : 639 + 1656 * a - 1170 * a ^ 2 + 380 * a ^ 3 - 244 * a ^ 4 + 48 * a ^ 6 =
      639 * (1 - a) ^ 6 + 5490 * a * (1 - a) ^ 5 + 16695 * a ^ 2 * (1 - a) ^ 4 +
      25040 * a ^ 3 * (1 - a) ^ 3 + 20021 * a ^ 4 * (1 - a) ^ 2 +
      8086 * a ^ 5 * (1 - a) + 1309 * a ^ 6 := by ring
  have hp3 : 66 + 300 * a - 54 * a ^ 2 + 48 * a ^ 3 + 32 * a ^ 4 =
      66 * (1 - a) ^ 4 + 564 * a * (1 - a) ^ 3 + 1242 * a ^ 2 * (1 - a) ^ 2 +
      1104 * a ^ 3 * (1 - a) + 392 * a ^ 4 := by ring
  have hp4 : 3 + 24 * a + 8 * a ^ 2 = 3 * (1 - a) ^ 2 + 30 * a * (1 - a) + 35 * a ^ 2 := by ring
  have h_combine : 4 * a / (d1m * d1p) + 4 * a / (d2m * d2p) + 6 * a / dcs3 -
      (2 * a / d1p + 3 * a / (2 * d2m ^ 2)) =
      a * (8 * d2m ^ 2 * d2p * dcs3 + 8 * d1m * d1p * d2m * dcs3 +
        4 * (3 * d1p - dcs3) * d1m * d2m ^ 2 * d2p - 3 * d1m * d1p * d2p * dcs3) /
        (2 * d1m * d1p * d2m ^ 2 * d2p * dcs3) := by
    field_simp [hd1m.ne', hd1p.ne', hd2m.ne', hd2p.ne', hdcs3.ne']
    ring
  rw [h_combine, hq1, hq2, hq3, hq4]
  have hnum_eq :
      ((6144 - 6144 * a - 1024 * a ^ 2 + 2560 * a ^ 3 - 512 * a ^ 4 - 128 * a ^ 5 + 64 * a ^ 6 - 32 * a ^ 7 + 8 * a ^ 8) +
        (6144 - 4608 * a + 768 * a ^ 2 - 256 * a ^ 3 + 256 * a ^ 4 - 160 * a ^ 5 + 48 * a ^ 6) * v +
        (2304 - 1152 * a + 576 * a ^ 2 - 224 * a ^ 3 + 96 * a ^ 4) * v ^ 2 +
        (384 - 96 * a + 80 * a ^ 2) * v ^ 3 + 24 * v ^ 4) +
      ((384 - 384 * a - 640 * a ^ 2 + 736 * a ^ 3 + 136 * a ^ 4 - 320 * a ^ 5 + 112 * a ^ 6 - 32 * a ^ 7 + 8 * a ^ 8) +
        (960 - 864 * a + 672 * a ^ 2 - 640 * a ^ 3 + 400 * a ^ 4 - 160 * a ^ 5 + 48 * a ^ 6) * v +
        (792 - 576 * a + 528 * a ^ 2 - 224 * a ^ 3 + 96 * a ^ 4) * v ^ 2 +
        (240 - 96 * a + 80 * a ^ 2) * v ^ 3 + 24 * v ^ 4) +
      ((-2304 + 8448 * a - 10432 * a ^ 2 + 2688 * a ^ 3 + 4432 * a ^ 4 - 3312 * a ^ 5 + 12 * a ^ 6 + 624 * a ^ 7 - 140 * a ^ 8 - 24 * a ^ 9 + 8 * a ^ 10) +
        (-4032 + 9600 * a - 7456 * a ^ 2 + 1824 * a ^ 3 - 572 * a ^ 4 + 1008 * a ^ 5 - 392 * a ^ 6 - 48 * a ^ 7 + 32 * a ^ 8) * v +
        (-2160 + 3600 * a - 2076 * a ^ 2 + 912 * a ^ 3 - 400 * a ^ 4 + 48 * a ^ 6) * v ^ 2 +
        (-468 + 528 * a - 184 * a ^ 2 + 48 * a ^ 3 + 32 * a ^ 4) * v ^ 3 +
        (-36 + 24 * a + 8 * a ^ 2) * v ^ 4) -
      ((144 + 144 * a - 240 * a ^ 2 - 276 * a ^ 3 + 51 * a ^ 4 + 120 * a ^ 5 + 42 * a ^ 6 + 12 * a ^ 7 + 3 * a ^ 8) +
        (360 + 324 * a + 252 * a ^ 2 + 240 * a ^ 3 + 150 * a ^ 4 + 60 * a ^ 5 + 18 * a ^ 6) * v +
        (297 + 216 * a + 198 * a ^ 2 + 84 * a ^ 3 + 36 * a ^ 4) * v ^ 2 +
        (90 + 36 * a + 30 * a ^ 2) * v ^ 3 + 9 * v ^ 4) =
      (4080 + 1776 * a - 11856 * a ^ 2 + 6260 * a ^ 3 + 4005 * a ^ 4 - 3880 * a ^ 5 + 146 * a ^ 6 + 548 * a ^ 7 - 127 * a ^ 8 - 24 * a ^ 9 + 8 * a ^ 10) +
      (2712 + 3804 * a - 6268 * a ^ 2 + 688 * a ^ 3 - 66 * a ^ 4 + 628 * a ^ 5 - 314 * a ^ 6 - 48 * a ^ 7 + 32 * a ^ 8) * v +
      (639 + 1656 * a - 1170 * a ^ 2 + 380 * a ^ 3 - 244 * a ^ 4 + 48 * a ^ 6) * v ^ 2 +
      (66 + 300 * a - 54 * a ^ 2 + 48 * a ^ 3 + 32 * a ^ 4) * v ^ 3 +
      (3 + 24 * a + 8 * a ^ 2) * v ^ 4 := by ring
  rw [hnum_eq, hp0, hp1, hp2, hp3, hp4]
  positivity

private lemma cs_lower_bound {a v : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hv : 0 ≤ v) :
    2 * a / (4 + a ^ 2 / 3 + v) ≤ ∫ y in (2 - a)..(2 + a), 1 / (y ^ 2 + v) := by
  set M : ℝ := 4 + a ^ 2 / 3 + v
  have hM : 0 < M := by positivity
  have hle : 2 - a ≤ 2 + a := by linarith
  have h_pt : ∀ y ∈ Icc (2 - a) (2 + a),
      1 / M + (M - (y ^ 2 + v)) / M ^ 2 ≤ 1 / (y ^ 2 + v) := by
    intro y hy
    have hy_pos : 0 < y := by linarith [hy.1]
    have hden : 0 < y ^ 2 + v := by positivity
    rw [← sub_nonneg]
    have heq : 1 / (y ^ 2 + v) - (1 / M + (M - (y ^ 2 + v)) / M ^ 2) =
        (M - (y ^ 2 + v)) ^ 2 / ((y ^ 2 + v) * M ^ 2) := by
      field_simp [hden.ne', hM.ne']
      ring
    rw [heq]
    positivity
  have h_antideriv : ∫ y in (2 - a)..(2 + a), (1 / M + (M - (y ^ 2 + v)) / M ^ 2) = 2 * a / M := by
    let G : ℝ → ℝ := fun y => y / M + (M * y - y ^ 3 / 3 - v * y) / M ^ 2
    have hG_deriv : ∀ y ∈ uIcc (2 - a) (2 + a),
        HasDerivAt G (1 / M + (M - (y ^ 2 + v)) / M ^ 2) y := by
      intro y _
      have h1 : HasDerivAt (fun y : ℝ => y / M) (1 / M) y := (hasDerivAt_id y).div_const M
      have h2 : HasDerivAt (fun y : ℝ => (M * y - y ^ 3 / 3 - v * y) / M ^ 2)
          ((M * 1 - 3 * y ^ 2 / 3 - v * 1) / M ^ 2) y := by
        refine HasDerivAt.div_const ?_ (M ^ 2)
        have ha' : HasDerivAt (fun y : ℝ => M * y) (M * 1) y := (hasDerivAt_id y).const_mul M
        have hb' : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (3 * y ^ 2 / 3) y :=
          ((hasDerivAt_id y).pow 3).div_const 3 |>.congr_deriv (by dsimp; ring)
        have hc' : HasDerivAt (fun y : ℝ => v * y) (v * 1) y := (hasDerivAt_id y).const_mul v
        exact (ha'.sub hb').sub hc'
      exact (h1.add h2).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun y : ℝ => 1 / M + (M - (y ^ 2 + v)) / M ^ 2) volume (2 - a) (2 + a) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint]
    simp only [G, M]
    field_simp [hM.ne']
    ring
  have hint1 : IntervalIntegrable (fun y : ℝ => 1 / M + (M - (y ^ 2 + v)) / M ^ 2) volume (2 - a) (2 + a) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (fun y : ℝ => 1 / (y ^ 2 + v)) volume (2 - a) (2 + a) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const (by fun_prop) fun y hy => ?_)
    rw [uIcc_of_le hle] at hy
    have hy_pos : 0 < y := by linarith [hy.1]
    positivity
  calc
    2 * a / M = ∫ y in (2 - a)..(2 + a), (1 / M + (M - (y ^ 2 + v)) / M ^ 2) := h_antideriv.symm
    _ ≤ ∫ y in (2 - a)..(2 + a), 1 / (y ^ 2 + v) :=
      intervalIntegral.integral_mono_on hle hint1 hint2 h_pt

private lemma abs_phi_deriv2_le {a v x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hv : 0 ≤ v) (hx : 1 ≤ x) :
    |(6 * (x + 1 - a) ^ 2 - 2 * v) / ((x + 1 - a) ^ 2 + v) ^ 3 -
      (6 * (x + 1 + a) ^ 2 - 2 * v) / ((x + 1 + a) ^ 2 + v) ^ 3| ≤
      6 / ((x + 1 - a) ^ 2 + v) ^ 2 - 6 / ((x + 1 + a) ^ 2 + v) ^ 2 := by
  set y1 : ℝ := x + 1 - a
  set y2 : ℝ := x + 1 + a
  have hy1_pos : 0 < y1 := by linarith
  have hy12 : y1 ≤ y2 := by linarith
  let f2 : ℝ → ℝ := fun y => (6 * y ^ 2 - 2 * v) / (y ^ 2 + v) ^ 3
  let f3 : ℝ → ℝ := fun y => 24 * y * (v - y ^ 2) / (y ^ 2 + v) ^ 4
  have hf2_deriv : ∀ y ∈ uIcc y1 y2, HasDerivAt f2 (f3 y) y := by
    intro y hy
    rw [uIcc_of_le hy12] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le hy1_pos hy.1
    have hden : (y ^ 2 + v) ^ 3 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun y : ℝ => 6 * y ^ 2 - 2 * v) (12 * y) y := by
      exact ((((hasDerivAt_id y).pow 2).const_mul 6).sub_const (2 * v)).congr_deriv (by simp only [id_eq]; ring)
    have hden_d : HasDerivAt (fun y : ℝ => (y ^ 2 + v) ^ 3) (6 * y * (y ^ 2 + v) ^ 2) y := by
      have hb : HasDerivAt (fun y : ℝ => y ^ 2 + v) (2 * y) y :=
        ((hasDerivAt_id y).pow 2).add_const v |>.congr_deriv (by simp only [id_eq]; ring)
      exact (hb.pow 3).congr_deriv (by ring)
    exact (hnum.div hden_d hden).congr_deriv (by
      simp only [f3]
      field_simp [hy_pos.ne']
      ring)
  have hf3_int : IntervalIntegrable f3 volume y1 y2 := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)
    rw [uIcc_of_le hy12] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le hy1_pos hy.1
    positivity
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hf2_deriv hf3_int
  have hnorm : |f2 y1 - f2 y2| = ‖∫ y in y1..y2, f3 y‖ := by
    rw [heq, Real.norm_eq_abs, abs_sub_comm]
  change |f2 y1 - f2 y2| ≤ 6 / (y1 ^ 2 + v) ^ 2 - 6 / (y2 ^ 2 + v) ^ 2
  rw [hnorm]
  have hint_norm : IntervalIntegrable (fun y : ℝ => ‖f3 y‖) volume y1 y2 := hf3_int.norm
  have h_bd : ∀ y ∈ Icc y1 y2, ‖f3 y‖ ≤ 24 * y / (y ^ 2 + v) ^ 3 := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hy1_pos hy.1
    have hden : 0 < (y ^ 2 + v) ^ 4 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
    have h1 : |24 * y * (v - y ^ 2)| ≤ 24 * y * (y ^ 2 + v) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 24 * y)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_le]
      constructor <;> linarith [sq_nonneg y]
    calc
      |24 * y * (v - y ^ 2)| / (y ^ 2 + v) ^ 4
          ≤ (24 * y * (y ^ 2 + v)) / (y ^ 2 + v) ^ 4 := div_le_div_of_nonneg_right h1 hden.le
      _ = 24 * y / (y ^ 2 + v) ^ 3 := by
        have hp : y ^ 2 + v ≠ 0 := by positivity
        field_simp [hp]
  have h_major : IntervalIntegrable (fun y : ℝ => 24 * y / (y ^ 2 + v) ^ 3) volume y1 y2 := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)
    rw [uIcc_of_le hy12] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le hy1_pos hy.1
    positivity
  have h_eval : ∫ y in y1..y2, 24 * y / (y ^ 2 + v) ^ 3 = 6 / (y1 ^ 2 + v) ^ 2 - 6 / (y2 ^ 2 + v) ^ 2 := by
    let G : ℝ → ℝ := fun y => -(6 / (y ^ 2 + v) ^ 2)
    have hG : ∀ y ∈ uIcc y1 y2, HasDerivAt G (24 * y / (y ^ 2 + v) ^ 3) y := by
      intro y hy
      rw [uIcc_of_le hy12] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le hy1_pos hy.1
      have hden : (y ^ 2 + v) ^ 2 ≠ 0 := by positivity
      have hb : HasDerivAt (fun y : ℝ => (y ^ 2 + v) ^ 2) (4 * y * (y ^ 2 + v)) y := by
        have hsq : HasDerivAt (fun y : ℝ => y ^ 2 + v) (2 * y) y :=
          ((hasDerivAt_id y).pow 2).add_const v |>.congr_deriv (by simp only [id_eq]; ring)
        exact (hsq.pow 2).congr_deriv (by ring)
      have hd := (hasDerivAt_const y (6 : ℝ)).div hb hden
      exact hd.neg.congr_deriv (by field_simp [hy_pos.ne']; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG h_major]
    simp only [G]
    ring
  calc
    ‖∫ y in y1..y2, f3 y‖ ≤ ∫ y in y1..y2, ‖f3 y‖ := intervalIntegral.norm_integral_le_integral_norm hy12
    _ ≤ ∫ y in y1..y2, 24 * y / (y ^ 2 + v) ^ 3 :=
      intervalIntegral.integral_mono_on hy12 hint_norm h_major h_bd
    _ = 6 / (y1 ^ 2 + v) ^ 2 - 6 / (y2 ^ 2 + v) ^ 2 := h_eval

private lemma euler_maclaurin_step {a v : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hv : 0 ≤ v) (n : ℕ) :
    (phi a v n + phi a v (n + 1)) / 2 - ∫ x in (n : ℝ)..(n + 1 : ℝ), phi a v x =
      ∫ x in (n : ℝ)..(n + 1 : ℝ), (1 / 2 * (x - n) * ((n + 1 : ℝ) - x)) *
        ((6 * (x + 1 - a) ^ 2 - 2 * v) / ((x + 1 - a) ^ 2 + v) ^ 3 -
          (6 * (x + 1 + a) ^ 2 - 2 * v) / ((x + 1 + a) ^ 2 + v) ^ 3) := by
  let phi1 : ℝ → ℝ := fun x =>
    -(2 * (x + 1 - a) / ((x + 1 - a) ^ 2 + v) ^ 2) + 2 * (x + 1 + a) / ((x + 1 + a) ^ 2 + v) ^ 2
  let phi2 : ℝ → ℝ := fun x =>
    (6 * (x + 1 - a) ^ 2 - 2 * v) / ((x + 1 - a) ^ 2 + v) ^ 3 -
      (6 * (x + 1 + a) ^ 2 - 2 * v) / ((x + 1 + a) ^ 2 + v) ^ 3
  let H : ℝ → ℝ := fun x =>
    1 / 2 * (x - n) * (x - (n + 1)) * phi1 x - (x - n - 1 / 2) * phi a v x
  have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hphi_deriv : ∀ x ∈ uIcc (n : ℝ) ((n : ℝ) + 1), HasDerivAt (phi a v) (phi1 x) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg n) hx.1
    have h1 : 0 < x + 1 - a := by linarith
    have h2 : 0 < x + 1 + a := by linarith
    have hd1 : (x + 1 - a) ^ 2 + v ≠ 0 := by positivity
    have hd2 : (x + 1 + a) ^ 2 + v ≠ 0 := by positivity
    have ha' : HasDerivAt (fun x : ℝ => 1 / ((x + 1 - a) ^ 2 + v))
        (-(2 * (x + 1 - a)) / ((x + 1 - a) ^ 2 + v) ^ 2) x := by
      have hsub : HasDerivAt (fun x : ℝ => (x + 1 - a) ^ 2 + v) (2 * (x + 1 - a)) x := by
        have hl : HasDerivAt (fun x : ℝ => x + 1 - a) 1 x := ((hasDerivAt_id x).add_const 1).sub_const a
        exact ((hl.pow 2).add_const v).congr_deriv (by ring)
      exact ((hasDerivAt_const x (1 : ℝ)).div hsub hd1).congr_deriv (by ring)
    have hb' : HasDerivAt (fun x : ℝ => 1 / ((x + 1 + a) ^ 2 + v))
        (-(2 * (x + 1 + a)) / ((x + 1 + a) ^ 2 + v) ^ 2) x := by
      have hsub : HasDerivAt (fun x : ℝ => (x + 1 + a) ^ 2 + v) (2 * (x + 1 + a)) x := by
        have hl : HasDerivAt (fun x : ℝ => x + 1 + a) 1 x := ((hasDerivAt_id x).add_const 1).add_const a
        exact ((hl.pow 2).add_const v).congr_deriv (by ring)
      exact ((hasDerivAt_const x (1 : ℝ)).div hsub hd2).congr_deriv (by ring)
    exact (ha'.sub hb').congr_deriv (by simp only [phi1]; ring)
  have hphi1_deriv : ∀ x ∈ uIcc (n : ℝ) ((n : ℝ) + 1), HasDerivAt phi1 (phi2 x) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg n) hx.1
    have h1 : 0 < x + 1 - a := by linarith
    have h2 : 0 < x + 1 + a := by linarith
    have hd1 : ((x + 1 - a) ^ 2 + v) ^ 2 ≠ 0 := by positivity
    have hd2 : ((x + 1 + a) ^ 2 + v) ^ 2 ≠ 0 := by positivity
    have ha' : HasDerivAt (fun x : ℝ => 2 * (x + 1 - a) / ((x + 1 - a) ^ 2 + v) ^ 2)
        ((2 * ((x + 1 - a) ^ 2 + v) ^ 2 - 2 * (x + 1 - a) * (4 * (x + 1 - a) * ((x + 1 - a) ^ 2 + v))) /
          (((x + 1 - a) ^ 2 + v) ^ 2) ^ 2) x := by
      have hn1 : HasDerivAt (fun x : ℝ => 2 * (x + 1 - a)) 2 x :=
        (((hasDerivAt_id x).add_const 1).sub_const a).const_mul 2 |>.congr_deriv (by ring)
      have hd1' : HasDerivAt (fun x : ℝ => ((x + 1 - a) ^ 2 + v) ^ 2)
          (4 * (x + 1 - a) * ((x + 1 - a) ^ 2 + v)) x := by
        have hl : HasDerivAt (fun x : ℝ => (x + 1 - a) ^ 2 + v) (2 * (x + 1 - a)) x :=
          ((((hasDerivAt_id x).add_const 1).sub_const a).pow 2 |>.add_const v).congr_deriv (by dsimp; ring)
        exact (hl.pow 2).congr_deriv (by ring)
      exact hn1.div hd1' hd1
    have hb' : HasDerivAt (fun x : ℝ => 2 * (x + 1 + a) / ((x + 1 + a) ^ 2 + v) ^ 2)
        ((2 * ((x + 1 + a) ^ 2 + v) ^ 2 - 2 * (x + 1 + a) * (4 * (x + 1 + a) * ((x + 1 + a) ^ 2 + v))) /
          (((x + 1 + a) ^ 2 + v) ^ 2) ^ 2) x := by
      have hn2 : HasDerivAt (fun x : ℝ => 2 * (x + 1 + a)) 2 x :=
        (((hasDerivAt_id x).add_const 1).add_const a).const_mul 2 |>.congr_deriv (by ring)
      have hd2' : HasDerivAt (fun x : ℝ => ((x + 1 + a) ^ 2 + v) ^ 2)
          (4 * (x + 1 + a) * ((x + 1 + a) ^ 2 + v)) x := by
        have hl : HasDerivAt (fun x : ℝ => (x + 1 + a) ^ 2 + v) (2 * (x + 1 + a)) x :=
          ((((hasDerivAt_id x).add_const 1).add_const a).pow 2 |>.add_const v).congr_deriv (by dsimp; ring)
        exact (hl.pow 2).congr_deriv (by ring)
      exact hn2.div hd2' hd2
    refine (ha'.neg.add hb').congr_deriv ?_
    simp only [phi2]
    have hp1 : (x + 1 - a) ^ 2 + v ≠ 0 := by positivity
    have hp2 : (x + 1 + a) ^ 2 + v ≠ 0 := by positivity
    field_simp [hp1, hp2]
    ring
  have hH_deriv : ∀ x ∈ uIcc (n : ℝ) ((n : ℝ) + 1),
      HasDerivAt H (-(phi a v x + (1 / 2 * (x - n) * ((n + 1 : ℝ) - x)) * phi2 x)) x := by
    intro x hx
    have hw : HasDerivAt (fun x : ℝ => 1 / 2 * (x - n) * (x - (n + 1))) (x - n - 1 / 2) x := by
      have ha' := (hasDerivAt_id x).sub_const (n : ℝ)
      have hb' := (hasDerivAt_id x).sub_const ((n : ℝ) + 1)
      exact ((ha'.const_mul (1 / 2)).mul hb').congr_deriv (by simp only [id_eq]; ring)
    have hw1 : HasDerivAt (fun x : ℝ => x - n - 1 / 2) 1 x :=
      ((hasDerivAt_id x).sub_const (n : ℝ)).sub_const (1 / 2)
    have hterm1 := hw.mul (hphi1_deriv x hx)
    have hterm2 := hw1.mul (hphi_deriv x hx)
    exact (hterm1.sub hterm2).congr_deriv (by ring)
  have hint_phi : IntervalIntegrable (phi a v) volume n (n + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_
      rw [uIcc_of_le hle] at hx
      have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg n) hx.1
      have h1 : 0 < x + 1 - a := by linarith
      positivity
    · refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_
      rw [uIcc_of_le hle] at hx
      have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg n) hx.1
      have h2 : 0 < x + 1 + a := by linarith
      positivity
  have hint_err : IntervalIntegrable
      (fun x : ℝ => (1 / 2 * (x - n) * ((n + 1 : ℝ) - x)) * phi2 x) volume n (n + 1) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop) ?_)
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
      rw [uIcc_of_le hle] at hx
      have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg n) hx.1
      have h1 : 0 < x + 1 - a := by linarith
      positivity
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
      rw [uIcc_of_le hle] at hx
      have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg n) hx.1
      have h2 : 0 < x + 1 + a := by linarith
      positivity
  have hint : IntervalIntegrable
      (fun x : ℝ => -(phi a v x + (1 / 2 * (x - n) * ((n + 1 : ℝ) - x)) * phi2 x)) volume n (n + 1) :=
    (hint_phi.add hint_err).neg
  have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hint
  have hH_n : H n = 1 / 2 * phi a v n := by simp only [H]; ring
  have hH_n1 : H ((n : ℝ) + 1) = -(1 / 2 * phi a v (n + 1)) := by
    simp only [H]; ring
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add hint_phi hint_err,
    hH_n, hH_n1] at hev
  change (phi a v n + phi a v (n + 1)) / 2 - ∫ x in (n : ℝ)..(n + 1 : ℝ), phi a v x =
    ∫ x in (n : ℝ)..(n + 1 : ℝ), (1 / 2 * (x - n) * ((n + 1 : ℝ) - x)) * phi2 x
  linarith [hev]

private lemma summable_one_div_succ_sq : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  refine summable_of_sum_range_le (c := 2) (fun _ => by positivity) fun N => ?_
  have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1 / 2) - 1 / ((n : ℝ) + 3 / 2) := by
    intro n
    have hp1 : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
    have hp2 : (0 : ℝ) < (n : ℝ) + 3 / 2 := by positivity
    have hp0 : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    have heq : 1 / ((n : ℝ) + 1 / 2) - 1 / ((n : ℝ) + 3 / 2) =
        1 / (((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2)) := by
      field_simp [hp1.ne', hp2.ne']; ring
    rw [heq]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have htel : ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1 / 2) - 1 / ((n : ℝ) + 3 / 2)) =
      2 - 1 / ((N : ℝ) + 1 / 2) := by
    have h_eq := Finset.sum_range_sub' (fun n : ℕ => 1 / ((n : ℝ) + 1 / 2)) N
    have hsum : ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1 / 2) - 1 / ((n : ℝ) + 3 / 2)) =
        ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1 / 2) - 1 / (((n + 1 : ℕ) : ℝ) + 1 / 2)) := by
      refine Finset.sum_congr rfl fun n _ => ?_; push_cast; ring_nf
    rw [hsum, h_eq]
    norm_num
  calc
    ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 2
        ≤ ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1 / 2) - 1 / ((n : ℝ) + 3 / 2)) :=
          Finset.sum_le_sum fun n _ => hle n
    _ = 2 - 1 / ((N : ℝ) + 1 / 2) := htel
    _ ≤ 2 := by
      have : 0 ≤ 1 / ((N : ℝ) + 1 / 2) := by positivity
      linarith

private lemma summable_bound_phi {a : ℝ} (ha1 : a < 1) :
    Summable (fun n : ℕ => 4 / ((n : ℝ) + 1 - a) ^ 2) := by
  rw [← summable_nat_add_iff 1]
  have h_inv : Summable (fun n : ℕ => 4 / ((n : ℝ) + 1) ^ 2) := by
    simpa [div_eq_mul_inv] using summable_one_div_succ_sq.mul_left 4
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) h_inv
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 - a := by push_cast; linarith
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)

private lemma summable_phi {a v : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hv : 0 ≤ v) :
    Summable (fun n : ℕ => phi a v n) :=
  Summable.of_nonneg_of_le (fun n => phi_nonneg ha0.le ha1 hv (Nat.cast_nonneg n))
    (fun n => phi_le_inv_sq ha0.le ha1 hv n) (summable_bound_phi ha1)

private lemma intervalIntegrable_inv_sq_add {c v x y : ℝ} (hc : 0 < c) (hv : 0 ≤ v)
    (hcx : c ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun z : ℝ => 1 / (z ^ 2 + v)) volume x y := by
  refine ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const (by fun_prop) fun z hz => ?_)
  rw [uIcc_of_le hxy] at hz
  have hz_pos : 0 < z := lt_of_lt_of_le hc (le_trans hcx hz.1)
  positivity

private lemma intervalIntegrable_inv_sq_sq_add {c v x y : ℝ} (hc : 0 < c) (hv : 0 ≤ v)
    (hcx : c ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun z : ℝ => 6 / (z ^ 2 + v) ^ 2) volume x y := by
  refine ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const (by fun_prop) fun z hz => ?_)
  rw [uIcc_of_le hxy] at hz
  have hz_pos : 0 < z := lt_of_lt_of_le hc (le_trans hcx hz.1)
  positivity

private lemma intervalIntegrable_phi_x {a v : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hv : 0 ≤ v) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (phi a v) volume x y := by
  refine ContinuousOn.intervalIntegrable (ContinuousOn.sub ?_ ?_)
  · refine ContinuousOn.div continuousOn_const (by fun_prop) fun z hz => ?_
    rw [uIcc_of_le hxy] at hz
    have hz0 : 0 ≤ z := le_trans hx0 hz.1
    have h1 : 0 < z + 1 - a := by linarith
    positivity
  · refine ContinuousOn.div continuousOn_const (by fun_prop) fun z hz => ?_
    rw [uIcc_of_le hxy] at hz
    have hz0 : 0 ≤ z := le_trans hx0 hz.1
    have h2 : 0 < z + 1 + a := by linarith
    positivity

private lemma intervalIntegrable_major_x {a v : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hv : 0 ≤ v) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun z : ℝ => 6 / ((z + 1 - a) ^ 2 + v) ^ 2 - 6 / ((z + 1 + a) ^ 2 + v) ^ 2)
      volume x y := by
  refine ContinuousOn.intervalIntegrable (ContinuousOn.sub ?_ ?_)
  · refine ContinuousOn.div continuousOn_const (by fun_prop) fun z hz => ?_
    rw [uIcc_of_le hxy] at hz
    have hz0 : 0 ≤ z := le_trans hx0 hz.1
    have h1 : 0 < z + 1 - a := by linarith
    positivity
  · refine ContinuousOn.div continuousOn_const (by fun_prop) fun z hz => ?_
    rw [uIcc_of_le hxy] at hz
    have hz0 : 0 ≤ z := le_trans hx0 hz.1
    have h2 : 0 < z + 1 + a := by linarith
    positivity

private lemma sum_phi_ge_phi_shift {a v : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hv : 0 ≤ v)
    {M : ℕ} (hM : 2 ≤ M) :
    ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), phi a v x =
      (∫ y in (2 - a)..(2 + a), 1 / (y ^ 2 + v)) -
        ∫ y in ((M : ℝ) + 2 - a)..((M : ℝ) + 2 + a), 1 / (y ^ 2 + v) := by
  have h1 : IntervalIntegrable (fun x : ℝ => 1 / ((x + 1 - a) ^ 2 + v)) volume 1 ((M + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_)
    rw [uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ M + 1))] at hx
    have hpos : 0 < x + 1 - a := by linarith [hx.1]
    positivity
  have h2 : IntervalIntegrable (fun x : ℝ => 1 / ((x + 1 + a) ^ 2 + v)) volume 1 ((M + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_)
    rw [uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ M + 1))] at hx
    have hpos : 0 < x + 1 + a := by linarith [hx.1]
    positivity
  simp_rw [phi]
  rw [intervalIntegral.integral_sub h1 h2]
  have ha_shift : ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), 1 / ((x + 1 - a) ^ 2 + v) =
      ∫ y in (2 - a)..((M : ℝ) + 2 - a), 1 / (y ^ 2 + v) := by
    have := intervalIntegral.integral_comp_add_right (fun y : ℝ => 1 / (y ^ 2 + v)) (1 - a)
      (a := (1 : ℝ)) (b := ((M + 1 : ℕ) : ℝ))
    convert this using 1
    · refine intervalIntegral.integral_congr fun x _ => ?_; ring_nf
    · push_cast; ring_nf
  have hb_shift : ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), 1 / ((x + 1 + a) ^ 2 + v) =
      ∫ y in (2 + a)..((M : ℝ) + 2 + a), 1 / (y ^ 2 + v) := by
    have := intervalIntegral.integral_comp_add_right (fun y : ℝ => 1 / (y ^ 2 + v)) (1 + a)
      (a := (1 : ℝ)) (b := ((M + 1 : ℕ) : ℝ))
    convert this using 1
    · refine intervalIntegral.integral_congr fun x _ => ?_; ring_nf
    · push_cast; ring_nf
  rw [ha_shift, hb_shift]
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h2m : 0 < 2 - a := by linarith
  have hsplit1 : ∫ y in (2 - a)..((M : ℝ) + 2 - a), 1 / (y ^ 2 + v) =
      (∫ y in (2 - a)..(2 + a), 1 / (y ^ 2 + v)) +
        ∫ y in (2 + a)..((M : ℝ) + 2 - a), 1 / (y ^ 2 + v) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_sq_add h2m hv le_rfl (by linarith))
      (intervalIntegrable_inv_sq_add h2m hv (by linarith) (by linarith))).symm
  have hsplit2 : ∫ y in (2 + a)..((M : ℝ) + 2 + a), 1 / (y ^ 2 + v) =
      (∫ y in (2 + a)..((M : ℝ) + 2 - a), 1 / (y ^ 2 + v)) +
        ∫ y in ((M : ℝ) + 2 - a)..((M : ℝ) + 2 + a), 1 / (y ^ 2 + v) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_sq_add h2m hv (by linarith) (by linarith))
      (intervalIntegrable_inv_sq_add h2m hv (by linarith) (by linarith))).symm
  rw [hsplit1, hsplit2]
  ring

private lemma sum_phi_ge_maj_bound {a v : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hv : 0 ≤ v)
    {M : ℕ} (hM : 2 ≤ M) :
    ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ),
      (6 / ((x + 1 - a) ^ 2 + v) ^ 2 - 6 / ((x + 1 + a) ^ 2 + v) ^ 2) ≤
      12 * a / ((2 - a) ^ 2 + v) ^ 2 := by
  have h1 : IntervalIntegrable (fun x : ℝ => 6 / ((x + 1 - a) ^ 2 + v) ^ 2) volume 1 ((M + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_)
    rw [uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ M + 1))] at hx
    have hpos : 0 < x + 1 - a := by linarith [hx.1]
    positivity
  have h2 : IntervalIntegrable (fun x : ℝ => 6 / ((x + 1 + a) ^ 2 + v) ^ 2) volume 1 ((M + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_)
    rw [uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ M + 1))] at hx
    have hpos : 0 < x + 1 + a := by linarith [hx.1]
    positivity
  rw [intervalIntegral.integral_sub h1 h2]
  have ha_shift : ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), 6 / ((x + 1 - a) ^ 2 + v) ^ 2 =
      ∫ y in (2 - a)..((M : ℝ) + 2 - a), 6 / (y ^ 2 + v) ^ 2 := by
    have := intervalIntegral.integral_comp_add_right (fun y : ℝ => 6 / (y ^ 2 + v) ^ 2) (1 - a)
      (a := (1 : ℝ)) (b := ((M + 1 : ℕ) : ℝ))
    convert this using 1
    · refine intervalIntegral.integral_congr fun x _ => ?_; ring_nf
    · push_cast; ring_nf
  have hb_shift : ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), 6 / ((x + 1 + a) ^ 2 + v) ^ 2 =
      ∫ y in (2 + a)..((M : ℝ) + 2 + a), 6 / (y ^ 2 + v) ^ 2 := by
    have := intervalIntegral.integral_comp_add_right (fun y : ℝ => 6 / (y ^ 2 + v) ^ 2) (1 + a)
      (a := (1 : ℝ)) (b := ((M + 1 : ℕ) : ℝ))
    convert this using 1
    · refine intervalIntegral.integral_congr fun x _ => ?_; ring_nf
    · push_cast; ring_nf
  rw [ha_shift, hb_shift]
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h2m : 0 < 2 - a := by linarith
  have hsplit1 : ∫ y in (2 - a)..((M : ℝ) + 2 - a), 6 / (y ^ 2 + v) ^ 2 =
      (∫ y in (2 - a)..(2 + a), 6 / (y ^ 2 + v) ^ 2) +
        ∫ y in (2 + a)..((M : ℝ) + 2 - a), 6 / (y ^ 2 + v) ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_sq_sq_add h2m hv le_rfl (by linarith))
      (intervalIntegrable_inv_sq_sq_add h2m hv (by linarith) (by linarith))).symm
  have hsplit2 : ∫ y in (2 + a)..((M : ℝ) + 2 + a), 6 / (y ^ 2 + v) ^ 2 =
      (∫ y in (2 + a)..((M : ℝ) + 2 - a), 6 / (y ^ 2 + v) ^ 2) +
        ∫ y in ((M : ℝ) + 2 - a)..((M : ℝ) + 2 + a), 6 / (y ^ 2 + v) ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_sq_sq_add h2m hv (by linarith) (by linarith))
      (intervalIntegrable_inv_sq_sq_add h2m hv (by linarith) (by linarith))).symm
  rw [hsplit1, hsplit2]
  have h_nonneg : 0 ≤ ∫ y in ((M : ℝ) + 2 - a)..((M : ℝ) + 2 + a), 6 / (y ^ 2 + v) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
  have h_top : ∫ y in (2 - a)..(2 + a), 6 / (y ^ 2 + v) ^ 2 ≤ 12 * a / ((2 - a) ^ 2 + v) ^ 2 := by
    calc
      ∫ y in (2 - a)..(2 + a), 6 / (y ^ 2 + v) ^ 2
          ≤ ∫ _ in (2 - a)..(2 + a), 6 / ((2 - a) ^ 2 + v) ^ 2 := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (intervalIntegrable_inv_sq_sq_add h2m hv le_rfl (by linarith))
              intervalIntegrable_const fun y hy => ?_
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            have hy2 : (2 - a) ^ 2 ≤ y ^ 2 := by nlinarith [hy.1, h2m]
            nlinarith [hy2, hv, sq_nonneg (y ^ 2 + v), sq_nonneg ((2 - a) ^ 2 + v)]
      _ = 12 * a / ((2 - a) ^ 2 + v) ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  linarith

private lemma sum_phi_ge_finite {a v : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hv : 0 ≤ v)
    {M : ℕ} (hM : 2 ≤ M) :
    phi a v 0 + 1 / 2 * phi a v 1 +
      (∫ y in (2 - a)..(2 + a), 1 / (y ^ 2 + v)) -
      3 * a / (2 * ((2 - a) ^ 2 + v) ^ 2) -
      1 / 2 * phi a v (M + 1) -
      (∫ y in ((M : ℝ) + 2 - a)..((M : ℝ) + 2 + a), 1 / (y ^ 2 + v)) ≤
    ∑ j ∈ Finset.range (M + 1), phi a v j := by
  let errFn : ℝ → ℝ := fun x =>
    (6 * (x + 1 - a) ^ 2 - 2 * v) / ((x + 1 - a) ^ 2 + v) ^ 3 -
      (6 * (x + 1 + a) ^ 2 - 2 * v) / ((x + 1 + a) ^ 2 + v) ^ 3
  let majorFn : ℝ → ℝ := fun x =>
    6 / ((x + 1 - a) ^ 2 + v) ^ 2 - 6 / ((x + 1 + a) ^ 2 + v) ^ 2
  have h_step : ∀ n ∈ Finset.Ico 1 (M + 1),
      (phi a v n + phi a v (n + 1)) / 2 - ∫ x in (n : ℝ)..(n + 1 : ℝ), phi a v x ≥
        -(1 / 8) * ∫ x in (n : ℝ)..(n + 1 : ℝ), majorFn x := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    rw [euler_maclaurin_step ha0 ha1 hv n]
    have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hint_l : IntervalIntegrable (fun x : ℝ => (1 / 2 * (x - n) * ((n + 1 : ℝ) - x)) * errFn x)
        volume n (n + 1) := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop) (ContinuousOn.sub ?_ ?_))
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
        rw [uIcc_of_le hle] at hx
        have hx1 : 1 ≤ x := le_trans (by exact_mod_cast hn1) hx.1
        have h1 : 0 < x + 1 - a := by linarith
        positivity
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
        rw [uIcc_of_le hle] at hx
        have hx1 : 1 ≤ x := le_trans (by exact_mod_cast hn1) hx.1
        have h2 : 0 < x + 1 + a := by linarith
        positivity
    have hint_r : IntervalIntegrable (fun x : ℝ => 1 / 8 * majorFn x) volume n (n + 1) :=
      (intervalIntegrable_major_x ha0.le ha1 hv (Nat.cast_nonneg n) hle).const_mul (1 / 8)
    have hpt : ∀ x ∈ Icc (n : ℝ) ((n : ℝ) + 1),
        ‖(1 / 2 * (x - n) * ((n + 1 : ℝ) - x)) * errFn x‖ ≤ 1 / 8 * majorFn x := by
      intro x hx
      have hx1 : 1 ≤ x := le_trans (by exact_mod_cast hn1) hx.1
      have hw0 : 0 ≤ 1 / 2 * (x - n) * ((n + 1 : ℝ) - x) := by
        have : 0 ≤ x - n := sub_nonneg.mpr hx.1
        have : 0 ≤ (n + 1 : ℝ) - x := sub_nonneg.mpr hx.2
        positivity
      have hw8 : 1 / 2 * (x - n) * ((n + 1 : ℝ) - x) ≤ 1 / 8 := by
        have : (x - n) * ((n + 1 : ℝ) - x) ≤ 1 / 4 := by
          nlinarith [sq_nonneg (x - n - 1 / 2)]
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
      have herr : |errFn x| ≤ majorFn x := abs_phi_deriv2_le ha0 ha1 hv hx1
      calc
        (1 / 2 * (x - n) * ((n + 1 : ℝ) - x)) * |errFn x|
            ≤ (1 / 8) * |errFn x| := mul_le_mul_of_nonneg_right hw8 (abs_nonneg _)
        _ ≤ (1 / 8) * majorFn x := mul_le_mul_of_nonneg_left herr (by norm_num)
    have hnorm_le : ‖∫ x in (n : ℝ)..(n + 1 : ℝ), (1 / 2 * (x - n) * ((n + 1 : ℝ) - x)) * errFn x‖ ≤
        1 / 8 * ∫ x in (n : ℝ)..(n + 1 : ℝ), majorFn x := by
      calc
        ‖∫ x in (n : ℝ)..(n + 1 : ℝ), (1 / 2 * (x - n) * ((n + 1 : ℝ) - x)) * errFn x‖
            ≤ ∫ x in (n : ℝ)..(n + 1 : ℝ), ‖(1 / 2 * (x - n) * ((n + 1 : ℝ) - x)) * errFn x‖ :=
              intervalIntegral.norm_integral_le_integral_norm hle
        _ ≤ ∫ x in (n : ℝ)..(n + 1 : ℝ), 1 / 8 * majorFn x :=
          intervalIntegral.integral_mono_on hle hint_l.norm hint_r hpt
        _ = 1 / 8 * ∫ x in (n : ℝ)..(n + 1 : ℝ), majorFn x := intervalIntegral.integral_const_mul _ _
    rw [Real.norm_eq_abs, abs_le] at hnorm_le
    linarith [hnorm_le.1]
  have hsum_steps : ∑ n ∈ Finset.Ico 1 (M + 1),
      ((phi a v n + phi a v (n + 1)) / 2 - ∫ x in (n : ℝ)..(n + 1 : ℝ), phi a v x) ≥
      -(1 / 8) * ∑ n ∈ Finset.Ico 1 (M + 1), ∫ x in (n : ℝ)..(n + 1 : ℝ), majorFn x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum h_step
  have hadj_phi : ∑ n ∈ Finset.Ico 1 (M + 1), ∫ x in (n : ℝ)..(n + 1 : ℝ), phi a v x =
      ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), phi a v x := by
    have hres := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := (↑· : ℕ → ℝ))
      (by omega : 1 ≤ M + 1) (fun k _ => by
        simpa using intervalIntegrable_phi_x ha0.le ha1 hv (Nat.cast_nonneg k) (by linarith : (k : ℝ) ≤ k + 1))
    simpa using hres
  have hadj_maj : ∑ n ∈ Finset.Ico 1 (M + 1), ∫ x in (n : ℝ)..(n + 1 : ℝ), majorFn x =
      ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), majorFn x := by
    have hres := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := (↑· : ℕ → ℝ))
      (by omega : 1 ≤ M + 1) (fun k _ => by
        simpa using intervalIntegrable_major_x ha0.le ha1 hv (Nat.cast_nonneg k) (by linarith : (k : ℝ) ≤ k + 1))
    simpa using hres
  have hsplit_sum : ∑ n ∈ Finset.Ico 1 (M + 1), (phi a v n + phi a v (n + 1)) / 2 =
      (∑ n ∈ Finset.range (M + 1), phi a v n) - phi a v 0 - 1 / 2 * phi a v 1 + 1 / 2 * phi a v (M + 1) := by
    have h_id : ∀ n : ℕ, (phi a v n + phi a v (n + 1)) / 2 = phi a v n + (phi a v (n + 1) - phi a v n) / 2 := by
      intro n; ring
    simp_rw [h_id, Finset.sum_add_distrib]
    have htel : ∑ n ∈ Finset.Ico 1 (M + 1), (phi a v (n + 1) - phi a v n) / 2 =
        (phi a v (M + 1) - phi a v 1) / 2 := by
      have := Finset.sum_Ico_sub (f := fun n => phi a v n / 2) (by omega : 1 ≤ M + 1)
      convert this using 1
      · refine Finset.sum_congr rfl fun n _ => ?_; push_cast; ring
      · push_cast; ring
    have hr : ∑ n ∈ Finset.Ico 1 (M + 1), phi a v n =
        (∑ n ∈ Finset.range (M + 1), phi a v n) - phi a v 0 := by
      have h0 : Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
        ext k; simp; omega
      rw [h0, Finset.sum_insert (by simp)]
      ring
    rw [htel, hr]
    ring
  have hint_phi_shift := sum_phi_ge_phi_shift ha0 ha1 hv hM
  have hint_maj_bound : ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), majorFn x ≤ 12 * a / ((2 - a) ^ 2 + v) ^ 2 :=
    sum_phi_ge_maj_bound ha0 ha1 hv hM
  rw [Finset.sum_sub_distrib, hadj_phi, hadj_maj, hsplit_sum, hint_phi_shift] at hsum_steps
  have h2m : 0 < 2 - a := by linarith
  have hmaj_mul : -(3 * a / (2 * ((2 - a) ^ 2 + v) ^ 2)) ≤
      -(1 / 8) * ∫ x in (1 : ℝ)..((M + 1 : ℕ) : ℝ), majorFn x := by
    have hdiv : -(1 / 8 : ℝ) * (12 * a / ((2 - a) ^ 2 + v) ^ 2) =
        -(3 * a / (2 * ((2 - a) ^ 2 + v) ^ 2)) := by
      have hd : ((2 - a) ^ 2 + v) ^ 2 ≠ 0 := by positivity
      field_simp [hd]; ring
    linarith only [hint_maj_bound, hdiv]
  have h1 := le_trans hmaj_mul hsum_steps
  exact (fun {A B C D E F G : ℝ} (h : -D ≤ G - A - B + E - (C - F)) => by linarith) h1

private lemma sum_phi_ge {a v : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hv : 0 ≤ v) :
    2 * a / ((1 + a) ^ 2 + v) ≤ ∑' j : ℕ, phi a v j := by
  have hsum := summable_phi ha0 ha1 hv
  have htend_sum : Filter.Tendsto (fun M : ℕ => ∑ j ∈ Finset.range (M + 1), phi a v j)
      Filter.atTop (nhds (∑' j : ℕ, phi a v j)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have htend_end : Filter.Tendsto (fun M : ℕ => phi a v ((M : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun M : ℕ => phi a v ((M + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Nat.cast_add, Nat.cast_one] using h0
  have htend_tail : Filter.Tendsto (fun M : ℕ => ∫ y in ((M : ℝ) + 2 - a)..((M : ℝ) + 2 + a), 1 / (y ^ 2 + v))
      Filter.atTop (nhds 0) := by
    have h0 : ∀ M : ℕ, 0 ≤ ∫ y in ((M : ℝ) + 2 - a)..((M : ℝ) + 2 + a), 1 / (y ^ 2 + v) := by
      intro M
      refine intervalIntegral.integral_nonneg (by linarith) fun y _ => by positivity
    have hbd : ∀ M : ℕ, ∫ y in ((M : ℝ) + 2 - a)..((M : ℝ) + 2 + a), 1 / (y ^ 2 + v) ≤
        2 * a / ((M : ℝ) + 1) ^ 2 := by
      intro M
      have hle : (M : ℝ) + 2 - a ≤ (M : ℝ) + 2 + a := by linarith
      have hint1 : IntervalIntegrable (fun y : ℝ => 1 / (y ^ 2 + v)) volume ((M : ℝ) + 2 - a) ((M : ℝ) + 2 + a) :=
        intervalIntegrable_inv_sq_add (by linarith : 0 < 1 - a) hv
          (by linarith [Nat.cast_nonneg (α := ℝ) M]) hle
      have hint2 : IntervalIntegrable (fun _ : ℝ => 1 / ((M : ℝ) + 1) ^ 2) volume
          ((M : ℝ) + 2 - a) ((M : ℝ) + 2 + a) :=
        intervalIntegrable_const
      calc
        ∫ y in ((M : ℝ) + 2 - a)..((M : ℝ) + 2 + a), 1 / (y ^ 2 + v)
            ≤ ∫ _ in ((M : ℝ) + 2 - a)..((M : ℝ) + 2 + a), 1 / ((M : ℝ) + 1) ^ 2 := by
              refine intervalIntegral.integral_mono_on hle hint1 hint2 fun y hy => ?_
              have hm1 : (M : ℝ) + 1 ≤ y := by linarith [hy.1]
              have hm1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
              have hy2 : ((M : ℝ) + 1) ^ 2 ≤ y ^ 2 := by nlinarith [hy.1, hm1_pos]
              exact one_div_le_one_div_of_le (by positivity) (by linarith [hy2, hv])
        _ = 2 * a / ((M : ℝ) + 1) ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
    have hlim : Filter.Tendsto (fun M : ℕ => 2 * a / ((M : ℝ) + 1) ^ 2) Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall h0) (Eventually.of_forall hbd)
  have htend_lhs : Filter.Tendsto
      (fun M : ℕ => phi a v 0 + 1 / 2 * phi a v 1 +
        (∫ y in (2 - a)..(2 + a), 1 / (y ^ 2 + v)) -
        3 * a / (2 * ((2 - a) ^ 2 + v) ^ 2) -
        1 / 2 * phi a v ((M : ℝ) + 1) -
        (∫ y in ((M : ℝ) + 2 - a)..((M : ℝ) + 2 + a), 1 / (y ^ 2 + v)))
      Filter.atTop
      (nhds (phi a v 0 + 1 / 2 * phi a v 1 +
        (∫ y in (2 - a)..(2 + a), 1 / (y ^ 2 + v)) -
        3 * a / (2 * ((2 - a) ^ 2 + v) ^ 2) - 1 / 2 * 0 - 0)) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.mul htend_end)).sub htend_tail)
  have hlim_le := le_of_tendsto_of_tendsto htend_lhs htend_sum
    ((Filter.eventually_ge_atTop 2).mono fun M hM => sum_phi_ge_finite ha0 ha1 hv hM)
  simp only [mul_zero, sub_zero] at hlim_le
  have hcs := cs_lower_bound ha0 ha1 hv
  have hrat := rational_margin_nonneg ha0 ha1 hv
  linarith only [hlim_le, hcs, hrat]

private lemma log_F_ratio_eq_integral {a u0 u1 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu0 : 0 ≤ u0) (hu01 : u0 ≤ u1) {N : ℕ} (hN : 1 ≤ N) :
    Real.log (F a u1 N / F a u0 N) =
      ∫ v in u0..u1, ∑ j ∈ Finset.range (N + 1), phi a v j := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ^ (4 * a) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
  have h_quot : F a u1 N / F a u0 N =
      ∏ j ∈ Finset.range (N + 1),
        ((((j : ℝ) + 1 - a) ^ 2 + u1) / (((j : ℝ) + 1 - a) ^ 2 + u0)) /
        ((((j : ℝ) + 1 + a) ^ 2 + u1) / (((j : ℝ) + 1 + a) ^ 2 + u0)) := by
    rw [F, F, mul_div_mul_left _ _ hN_ne, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : 0 < (j : ℝ) + 1 - a := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have d10 : ((j : ℝ) + 1 - a) ^ 2 + u0 ≠ 0 := by positivity
    have d11 : ((j : ℝ) + 1 - a) ^ 2 + u1 ≠ 0 := by
      have : 0 ≤ u1 := le_trans hu0 hu01; positivity
    have d20 : ((j : ℝ) + 1 + a) ^ 2 + u0 ≠ 0 := by positivity
    have d21 : ((j : ℝ) + 1 + a) ^ 2 + u1 ≠ 0 := by
      have : 0 ≤ u1 := le_trans hu0 hu01; positivity
    field_simp [d10, d11, d20, d21]
  rw [h_quot, Real.log_prod (fun j _ => by
    have h1 : 0 < (j : ℝ) + 1 - a := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h2 : 0 < (j : ℝ) + 1 + a := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have : 0 ≤ u1 := le_trans hu0 hu01
    positivity)]
  have h_term : ∀ j ∈ Finset.range (N + 1),
      Real.log (((((j : ℝ) + 1 - a) ^ 2 + u1) / (((j : ℝ) + 1 - a) ^ 2 + u0)) /
        ((((j : ℝ) + 1 + a) ^ 2 + u1) / (((j : ℝ) + 1 + a) ^ 2 + u0))) =
      ∫ v in u0..u1, phi a v j := by
    intro j _
    have h1 : 0 < (j : ℝ) + 1 - a := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h2 : 0 < (j : ℝ) + 1 + a := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hu1 : 0 ≤ u1 := le_trans hu0 hu01
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    let G : ℝ → ℝ := fun v =>
      Real.log (((j : ℝ) + 1 - a) ^ 2 + v) - Real.log (((j : ℝ) + 1 + a) ^ 2 + v)
    have hG : ∀ v ∈ uIcc u0 u1, HasDerivAt G (phi a v j) v := by
      intro v hv
      rw [uIcc_of_le hu01] at hv
      have hv0 : 0 ≤ v := le_trans hu0 hv.1
      have hd1 : ((j : ℝ) + 1 - a) ^ 2 + v ≠ 0 := by positivity
      have hd2 : ((j : ℝ) + 1 + a) ^ 2 + v ≠ 0 := by positivity
      have ha' := ((hasDerivAt_id v).const_add (((j : ℝ) + 1 - a) ^ 2)).log hd1
      have hb' := ((hasDerivAt_id v).const_add (((j : ℝ) + 1 + a) ^ 2)).log hd2
      exact (ha'.sub hb').congr_deriv (by dsimp [phi])
    have hint : IntervalIntegrable (fun v => phi a v j) volume u0 u1 := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.sub ?_ ?_)
      · refine ContinuousOn.div continuousOn_const (by fun_prop) fun v hv => ?_
        rw [uIcc_of_le hu01] at hv
        have hv0 : 0 ≤ v := le_trans hu0 hv.1
        positivity
      · refine ContinuousOn.div continuousOn_const (by fun_prop) fun v hv => ?_
        rw [uIcc_of_le hu01] at hv
        have hv0 : 0 ≤ v := le_trans hu0 hv.1
        positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
    simp only [G]; ring
  rw [Finset.sum_congr rfl h_term, intervalIntegral.integral_finsetSum]
  intro j _
  refine ContinuousOn.intervalIntegrable (ContinuousOn.sub ?_ ?_)
  · refine ContinuousOn.div continuousOn_const (by fun_prop) fun v hv => ?_
    rw [uIcc_of_le hu01] at hv
    have hv0 : 0 ≤ v := le_trans hu0 hv.1
    have h1 : 0 < (j : ℝ) + 1 - a := by linarith [Nat.cast_nonneg (α := ℝ) j]
    positivity
  · refine ContinuousOn.div continuousOn_const (by fun_prop) fun v hv => ?_
    rw [uIcc_of_le hu01] at hv
    have hv0 : 0 ≤ v := le_trans hu0 hv.1
    have h2 : 0 < (j : ℝ) + 1 + a := by linarith [Nat.cast_nonneg (α := ℝ) j]
    positivity

private lemma log_F_upper_bound {a u1 : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hu1 : 0 ≤ u1)
    {N : ℕ} (hN : 2 ≤ N) :
    Real.log (F a u1 N / ((1 + a) ^ 2 + u1) ^ (2 * a)) ≤
      2 * a * Real.log ((4 + u1) / ((1 + a) ^ 2 + u1)) +
        ∑' j : ℕ, 18 / (((j : ℝ) + 2) ^ 2 + u1) := by
  have hN1 : 1 ≤ N := by omega
  have hF1 : 0 < F a u1 N := F_pos ha0 ha1 hu1 hN1
  have hrhs_pos : 0 < ((1 + a) ^ 2 + u1) ^ (2 * a) := Real.rpow_pos_of_pos (by positivity) _
  rw [Real.log_div hF1.ne' hrhs_pos.ne', F,
    Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (Finset.prod_pos fun j _ => by
      have h1 : 0 < (j : ℝ) + 1 - a := by linarith [Nat.cast_nonneg (α := ℝ) j]
      positivity).ne',
    Real.log_rpow (by positivity) _, Real.log_rpow (by positivity) _,
    Real.log_prod (fun j _ => by
      have h1 : 0 < (j : ℝ) + 1 - a := by linarith [Nat.cast_nonneg (α := ℝ) j]
      positivity)]
  have hNsq_log : 4 * a * Real.log (N : ℝ) = 2 * a * Real.log ((N : ℝ) ^ 2) := by
    rw [Real.log_pow]; push_cast; ring
  have hN_tel : Real.log ((N : ℝ) ^ 2) =
      Real.log ((N : ℝ) ^ 2 / (((N : ℝ) + 1) ^ 2 + u1)) + Real.log (1 + u1) +
        Real.log ((4 + u1) / (1 + u1)) +
        ∑ j ∈ Finset.Ico 1 N, Real.log ((((j : ℝ) + 2) ^ 2 + u1) / (((j : ℝ) + 1) ^ 2 + u1)) := by
    have hprod_tel : ∏ j ∈ Finset.Ico 1 N, ((((j : ℝ) + 2) ^ 2 + u1) / (((j : ℝ) + 1) ^ 2 + u1)) =
        (((N : ℝ) + 1) ^ 2 + u1) / (4 + u1) := by
      have hgen : ∀ M : ℕ, 1 ≤ M →
          ∏ j ∈ Finset.Ico 1 M, ((((j : ℝ) + 2) ^ 2 + u1) / (((j : ℝ) + 1) ^ 2 + u1)) =
            (((M : ℝ) + 1) ^ 2 + u1) / (4 + u1) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base =>
          have hd : 4 + u1 ≠ 0 := by positivity
          simp; field_simp [hd]; ring
        | succ k hk ih =>
          rw [Finset.prod_Ico_succ_top hk, ih]
          have hd1 : ((k : ℝ) + 1) ^ 2 + u1 ≠ 0 := by positivity
          have hd2 : 4 + u1 ≠ 0 := by positivity
          field_simp [hd1, hd2]
          push_cast; ring
      exact hgen N hN1
    have hsum_log : ∑ j ∈ Finset.Ico 1 N, Real.log ((((j : ℝ) + 2) ^ 2 + u1) / (((j : ℝ) + 1) ^ 2 + u1)) =
        Real.log ((((N : ℝ) + 1) ^ 2 + u1) / (4 + u1)) := by
      rw [← Real.log_prod (fun j _ => by positivity), hprod_tel]
    rw [hsum_log, Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    ring
  have hN_neg : Real.log ((N : ℝ) ^ 2 / (((N : ℝ) + 1) ^ 2 + u1)) ≤ 0 := by
    refine Real.log_nonpos (by positivity) ?_
    rw [div_le_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hprod_split : ∑ j ∈ Finset.range (N + 1),
      Real.log ((((j : ℝ) + 1 - a) ^ 2 + u1) / (((j : ℝ) + 1 + a) ^ 2 + u1)) =
      Real.log (((1 - a) ^ 2 + u1) / ((1 + a) ^ 2 + u1)) +
        Real.log ((((N : ℝ) + 1 - a) ^ 2 + u1) / (((N : ℝ) + 1 + a) ^ 2 + u1)) +
        ∑ j ∈ Finset.Ico 1 N,
          Real.log ((((j : ℝ) + 1 - a) ^ 2 + u1) / (((j : ℝ) + 1 + a) ^ 2 + u1)) := by
    rw [Finset.sum_range_succ, Finset.range_eq_Ico]
    have hIco : Finset.Ico 0 N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp; omega
    rw [hIco, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, zero_add]
    ring
  have hj0_neg : Real.log (((1 - a) ^ 2 + u1) / ((1 + a) ^ 2 + u1)) ≤ 0 := by
    refine Real.log_nonpos (by positivity) ?_
    rw [div_le_one (by positivity)]
    nlinarith
  have hjN_neg : Real.log ((((N : ℝ) + 1 - a) ^ 2 + u1) / (((N : ℝ) + 1 + a) ^ 2 + u1)) ≤ 0 := by
    refine Real.log_nonpos (by positivity) ?_
    rw [div_le_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hT_bound : ∀ j ∈ Finset.Ico 1 N,
      Real.log ((((j : ℝ) + 1 - a) ^ 2 + u1) / (((j : ℝ) + 1 + a) ^ 2 + u1)) +
        2 * a * Real.log ((((j : ℝ) + 2) ^ 2 + u1) / (((j : ℝ) + 1) ^ 2 + u1)) ≤
      18 / (((j : ℝ) + 1) ^ 2 + u1) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    set x : ℝ := (j : ℝ) + 1
    have hx2 : 2 ≤ x := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      linarith
    have hxm : 0 < x - a := by linarith
    have hxp : 0 < x + a := by linarith
    have h1 : Real.log (((x - a) ^ 2 + u1) / ((x + a) ^ 2 + u1)) ≤
        -(4 * a * x / ((x + a) ^ 2 + u1)) := by
      have hpos : 0 < ((x - a) ^ 2 + u1) / ((x + a) ^ 2 + u1) := by positivity
      have hle := Real.log_le_sub_one_of_pos hpos
      have heq : ((x - a) ^ 2 + u1) / ((x + a) ^ 2 + u1) - 1 = -(4 * a * x / ((x + a) ^ 2 + u1)) := by
        have hden : (x + a) ^ 2 + u1 ≠ 0 := by positivity
        field_simp [hden]; ring
      linarith
    have h2 : Real.log (((x + 1) ^ 2 + u1) / (x ^ 2 + u1)) ≤ (2 * x + 1) / (x ^ 2 + u1) := by
      have hpos : 0 < ((x + 1) ^ 2 + u1) / (x ^ 2 + u1) := by positivity
      have hle := Real.log_le_sub_one_of_pos hpos
      have heq : ((x + 1) ^ 2 + u1) / (x ^ 2 + u1) - 1 = (2 * x + 1) / (x ^ 2 + u1) := by
        have hden : x ^ 2 + u1 ≠ 0 := by positivity
        field_simp [hden]; ring
      linarith
    have h3 : -(4 * a * x / ((x + a) ^ 2 + u1)) + 2 * a * ((2 * x + 1) / (x ^ 2 + u1)) ≤
        18 / (x ^ 2 + u1) := by
      have hd1 : 0 < x ^ 2 + u1 := by positivity
      have hd2 : 0 < (x + a) ^ 2 + u1 := by positivity
      rw [← sub_nonneg]
      have hid : 18 / (x ^ 2 + u1) -
          (-(4 * a * x / ((x + a) ^ 2 + u1)) + 2 * a * ((2 * x + 1) / (x ^ 2 + u1))) =
          ((18 - 2 * a - 8 * a ^ 2) * x ^ 2 + (36 * a - 4 * a ^ 3 - 4 * a ^ 2) * x +
            (18 * a ^ 2 - 2 * a ^ 3) + (18 - 2 * a) * u1) / ((x ^ 2 + u1) * ((x + a) ^ 2 + u1)) := by
        field_simp [hd1.ne', hd2.ne']
        ring
      rw [hid]
      have hc0 : 0 ≤ 18 * a ^ 2 - 2 * a ^ 3 := by nlinarith
      have hc1 : 0 ≤ 18 - 2 * a - 8 * a ^ 2 := by nlinarith
      have hc2 : 0 ≤ 36 * a - 4 * a ^ 3 - 4 * a ^ 2 := by nlinarith
      have hc3 : 0 ≤ 18 - 2 * a := by linarith
      positivity
    have h2' : 2 * a * Real.log (((x + 1) ^ 2 + u1) / (x ^ 2 + u1)) ≤
        2 * a * ((2 * x + 1) / (x ^ 2 + u1)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hx1 : x + 1 = (j : ℝ) + 2 := by simp only [x]; ring
    rw [← hx1]
    calc
      Real.log (((x - a) ^ 2 + u1) / ((x + a) ^ 2 + u1)) +
          2 * a * Real.log (((x + 1) ^ 2 + u1) / (x ^ 2 + u1))
          ≤ -(4 * a * x / ((x + a) ^ 2 + u1)) + 2 * a * ((2 * x + 1) / (x ^ 2 + u1)) := add_le_add h1 h2'
      _ ≤ 18 / (x ^ 2 + u1) := h3
  have hsum_T : ∑ j ∈ Finset.Ico 1 N,
      (Real.log ((((j : ℝ) + 1 - a) ^ 2 + u1) / (((j : ℝ) + 1 + a) ^ 2 + u1)) +
        2 * a * Real.log ((((j : ℝ) + 2) ^ 2 + u1) / (((j : ℝ) + 1) ^ 2 + u1))) ≤
      ∑ j ∈ Finset.Ico 1 N, 18 / (((j : ℝ) + 1) ^ 2 + u1) :=
    Finset.sum_le_sum hT_bound
  have hsum_tail : ∑ j ∈ Finset.Ico 1 N, 18 / (((j : ℝ) + 1) ^ 2 + u1) ≤
      ∑' j : ℕ, 18 / (((j : ℝ) + 2) ^ 2 + u1) := by
    have h_shift : ∑ j ∈ Finset.Ico 1 N, 18 / (((j : ℝ) + 1) ^ 2 + u1) =
        ∑ j ∈ Finset.range (N - 1), 18 / (((j : ℝ) + 2) ^ 2 + u1) := by
      have h_eq : Finset.Ico 1 N = (Finset.range (N - 1)).image (· + 1) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hk; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega
      rw [h_eq, Finset.sum_image (fun a _ b _ h => Nat.succ_injective h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring_nf
    rw [h_shift]
    have hsum_conv : Summable (fun j : ℕ => 18 / (((j : ℝ) + 2) ^ 2 + u1)) := by
      have h_inv : Summable (fun j : ℕ => 18 / ((j : ℝ) + 2) ^ 2) := by
        have h0 : Summable (fun k : ℕ => 18 / ((k : ℝ) + 1) ^ 2) := by
          simpa [div_eq_mul_inv] using summable_one_div_succ_sq.mul_left 18
        have heq : (fun j : ℕ => 18 / ((j : ℝ) + 2) ^ 2) =
            (fun k : ℕ => 18 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) := by
          ext j; push_cast; ring_nf
        rw [heq]
        exact (summable_nat_add_iff (f := fun k : ℕ => 18 / ((k : ℝ) + 1) ^ 2) 1).mpr h0
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) h_inv
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    exact hsum_conv.sum_le_tsum (Finset.range (N - 1)) (fun _ _ => by positivity)
  have h_log_combine : 2 * a * Real.log (1 + u1) + 2 * a * Real.log ((4 + u1) / (1 + u1)) -
      2 * a * Real.log ((1 + a) ^ 2 + u1) =
      2 * a * Real.log ((4 + u1) / ((1 + a) ^ 2 + u1)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
    ring
  rw [hNsq_log, hN_tel, hprod_split, mul_add, mul_add, mul_add, Finset.mul_sum]
  have h_sum_eq :
      (∑ i ∈ Finset.Ico 1 N, 2 * a * Real.log ((((i : ℝ) + 2) ^ 2 + u1) / (((i : ℝ) + 1) ^ 2 + u1))) +
        ∑ j ∈ Finset.Ico 1 N, Real.log ((((j : ℝ) + 1 - a) ^ 2 + u1) / (((j : ℝ) + 1 + a) ^ 2 + u1)) =
      ∑ j ∈ Finset.Ico 1 N,
        (Real.log ((((j : ℝ) + 1 - a) ^ 2 + u1) / (((j : ℝ) + 1 + a) ^ 2 + u1)) +
          2 * a * Real.log ((((j : ℝ) + 2) ^ 2 + u1) / (((j : ℝ) + 1) ^ 2 + u1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => add_comm _ _
  have hN_neg' : 2 * a * Real.log ((N : ℝ) ^ 2 / (((N : ℝ) + 1) ^ 2 + u1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hN_neg
  linarith [hN_neg', hj0_neg, hjN_neg, hsum_T, hsum_tail, h_log_combine, h_sum_eq]

private lemma tendsto_tail_err :
    Filter.Tendsto (fun u1 : ℝ => ∑' j : ℕ, 18 / (((j : ℝ) + 2) ^ 2 + u1))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hbase : Summable (fun j : ℕ => 18 / ((j : ℝ) + 2) ^ 2) := by
    have h0 : Summable (fun k : ℕ => 18 / ((k : ℝ) + 1) ^ 2) := by
      simpa [div_eq_mul_inv] using summable_one_div_succ_sq.mul_left 18
    have heq : (fun j : ℕ => 18 / ((j : ℝ) + 2) ^ 2) =
        (fun k : ℕ => 18 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) := by
      ext j; push_cast; ring_nf
    rw [heq]
    exact (summable_nat_add_iff (f := fun k : ℕ => 18 / ((k : ℝ) + 1) ^ 2) 1).mpr h0
  have hsum_nat := hbase.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hsum_nat
  obtain ⟨K, hK⟩ := hsum_nat (δ / 2) (half_pos hδ)
  have hK_tail : ∑' j : ℕ, 18 / (((j + K : ℕ) : ℝ) + 2) ^ 2 < δ / 2 := by
    have hsplit := hbase.sum_add_tsum_nat_add K
    have hdist := hK K le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hsplit, hdist.1]
  refine ⟨max 1 (36 * (K : ℝ) / δ + 1), fun u1 hu1 => ?_⟩
  have hu1_pos : 0 < u1 := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hu1)
  have hu1_bd : 36 * (K : ℝ) / δ < u1 := by
    have := le_trans (le_max_right 1 _) hu1
    linarith
  have hconv_u1 : Summable (fun j : ℕ => 18 / (((j : ℝ) + 2) ^ 2 + u1)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) hbase
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hsplit_u1 := hconv_u1.sum_add_tsum_nat_add K
  have hhead : ∑ j ∈ Finset.range K, 18 / (((j : ℝ) + 2) ^ 2 + u1) ≤ 18 * (K : ℝ) / u1 := by
    calc
      ∑ j ∈ Finset.range K, 18 / (((j : ℝ) + 2) ^ 2 + u1)
          ≤ ∑ _j ∈ Finset.range K, 18 / u1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact div_le_div_of_nonneg_left (by norm_num) hu1_pos (by linarith [sq_nonneg ((j : ℝ) + 2)])
      _ = 18 * (K : ℝ) / u1 := by simp; ring
  have hhead_lt : 18 * (K : ℝ) / u1 ≤ δ / 2 := by
    rw [div_le_iff₀ hu1_pos]
    have : 36 * (K : ℝ) < u1 * δ := (div_lt_iff₀ hδ).mp hu1_bd
    linarith
  have htail : ∑' j : ℕ, 18 / ((((j + K : ℕ) : ℝ) + 2) ^ 2 + u1) ≤
      ∑' j : ℕ, 18 / (((j + K : ℕ) : ℝ) + 2) ^ 2 := by
    have hconv_tail1 : Summable (fun j : ℕ => 18 / ((((j + K : ℕ) : ℝ) + 2) ^ 2 + u1)) :=
      (summable_nat_add_iff K (f := fun n : ℕ => 18 / (((n : ℝ) + 2) ^ 2 + u1))).mpr hconv_u1
    have hconv_tail2 : Summable (fun j : ℕ => 18 / (((j + K : ℕ) : ℝ) + 2) ^ 2) :=
      (summable_nat_add_iff K (f := fun n : ℕ => 18 / ((n : ℝ) + 2) ^ 2)).mpr hbase
    refine hconv_tail1.tsum_le_tsum (fun j => ?_) hconv_tail2
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hnonneg : 0 ≤ ∑' j : ℕ, 18 / (((j : ℝ) + 2) ^ 2 + u1) :=
    tsum_nonneg fun _ => by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith [hsplit_u1, hhead, hhead_lt, htail, hK_tail]

end OMA.mo_160930_proof

theorem OMA.solution : type_of% @OMA.S_mo_160930.main := by
  intro s hs1 hs2
  by_cases hG2 : Complex.Gamma (2 - s) = 0
  · simp [hG2]
    exact Real.rpow_nonneg (norm_nonneg s) _
  by_cases hG1 : Complex.Gamma s = 0
  · simp [hG1]
    exact Real.rpow_nonneg (norm_nonneg s) _
  set a : ℝ := s.re - 1
  set u0 : ℝ := s.im ^ 2
  have ha0 : 0 < a := sub_pos.mpr hs1
  have ha1 : a < 1 := by linarith
  have hu0 : 0 ≤ u0 := sq_nonneg s.im
  set L0 : ℝ := ‖Complex.Gamma s / Complex.Gamma (2 - s)‖ ^ 2
  have hL0_pos : 0 < L0 := by
    have : Complex.Gamma s / Complex.Gamma (2 - s) ≠ 0 := div_ne_zero hG1 hG2
    exact sq_pos_of_pos (norm_pos_iff.mpr this)
  have hs_pos : 0 < s.re := by linarith
  have h2s_pos : 0 < (2 - s).re := by simp; linarith
  have htend_F : Filter.Tendsto (OMA.mo_160930_proof.F a u0) Filter.atTop (nhds L0) := by
    have hq : Filter.Tendsto (fun N => ‖OMA.mo_160930_proof.gammaSeq s N / OMA.mo_160930_proof.gammaSeq (2 - s) N‖ ^ 2)
        Filter.atTop (nhds L0) :=
      ((OMA.mo_160930_proof.tendsto_gammaSeq hs_pos).div
        (OMA.mo_160930_proof.tendsto_gammaSeq h2s_pos) hG2).norm.pow 2
    refine hq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact OMA.mo_160930_proof.norm_gammaSeq_div_sq hs1 hs2 hN
  set rhs0 : ℝ := ((1 + a) ^ 2 + u0) ^ (2 * a)
  have hrhs0_pos : 0 < rhs0 := Real.rpow_pos_of_pos (by positivity) _
  suffices hsq : L0 ≤ rhs0 by
    have hnorm_sq : ‖s‖ ^ 2 = (1 + a) ^ 2 + u0 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [a, u0]; ring
    have hrhs_sq : (Real.rpow ‖s‖ (2 * (s.re - 1))) ^ 2 = rhs0 := by
      change (‖s‖ ^ (2 * (s.re - 1))) ^ (2 : ℕ) = rhs0
      rw [← Real.rpow_natCast (‖s‖ ^ (2 * (s.re - 1))) 2, ← Real.rpow_mul (norm_nonneg s)]
      have hexp : 2 * (s.re - 1) * (2 : ℕ) = 2 * (2 * a) := by simp only [a]; push_cast; ring
      rw [hexp, Real.rpow_mul (norm_nonneg s), Real.rpow_two, hnorm_sq]
    have hle_sq : ‖Complex.Gamma s / Complex.Gamma (2 - s)‖ ^ 2 ≤
        (Real.rpow ‖s‖ (2 * (s.re - 1))) ^ 2 := by
      rw [hrhs_sq]; exact hsq
    have hrpow_nn : 0 ≤ Real.rpow ‖s‖ (2 * (s.re - 1)) := Real.rpow_nonneg (norm_nonneg s) _
    nlinarith [norm_nonneg (Complex.Gamma s / Complex.Gamma (2 - s)), hrpow_nn]
  rw [← Real.log_le_log_iff hL0_pos hrhs0_pos, ← sub_nonpos]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  have htend_log_err : Filter.Tendsto (fun u1 : ℝ => 2 * a * Real.log ((4 + u1) / ((1 + a) ^ 2 + u1)))
      Filter.atTop (nhds 0) := by
    have hq : Filter.Tendsto (fun u1 : ℝ => (4 + u1) / ((1 + a) ^ 2 + u1)) Filter.atTop (nhds 1) := by
      have h_id : ∀ᶠ u1 : ℝ in Filter.atTop,
          (4 + u1) / ((1 + a) ^ 2 + u1) = 1 + (4 - (1 + a) ^ 2) / ((1 + a) ^ 2 + u1) := by
        filter_upwards [Filter.eventually_gt_atTop 0] with u1 hu1
        have hd : (1 + a) ^ 2 + u1 ≠ 0 := by positivity
        field_simp [hd]; ring
      refine Filter.Tendsto.congr' (h_id.mono fun _ h => h.symm) ?_
      have h0 : Filter.Tendsto (fun u1 : ℝ => (4 - (1 + a) ^ 2) / ((1 + a) ^ 2 + u1)) Filter.atTop (nhds 0) :=
        Filter.Tendsto.div_atTop tendsto_const_nhds
          (Filter.tendsto_atTop_add_const_left Filter.atTop ((1 + a) ^ 2) Filter.tendsto_id)
      simpa using Filter.Tendsto.const_add 1 h0
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
    rw [Real.log_one] at hlog
    simpa using Filter.Tendsto.const_mul (2 * a) hlog
  have htend_tail_err : Filter.Tendsto (fun u1 : ℝ => ∑' j : ℕ, 18 / (((j : ℝ) + 2) ^ 2 + u1))
      Filter.atTop (nhds 0) := OMA.mo_160930_proof.tendsto_tail_err
  have htend_both := htend_log_err.add htend_tail_err
  rw [add_zero, Metric.tendsto_atTop] at htend_both
  obtain ⟨U1, hU1⟩ := htend_both (ε / 2) (half_pos hε)
  set u1 : ℝ := max (u0 + 1) U1
  have hu01 : u0 ≤ u1 := by linarith [le_max_left (u0 + 1) U1]
  have hu1_pos : 0 ≤ u1 := le_trans hu0 hu01
  have hU1_bd : 2 * a * Real.log ((4 + u1) / ((1 + a) ^ 2 + u1)) +
      ∑' j : ℕ, 18 / (((j : ℝ) + 2) ^ 2 + u1) < ε / 2 := by
    have := hU1 u1 (le_max_right (u0 + 1) U1)
    rw [Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hbound_sum : Summable (fun j : ℕ => 4 / ((j : ℝ) + 1 - a) ^ 2) :=
    OMA.mo_160930_proof.summable_bound_phi ha1
  set B : ℝ := ∑' j : ℕ, 4 / ((j : ℝ) + 1 - a) ^ 2
  have h_sum_cont : ∀ N : ℕ, ContinuousOn
      (fun v => ∑ j ∈ Finset.range (N + 1), OMA.mo_160930_proof.phi a v j)
      (Set.Icc u0 u1) := by
    intro N
    refine continuousOn_finsetSum (Finset.range (N + 1)) fun j _ => ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.div continuousOn_const (by fun_prop) fun v hv => ?_
      have hv0 : 0 ≤ v := le_trans hu0 hv.1
      have h1 : 0 < (j : ℝ) + 1 - a := by linarith [Nat.cast_nonneg (α := ℝ) j]
      positivity
    · refine ContinuousOn.div continuousOn_const (by fun_prop) fun v hv => ?_
      have hv0 : 0 ≤ v := le_trans hu0 hv.1
      have h2 : 0 < (j : ℝ) + 1 + a := by linarith [Nat.cast_nonneg (α := ℝ) j]
      positivity
  have h_sum_aesm : ∀ N : ℕ, MeasureTheory.AEStronglyMeasurable
      (fun v => ∑ j ∈ Finset.range (N + 1), OMA.mo_160930_proof.phi a v j)
      (MeasureTheory.volume.restrict (Set.Ioc u0 u1)) := fun N =>
    ((h_sum_cont N).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hB_int : MeasureTheory.IntegrableOn (fun _ : ℝ => B) (Set.Ioc u0 u1) MeasureTheory.volume :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ => B) (Set.Icc u0 u1)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have htend_int : Filter.Tendsto
      (fun N : ℕ => ∫ v in u0..u1, ∑ j ∈ Finset.range (N + 1), OMA.mo_160930_proof.phi a v j)
      Filter.atTop
      (nhds (∫ v in u0..u1, ∑' j : ℕ, OMA.mo_160930_proof.phi a v j)) := by
    simp_rw [intervalIntegral.integral_of_le hu01]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => B) h_sum_aesm hB_int ?_ ?_
    · intro N
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with v hv
      have hv0 : 0 ≤ v := le_trans hu0 hv.1.le
      have hnonneg : 0 ≤ ∑ j ∈ Finset.range (N + 1), OMA.mo_160930_proof.phi a v j :=
        Finset.sum_nonneg fun j _ =>
          OMA.mo_160930_proof.phi_nonneg ha0.le ha1 hv0 (Nat.cast_nonneg j)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      calc
        ∑ j ∈ Finset.range (N + 1), OMA.mo_160930_proof.phi a v j
            ≤ ∑ j ∈ Finset.range (N + 1), 4 / ((j : ℝ) + 1 - a) ^ 2 :=
              Finset.sum_le_sum fun j _ =>
                OMA.mo_160930_proof.phi_le_inv_sq ha0.le ha1 hv0 j
        _ ≤ B := hbound_sum.sum_le_tsum (Finset.range (N + 1)) (fun _ _ => by positivity)
    · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with v hv
      have hv0 : 0 ≤ v := le_trans hu0 hv.1.le
      exact (OMA.mo_160930_proof.summable_phi ha0 ha1 hv0).hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_add_atTop_nat 1)
  have hint_lower : 2 * a * Real.log (((1 + a) ^ 2 + u1) / ((1 + a) ^ 2 + u0)) ≤
      ∫ v in u0..u1, ∑' j : ℕ, OMA.mo_160930_proof.phi a v j := by
    have hint_l : IntervalIntegrable (fun v => 2 * a / ((1 + a) ^ 2 + v)) MeasureTheory.volume u0 u1 := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const (by fun_prop) fun v hv => ?_)
      rw [Set.uIcc_of_le hu01] at hv
      have hv0 : 0 ≤ v := le_trans hu0 hv.1
      positivity
    have h_lhs_eval : ∫ v in u0..u1, 2 * a / ((1 + a) ^ 2 + v) =
        2 * a * Real.log (((1 + a) ^ 2 + u1) / ((1 + a) ^ 2 + u0)) := by
      let G : ℝ → ℝ := fun v => 2 * a * Real.log ((1 + a) ^ 2 + v)
      have hG : ∀ v ∈ Set.uIcc u0 u1, HasDerivAt G (2 * a / ((1 + a) ^ 2 + v)) v := by
        intro v hv
        rw [Set.uIcc_of_le hu01] at hv
        have hv0 : 0 ≤ v := le_trans hu0 hv.1
        have hd : (1 + a) ^ 2 + v ≠ 0 := by positivity
        have hl := ((hasDerivAt_id v).const_add ((1 + a) ^ 2)).log hd
        exact (hl.const_mul (2 * a)).congr_deriv (by simp only [id_eq]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint_l]
      simp only [G]
      rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    have hint_r : IntervalIntegrable (fun v => ∑' j : ℕ, OMA.mo_160930_proof.phi a v j)
        MeasureTheory.volume u0 u1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu01]
      refine MeasureTheory.Integrable.mono' hB_int ?_ ?_
      · refine aestronglyMeasurable_of_tendsto_ae Filter.atTop h_sum_aesm ?_
        · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
          filter_upwards with v hv
          have hv0 : 0 ≤ v := le_trans hu0 hv.1.le
          exact (OMA.mo_160930_proof.summable_phi ha0 ha1 hv0).hasSum.tendsto_sum_nat.comp
            (Filter.tendsto_add_atTop_nat 1)
      · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        filter_upwards with v hv
        have hv0 : 0 ≤ v := le_trans hu0 hv.1.le
        have hsum := OMA.mo_160930_proof.summable_phi ha0 ha1 hv0
        have hnonneg : 0 ≤ ∑' j : ℕ, OMA.mo_160930_proof.phi a v j :=
          tsum_nonneg fun j => OMA.mo_160930_proof.phi_nonneg ha0.le ha1 hv0 (Nat.cast_nonneg j)
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        exact hsum.tsum_le_tsum (fun j => OMA.mo_160930_proof.phi_le_inv_sq ha0.le ha1 hv0 j) hbound_sum
    rw [← h_lhs_eval]
    refine intervalIntegral.integral_mono_on hu01 hint_l hint_r fun v hv =>
      (OMA.mo_160930_proof.sum_phi_ge ha0 ha1 (le_trans hu0 hv.1))
  have htend_log_F0 : Filter.Tendsto (fun N : ℕ => Real.log (OMA.mo_160930_proof.F a u0 N))
      Filter.atTop (nhds (Real.log L0)) :=
    (Real.continuousAt_log hL0_pos.ne').tendsto.comp htend_F
  have htend_left : Filter.Tendsto
      (fun N : ℕ => Real.log (OMA.mo_160930_proof.F a u0 N) - Real.log rhs0)
      Filter.atTop (nhds (Real.log L0 - Real.log rhs0)) :=
    htend_log_F0.sub tendsto_const_nhds
  have hev_bound : ∀ᶠ N : ℕ in Filter.atTop,
      Real.log (OMA.mo_160930_proof.F a u0 N) - Real.log rhs0 ≤ ε := by
    have h_ev_int : ∀ᶠ N : ℕ in Filter.atTop,
        2 * a * Real.log (((1 + a) ^ 2 + u1) / ((1 + a) ^ 2 + u0)) - ε / 2 ≤
          ∫ v in u0..u1, ∑ j ∈ Finset.range (N + 1), OMA.mo_160930_proof.phi a v j := by
      have ht := (Metric.tendsto_atTop.mp htend_int) (ε / 2) (half_pos hε)
      obtain ⟨N0, hN0⟩ := ht
      rw [Filter.eventually_atTop]
      refine ⟨N0, fun N hN => ?_⟩
      have := hN0 N hN
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.1, hint_lower]
    filter_upwards [Filter.eventually_ge_atTop 2, h_ev_int] with N hN2 hN_int
    have hN1 : 1 ≤ N := by omega
    have hF0 : 0 < OMA.mo_160930_proof.F a u0 N := OMA.mo_160930_proof.F_pos ha0 ha1 hu0 hN1
    have hF1 : 0 < OMA.mo_160930_proof.F a u1 N := OMA.mo_160930_proof.F_pos ha0 ha1 hu1_pos hN1
    have hrhs1_pos : 0 < ((1 + a) ^ 2 + u1) ^ (2 * a) := Real.rpow_pos_of_pos (by positivity) _
    have hrat_eq := OMA.mo_160930_proof.log_F_ratio_eq_integral ha0 ha1 hu0 hu01 hN1
    rw [Real.log_div hF1.ne' hF0.ne'] at hrat_eq
    have hup := OMA.mo_160930_proof.log_F_upper_bound ha0 ha1 hu1_pos hN2
    rw [Real.log_div hF1.ne' hrhs1_pos.ne'] at hup
    have hlog_sub : Real.log (((1 + a) ^ 2 + u1) / ((1 + a) ^ 2 + u0)) =
        Real.log ((1 + a) ^ 2 + u1) - Real.log ((1 + a) ^ 2 + u0) :=
      Real.log_div (by positivity) (by positivity)
    have hrhs0_log : Real.log rhs0 = 2 * a * Real.log ((1 + a) ^ 2 + u0) := Real.log_rpow (by positivity) _
    have hrhs1_log : Real.log (((1 + a) ^ 2 + u1) ^ (2 * a)) = 2 * a * Real.log ((1 + a) ^ 2 + u1) :=
      Real.log_rpow (by positivity) _
    rw [hlog_sub, mul_sub] at hN_int
    linarith [hrat_eq, hup, hU1_bd, hN_int, hrhs0_log, hrhs1_log]
  exact le_of_tendsto htend_left hev_bound
