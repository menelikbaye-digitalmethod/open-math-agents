import OMAStatements.S_mo_361027

open MeasureTheory Measure Filter Function Manifold Bundle Set TopologicalSpace
open scoped ContDiff Topology ENNReal
open OMA.S_mo_361027

namespace OMA.X_mo_361027

abbrev P := ℂ × ℝ × ℝ
abbrev H := WithLp 2 (ℝ × ℝ)
abbrev E := WithLp 2 (ℂ × H)

noncomputable def unpack : E ≃L[ℝ] P :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ H).trans
    ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ))

noncomputable def pack : P ≃L[ℝ] E := unpack.symm

theorem pack_apply (v : P) :
    pack v = WithLp.toLp 2 (v.1, WithLp.toLp 2 (v.2.1, v.2.2)) := rfl

theorem norm_fst_pack (v : P) : ‖v.1‖ ≤ ‖pack v‖ := by
  rw [pack_apply]
  exact WithLp.norm_fst_le ℂ (WithLp.toLp 2 (v.1, WithLp.toLp 2 (v.2.1, v.2.2)))

theorem norm_mid_pack (v : P) : ‖v.2.1‖ ≤ ‖pack v‖ := by
  rw [pack_apply]
  exact (WithLp.norm_fst_le ℝ (WithLp.toLp 2 v.2)).trans
    (WithLp.norm_snd_le ℂ (WithLp.toLp 2 (v.1, WithLp.toLp 2 v.2)))

theorem norm_last_pack (v : P) : ‖v.2.2‖ ≤ ‖pack v‖ := by
  rw [pack_apply]
  exact (WithLp.norm_snd_le ℝ (WithLp.toLp 2 v.2)).trans
    (WithLp.norm_snd_le ℂ (WithLp.toLp 2 (v.1, WithLp.toLp 2 v.2)))

theorem norm_pack_first (w : ℂ) : ‖pack (w, 0, 0)‖ = ‖w‖ := by
  change ‖WithLp.toLp 2 (w, WithLp.toLp 2 (0 : ℝ × ℝ))‖ = ‖w‖
  rw [WithLp.toLp_zero, WithLp.norm_toLp_fst]

theorem norm_pack_mid (t : ℝ) : ‖pack (0, t, 0)‖ = ‖t‖ := by
  simp [pack_apply, WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

theorem norm_pack_last (z : ℝ) : ‖pack (0, 0, z)‖ = ‖z‖ := by
  simp [pack_apply, WithLp.norm_toLp_snd]

theorem norm_pack_le (v : P) : ‖pack v‖ ≤ ‖v.1‖ + ‖v.2.1‖ + ‖v.2.2‖ := by
  have hv : v = (v.1, 0, 0) + (0, v.2.1, 0) + (0, 0, v.2.2) := by simp
  conv_lhs => rw [hv]
  simpa only [map_add, norm_pack_first, norm_pack_mid, norm_pack_last] using
    (norm_add_le (pack (v.1, 0, 0) + pack (0, v.2.1, 0)) (pack (0, 0, v.2.2))).trans
      (add_le_add (norm_add_le (pack (v.1, 0, 0)) (pack (0, v.2.1, 0))) le_rfl)

noncomputable def rot (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem rot_norm (t : ℝ) : ‖rot t‖ = 1 := by simp [rot, Complex.norm_exp]

theorem rot_zero : rot 0 = 1 := by simp [rot]

theorem rot_mul_neg (t : ℝ) : rot t * rot (-t) = 1 := by
  rw [rot, rot, ← Complex.exp_add]
  simp

theorem rot_smooth : ContDiff ℝ ∞ rot := by
  change ContDiff ℝ ∞ (fun t => Complex.exp (Complex.ofRealCLM t * Complex.I))
  fun_prop

noncomputable def skew : P ≃ P where
  toFun v := (rot v.2.1 * v.1, v.2.1, Real.exp v.1.re * v.2.2)
  invFun v := (rot (-v.2.1) * v.1, v.2.1, Real.exp (-(rot (-v.2.1) * v.1).re) * v.2.2)
  left_inv v := by
    have h : rot (-v.2.1) * (rot v.2.1 * v.1) = v.1 := by
      rw [← mul_assoc, mul_comm (rot (-v.2.1)), rot_mul_neg, one_mul]
    change (rot (-v.2.1) * (rot v.2.1 * v.1), v.2.1,
      Real.exp (-(rot (-v.2.1) * (rot v.2.1 * v.1)).re) * (Real.exp v.1.re * v.2.2)) = v
    rw [h, ← mul_assoc, ← Real.exp_add]
    simp
  right_inv v := by
    have h : rot v.2.1 * (rot (-v.2.1) * v.1) = v.1 := by
      rw [← mul_assoc, rot_mul_neg, one_mul]
    change (rot v.2.1 * (rot (-v.2.1) * v.1), v.2.1,
      Real.exp (rot (-v.2.1) * v.1).re *
        (Real.exp (-(rot (-v.2.1) * v.1).re) * v.2.2)) = v
    rw [h, ← mul_assoc, ← Real.exp_add]
    simp

theorem skew_smooth : ContDiff ℝ ∞ skew := by
  change ContDiff ℝ ∞ (fun v : P => (rot v.2.1 * v.1, v.2.1, Real.exp (Complex.reCLM v.1) * v.2.2))
  have h : ContDiff ℝ ∞ (fun v : P => rot v.2.1) := rot_smooth.comp (by fun_prop)
  fun_prop

theorem skew_symm_smooth : ContDiff ℝ ∞ skew.symm := by
  change ContDiff ℝ ∞ (fun v : P => (rot (-v.2.1) * v.1, v.2.1,
    Real.exp (-(Complex.reCLM (rot (-v.2.1) * v.1))) * v.2.2))
  have h : ContDiff ℝ ∞ (fun v : P => rot (-v.2.1)) := rot_smooth.comp (by fun_prop)
  fun_prop

noncomputable def F : E ≃ E := unpack.toEquiv.trans (skew.trans pack.toEquiv)

theorem F_smooth : ContDiff ℝ ∞ F :=
  pack.contDiff.comp (skew_smooth.comp unpack.contDiff)

theorem F_symm_smooth : ContDiff ℝ ∞ F.symm :=
  pack.contDiff.comp (skew_symm_smooth.comp unpack.contDiff)

noncomputable def height (n : ℕ) (v : P) : ℝ :=
  ((∑ k ∈ Finset.range n, rot v.2.1 ^ k) * v.1).re

theorem height_smooth (n : ℕ) : ContDiff ℝ ∞ (height n) := by
  change ContDiff ℝ ∞ (fun v : P => Complex.reCLM ((∑ k ∈ Finset.range n, rot v.2.1 ^ k) * v.1))
  have h : ContDiff ℝ ∞ (fun v : P => rot v.2.1) := rot_smooth.comp (by fun_prop)
  have hs : ContDiff ℝ ∞ (fun v : P => ∑ k ∈ Finset.range n, rot v.2.1 ^ k) :=
    by
      induction n with
      | zero => simpa only [Finset.range_zero, Finset.sum_empty] using contDiff_const (c := (0 : ℂ))
      | succ n ih => simpa only [Finset.sum_range_succ] using ih.add (h.pow n)
  fun_prop

noncomputable def step (n : ℕ) (v : P) : P :=
  (rot v.2.1 ^ n * v.1, v.2.1, Real.exp (height n v) * v.2.2)

theorem skew_iterate (n : ℕ) : (skew : P → P)^[n] = step n := by
  induction n with
  | zero => ext v <;> simp [step, height]
  | succ n ih =>
    funext v
    rw [Function.iterate_succ_apply', ih]
    change (rot v.2.1 * (rot v.2.1 ^ n * v.1), v.2.1,
      Real.exp (rot v.2.1 ^ n * v.1).re * (Real.exp (height n v) * v.2.2)) = step (n + 1) v
    have hh : height (n + 1) v = (rot v.2.1 ^ n * v.1).re + height n v := by
      simp only [height, Finset.sum_range_succ, add_mul, Complex.add_re, add_comm]
    simp [step, pow_succ', mul_assoc, hh, Real.exp_add]

theorem F_iterate (n : ℕ) : (F : E → E)^[n] = pack ∘ step n ∘ unpack := by
  rw [← skew_iterate]
  induction n with
  | zero => ext v <;> simp [pack]
  | succ n ih =>
    funext v
    simp only [Function.iterate_succ_apply', Function.comp_apply, ih]
    change pack (skew (unpack (pack ((skew : P → P)^[n] (unpack v))))) =
      pack (skew ((skew : P → P)^[n] (unpack v)))
    simp [pack]


noncomputable def coordW : P →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℝ × ℝ)

noncomputable def coordT : P →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ))

noncomputable def coordZ : P →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ))

noncomputable def angularRate (n : ℕ) (t : ℝ) : ℂ :=
  n * rot t ^ (n - 1) * deriv rot t

noncomputable def stepDerivative (n : ℕ) (w : ℂ) (t : ℝ) : P →L[ℝ] P :=
  (rot t ^ n • coordW + (angularRate n t * w) • (Complex.ofRealCLM.comp coordT)).prod
    (coordT.prod (Real.exp (height n (w, t, 0)) • coordZ))

theorem stepDerivative_apply (n : ℕ) (w : ℂ) (t : ℝ) (v : P) :
    stepDerivative n w t v =
      (rot t ^ n * v.1 + (angularRate n t * w) * (v.2.1 : ℂ),
        v.2.1, Real.exp (height n (w, t, 0)) * v.2.2) := rfl

theorem step_hasFDerivAt (n : ℕ) (w : ℂ) (t : ℝ) :
    HasFDerivAt (step n) (stepDerivative n w t) (w, t, 0) := by
  let v : P := (w, t, 0)
  have hp : HasDerivAt (fun a => rot a ^ n) (angularRate n t) t := by
    simpa only [angularRate] using ((rot_smooth.differentiable (by simp) t).hasDerivAt.fun_pow n)
  have h1 := hp.hasFDerivAt.comp v (coordT.hasFDerivAt (x := v))
  have h2 := (h1.mul (coordW.hasFDerivAt (x := v)))
  have hExp : DifferentiableAt ℝ (fun p : P => Real.exp (height n p)) v :=
    Real.differentiable_exp.differentiableAt.comp v ((height_smooth n).differentiable (by simp) v)
  have h3 := hExp.hasFDerivAt.mul (coordZ.hasFDerivAt (x := v))
  refine (h2.prodMk ((coordT.hasFDerivAt (x := v)).prodMk h3)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro u
  simp [stepDerivative_apply, coordT, coordZ, coordW, v]
  ring

noncomputable def derivativeF (n : ℕ) (w : ℂ) (t : ℝ) : E →L[ℝ] E :=
  pack.toContinuousLinearMap.comp ((stepDerivative n w t).comp unpack.toContinuousLinearMap)

theorem derivativeF_apply (n : ℕ) (w : ℂ) (t : ℝ) (v : P) :
    derivativeF n w t (pack v) = pack (stepDerivative n w t v) := by
  simp [derivativeF, pack]

theorem fderiv_F (n : ℕ) (w : ℂ) (t : ℝ) :
    fderiv ℝ (F^[n]) (pack (w, t, 0)) = derivativeF n w t := by
  rw [F_iterate]
  apply HasFDerivAt.fderiv
  have h := (step_hasFDerivAt n w t).comp (pack (w, t, 0))
    (unpack.toContinuousLinearMap.hasFDerivAt (x := pack (w, t, 0)))
  exact pack.toContinuousLinearMap.hasFDerivAt.comp _ h

theorem norm_mfderiv_eq (f : E → E) (x : E) :
    ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x‖ = ‖fderiv ℝ f x‖ := by
  have hd := mfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := x)
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [norm_tangentSpace_vectorSpace, norm_tangentSpace_vectorSpace, hd]
    exact (fderiv ℝ f x).le_opNorm v
  · have hm : 0 ≤ ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x‖ :=
      norm_nonneg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x)
    refine (fderiv ℝ f x).opNorm_le_bound hm fun v => ?_
    let v' : TangentSpace 𝓘(ℝ, E) x := v
    calc
      ‖fderiv ℝ f x v‖ = ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x) v'‖ := by
        rw [norm_tangentSpace_vectorSpace, hd]
        rfl
      _ ≤ _ := by
        simpa only [norm_tangentSpace_vectorSpace (v := v')] using
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x).le_opNorm v'

theorem angularRate_norm (n : ℕ) (t : ℝ) :
    ‖angularRate n t‖ = n * ‖deriv rot t‖ := by
  simp [angularRate, norm_pow, rot_norm]

theorem derivative_bounds (n : ℕ) (w : ℂ) (t : ℝ) :
    max 1 (Real.exp (height n (w, t, 0))) ≤ ‖derivativeF n w t‖ ∧
    ‖derivativeF n w t‖ ≤ 2 + n * ‖deriv rot t‖ * ‖w‖ + Real.exp (height n (w, t, 0)) := by
  constructor
  · have h1 := (derivativeF n w t).le_opNorm (pack (1, 0, 0))
    have h2 := (derivativeF n w t).le_opNorm (pack (0, 0, 1))
    rw [derivativeF_apply, stepDerivative_apply] at h1 h2
    apply max_le
    · have h := (norm_fst_pack (rot t ^ n * 1 + (angularRate n t * w) * (↑(0 : ℝ) : ℂ),
          0, Real.exp (height n (w, t, 0)) * 0)).trans h1
      simpa [norm_pow, rot_norm, norm_pack_first] using h
    · have h := (norm_last_pack (rot t ^ n * 0 + (angularRate n t * w) * (↑(0 : ℝ) : ℂ),
          0, Real.exp (height n (w, t, 0)) * 1)).trans h2
      simpa [norm_pack_last, Real.norm_of_nonneg (Real.exp_pos _).le] using h
  · apply (derivativeF n w t).opNorm_le_bound (by positivity)
    intro u
    obtain ⟨v, rfl⟩ := pack.surjective u
    rw [derivativeF_apply, stepDerivative_apply]
    refine (norm_pack_le _).trans ?_
    have hW := norm_fst_pack v
    have hT := norm_mid_pack v
    have hZ := norm_last_pack v
    have hrate : 0 ≤ (n : ℝ) * ‖deriv rot t‖ * ‖w‖ := by positivity
    have hExp : 0 ≤ Real.exp (height n (w, t, 0)) := by positivity
    have hmul := norm_add_le (rot t ^ n * v.1) ((angularRate n t * w) * (v.2.1 : ℂ))
    simp only [norm_mul, norm_pow, rot_norm, one_pow, one_mul, angularRate_norm,
      Complex.norm_real] at hmul
    rw [norm_mul, Real.norm_of_nonneg hExp]
    calc
      _ ≤ (‖v.1‖ + (n * ‖deriv rot t‖ * ‖w‖) * ‖v.2.1‖) + ‖v.2.1‖ +
          Real.exp (height n (w, t, 0)) * ‖v.2.2‖ :=
        add_le_add (add_le_add hmul le_rfl) le_rfl
      _ ≤ (‖pack v‖ + (n * ‖deriv rot t‖ * ‖w‖) * ‖pack v‖) + ‖pack v‖ +
          Real.exp (height n (w, t, 0)) * ‖pack v‖ :=
        add_le_add (add_le_add (add_le_add hW (mul_le_mul_of_nonneg_left hT hrate)) hT)
          (mul_le_mul_of_nonneg_left hZ hExp)
      _ = _ := by ring

theorem height_zero_rotation {t : ℝ} (ht : rot t = 1) (w : ℂ) (n : ℕ) :
    height n (w, t, 0) = n * w.re := by
  simp [height, ht]

theorem height_bound {t : ℝ} (ht : rot t ≠ 1) (w : ℂ) (n : ℕ) :
    height n (w, t, 0) ≤ 2 / ‖rot t - 1‖ * ‖w‖ := by
  have hpos : 0 < ‖rot t - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht)
  have hg : ‖∑ k ∈ Finset.range n, rot t ^ k‖ ≤ 2 / ‖rot t - 1‖ := by
    apply (le_div_iff₀ hpos).mpr
    rw [← norm_mul, geom_sum_mul]
    exact (norm_sub_le _ _).trans_eq (by simp [norm_pow, rot_norm]; norm_num)
  exact (Complex.re_le_norm _).trans (by
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right hg (norm_nonneg _))

theorem tendsto_log_rate {a C : ℝ} (hC : 0 < C) (b : ℕ → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, Real.exp (n * a) ≤ b n ∧
      b n ≤ C * n * Real.exp (n * a)) :
    Tendsto (fun n : ℕ => Real.log (b n) / n) atTop (𝓝 a) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnat
  have hconst : Tendsto (fun n : ℕ => Real.log C / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (hnat.inv_tendsto_atTop.const_mul (Real.log C))
  have hu : Tendsto (fun n : ℕ => a + (Real.log C / (n : ℝ) + Real.log (n : ℝ) / n))
      atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add (hconst.add hlog)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hn hn'
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact (le_div_iff₀ hnpos).mpr (by
      rw [mul_comm a, ← Real.log_exp (n * a)]
      exact Real.log_le_log (Real.exp_pos _) hn.1)
  · filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hn hn'
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlogle := Real.log_le_log ((Real.exp_pos _).trans_le hn.1) hn.2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hC.ne' hnpos.ne',
      Real.log_exp] at hlogle
    apply (div_le_iff₀ hnpos).mpr
    calc
      _ ≤ Real.log C + Real.log (n : ℝ) + n * a := hlogle
      _ = _ := by field_simp; ring


theorem poly_exp_bound {n c B T e : ℝ} (hn : 1 ≤ n) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hT : 1 ≤ T) (he : e ≤ B * T) :
    2 + n * c + e ≤ (2 + c + B) * n * T := by
  have hn0 : 0 ≤ n := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hp : 0 ≤ 2 + n * c := by positivity
  calc
    _ ≤ 2 + n * c + B * T := add_le_add le_rfl he
    _ ≤ (2 + n * c) * T + B * T :=
      add_le_add (le_mul_of_one_le_right hp hT) le_rfl
    _ = (2 + n * c + B) * T := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hT0
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) hB]

noncomputable def limitRate (t : ℝ) (w : ℂ) : ℝ := by
  classical
  exact if rot t = 1 then max 0 w.re else 0

theorem growth_limit (t : ℝ) (w : ℂ) :
    Tendsto (growth (E := E) F (pack (w, t, 0))) atTop (𝓝 (limitRate t w)) := by
  classical
  have heq : growth (E := E) F (pack (w, t, 0)) =
      fun n => Real.log ‖derivativeF n w t‖ / n := by
    funext n
    simp only [growth, norm_mfderiv_eq, fderiv_F]
  rw [heq]
  by_cases ht : rot t = 1
  · rw [limitRate, if_pos ht]
    let c := ‖deriv rot t‖ * ‖w‖
    have hc : 0 ≤ c := by positivity
    apply tendsto_log_rate (C := 2 + c + 1) (by positivity)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hE : Real.exp (height n (w, t, 0)) ≤ Real.exp (n * max 0 w.re) := by
      rw [height_zero_rotation ht]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    have hT : 1 ≤ Real.exp ((n : ℝ) * max 0 w.re) := Real.one_le_exp_iff.mpr (by positivity)
    have hL : Real.exp ((n : ℝ) * max 0 w.re) ≤ max 1 (Real.exp (height n (w, t, 0))) := by
      by_cases hw : 0 ≤ w.re
      · rw [max_eq_right hw, height_zero_rotation ht]
        exact le_max_right _ _
      · rw [max_eq_left (le_of_not_ge hw), mul_zero, Real.exp_zero]
        exact le_max_left _ _
    refine ⟨hL.trans (derivative_bounds n w t).1, (derivative_bounds n w t).2.trans ?_⟩
    simpa only [c, mul_assoc] using
      poly_exp_bound hn1 hc (zero_le_one : (0 : ℝ) ≤ 1) hT (by simpa using hE)
  · rw [limitRate, if_neg ht]
    let c := ‖deriv rot t‖ * ‖w‖
    let B := Real.exp (2 / ‖rot t - 1‖ * ‖w‖)
    have hc : 0 ≤ c := by positivity
    have hB : 0 ≤ B := by positivity
    apply tendsto_log_rate (C := 2 + c + B) (by positivity)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [mul_zero, Real.exp_zero]
    refine ⟨(le_max_left _ _).trans (derivative_bounds n w t).1, (derivative_bounds n w t).2.trans ?_⟩
    have hE : Real.exp (height n (w, t, 0)) ≤ B := Real.exp_le_exp.mpr (height_bound ht w n)
    simpa only [c, mul_assoc, mul_one] using
      poly_exp_bound hn1 hc hB (le_refl (1 : ℝ)) (by simpa using hE)

noncomputable local instance : MeasurableSpace Circle := borel Circle

local instance : BorelSpace Circle := ⟨rfl⟩

noncomputable def circleLaw : Measure Circle := haarMeasure (⊤ : PositiveCompacts Circle)

instance : IsProbabilityMeasure circleLaw := ⟨by
  simpa [circleLaw] using (haarMeasure_self (K₀ := (⊤ : PositiveCompacts Circle)))⟩

instance : IsHaarMeasure circleLaw := inferInstanceAs (IsHaarMeasure (haarMeasure _))

noncomputable def embed (t : ℝ) (w : Circle) : E := pack ((w : ℂ), t, 0)

theorem embed_cont (t : ℝ) : Continuous (embed t) :=
  pack.continuous.comp (continuous_subtype_val.prodMk continuous_const)

theorem embed_cont_param (w : Circle) : Continuous fun t : ℝ => embed t w :=
  pack.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))

theorem embed_closed (t : ℝ) : Topology.IsClosedEmbedding (embed t) := by
  apply (embed_cont t).isClosedEmbedding
  intro a b h
  exact Subtype.ext (congrArg Prod.fst (pack.injective h))

noncomputable def invariantLaw (t : ℝ) : ProbabilityMeasure E :=
  ProbabilityMeasure.map (⟨circleLaw, inferInstance⟩ : ProbabilityMeasure Circle)
    (embed_cont t).measurable.aemeasurable

theorem preserves (t : ℝ) :
    MeasurePreserving F (invariantLaw t : Measure E) (invariantLaw t : Measure E) := by
  refine ⟨F_smooth.continuous.measurable, ?_⟩
  have hcomp : (F : E → E) ∘ embed t = embed t ∘ fun w : Circle => Circle.exp t * w := by
    ext w
    change pack (skew (unpack (pack ((w : ℂ), t, 0)))) =
      pack (((Circle.exp t * w : Circle) : ℂ), t, 0)
    simp [skew, pack, rot, Circle.coe_exp, Circle.coe_mul]
  have hrot : Measurable (fun w : Circle => Circle.exp t * w) :=
    (show Continuous (fun w : Circle => Circle.exp t * w) from continuous_const.mul continuous_id).measurable
  change (circleLaw.map (embed t)).map F = circleLaw.map (embed t)
  rw [Measure.map_map F_smooth.continuous.measurable (embed_cont t).measurable, hcomp,
    ← Measure.map_map (embed_cont t).measurable hrot,
    (measurePreserving_mul_left circleLaw (Circle.exp t)).map_eq]

theorem topExponent_embed (t : ℝ) (w : Circle) :
    topExponent (E := E) F (embed t w) = limitRate t (w : ℂ) :=
  (growth_limit t w).limsup_eq

theorem limitRate_cont (t : ℝ) : Continuous (fun w : Circle => limitRate t (w : ℂ)) := by
  classical
  by_cases h : rot t = 1
  · simpa only [limitRate, if_pos h] using
      (continuous_const.max (Complex.continuous_re.comp continuous_subtype_val) :
        Continuous (fun w : Circle => max 0 (w : ℂ).re))
  · simp only [limitRate, if_neg h]
    exact continuous_const

theorem limitRate_integrable (t : ℝ) :
    Integrable (fun w : Circle => limitRate t (w : ℂ)) circleLaw :=
  (limitRate_cont t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem admissible (t : ℝ) : Admissible (E := E) F (invariantLaw t) := by
  refine ⟨preserves t, ?_, ?_⟩
  · change Integrable (topExponent (E := E) F) (circleLaw.map (embed t))
    rw [(embed_closed t).measurableEmbedding.integrable_map_iff]
    exact (limitRate_integrable t).congr (Eventually.of_forall fun w => (topExponent_embed t w).symm)
  · change ∀ᵐ x ∂circleLaw.map (embed t),
      Tendsto (growth (E := E) F x) atTop (𝓝 (topExponent (E := E) F x))
    filter_upwards [ae_map_mem_range (embed t) (embed_closed t).isClosed_range.measurableSet circleLaw]
      with x hx
    obtain ⟨w, rfl⟩ := hx
    rw [topExponent_embed]
    exact growth_limit t w

theorem integral_rate (t : ℝ) :
    ∫ x, topExponent (E := E) F x ∂(invariantLaw t : Measure E) =
      ∫ w, limitRate t (w : ℂ) ∂circleLaw := by
  change ∫ x, topExponent (E := E) F x ∂circleLaw.map (embed t) = _
  rw [(embed_closed t).measurableEmbedding.integral_map]
  exact integral_congr_ae (Eventually.of_forall (topExponent_embed t))

noncomputable def τ (n : ℕ) : ℝ := Real.pi / ((n : ℝ) + 1)

theorem τ_limit : Tendsto τ atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ => _ / ((n : ℝ) + 1)) atTop (𝓝 0)
  simp_rw [div_eq_mul_inv]
  simpa using h.inv_tendsto_atTop.const_mul Real.pi

theorem rot_τ_ne_one (n : ℕ) : rot (τ n) ≠ 1 := by
  have h1 : 0 < τ n := by unfold τ; positivity
  have h2 : τ n ≤ Real.pi := by
    unfold τ
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    exact le_mul_of_one_le_right Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  intro h
  have hEq : Circle.exp (τ n) = Circle.exp 0 := by
    apply Subtype.ext
    change rot (τ n) = rot 0
    rwa [rot_zero]
  have hInj : Set.InjOn Circle.exp (Icc 0 Real.pi) := Circle.exp_injOn_of_forall_sub_mem_Ioo
    fun x hx y hy => ⟨by linarith [hx.1, hy.2, Real.pi_pos],
      by linarith [hx.2, hy.1, Real.pi_pos]⟩
  exact h1.ne' (hInj ⟨h1.le, h2⟩ ⟨le_rfl, Real.pi_pos.le⟩ hEq)

theorem weak_limit :
    Tendsto (fun n : ℕ => invariantLaw (τ n)) atTop (𝓝 (invariantLaw 0)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  change Tendsto (fun n : ℕ => ∫ x, g x ∂circleLaw.map (embed (τ n)))
    atTop (𝓝 (∫ x, g x ∂circleLaw.map (embed 0)))
  simp_rw [(embed_closed _).measurableEmbedding.integral_map]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
  · intro n
    exact (g.continuous.comp (embed_cont (τ n))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun w => g.norm_coe_le_norm _
  · exact Eventually.of_forall fun w =>
      (g.continuous.comp (embed_cont_param w)).continuousAt.tendsto.comp τ_limit

theorem zero_rate (n : ℕ) : ∫ x, topExponent (E := E) F x ∂(invariantLaw (τ n) : Measure E) = 0 := by
  rw [integral_rate]
  classical
  simp [limitRate, rot_τ_ne_one]

theorem positive_rate : 0 < ∫ x, topExponent (E := E) F x ∂(invariantLaw 0 : Measure E) := by
  rw [integral_rate]
  apply integral_pos_of_integrable_nonneg_nonzero (x := (1 : Circle))
    (limitRate_cont 0) (limitRate_integrable 0)
  · intro w
    simp [limitRate, rot_zero]
  · simp [limitRate, rot_zero]

end OMA.X_mo_361027

open OMA.X_mo_361027

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361027.main) := by
  intro h
  have hc := h E E F F_smooth.contMDiff F_symm_smooth.contMDiff
  let μ (t : ℝ) : {μ : ProbabilityMeasure E // Admissible (E := E) F μ} :=
    ⟨invariantLaw t, admissible t⟩
  have hμ : Tendsto (fun n : ℕ => μ (τ n)) atTop (𝓝 (μ 0)) :=
    tendsto_subtype_rng.mpr weak_limit
  have hlim := hc.continuousAt.tendsto.comp hμ
  have hzero : Tendsto (fun n : ℕ => ∫ x, topExponent (E := E) F x ∂(invariantLaw (τ n) : Measure E))
      atTop (𝓝 0) := by
    simpa only [zero_rate] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))
  exact positive_rate.ne' (tendsto_nhds_unique hlim hzero)
