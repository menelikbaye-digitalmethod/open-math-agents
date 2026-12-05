import OMAStatements.S_mo_132087

open OMA.S_mo_132087 MeasureTheory
open scoped Topology

namespace OMA_mo_132087_Proof

private noncomputable def bump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩

private lemma bump_contDiff : ContDiff ℝ (⊤ : ℕ∞) (bump : ℝ → ℝ) :=
  bump.contDiff

private lemma bump_tsupport_subset : tsupport (bump : ℝ → ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := by
  rw [bump.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq] at hx
  have h1 : |x - 1 / 2| ≤ 1 / 3 := hx
  rw [abs_le] at h1
  exact ⟨by linarith, by linarith⟩

private lemma bump_eq_one_on_Ioo :
    ∀ x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3), (bump : ℝ → ℝ) x = 1 := by
  intro x hx
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |x - 1 / 2| ≤ 1 / 6
  rw [abs_le]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma bump_eventuallyEq_one {x : ℝ} (hx : x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    (bump : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact bump_eq_one_on_Ioo y hy

private lemma exists_bound_deriv_bump :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1, |deriv (bump : ℝ → ℝ) x| ≤ M := by
  have hcont : Continuous (deriv (bump : ℝ → ℝ)) :=
    bump_contDiff.continuous_deriv (by simp)
  rcases isCompact_Icc.exists_bound_of_continuousOn
      (hcont.continuousOn (s := Set.Icc (0 : ℝ) 1)) with ⟨M, hM⟩
  refine ⟨max M 0, le_max_right M 0, fun x hx => ?_⟩
  have hxm := hM x (Set.Ioo_subset_Icc_self hx)
  rw [Real.norm_eq_abs] at hxm
  exact le_trans hxm (le_max_left M 0)

private lemma l2Sq_le_of_pointwise_le {g : ℝ → ℝ} (hg : Continuous g) {K : ℝ}
    (hK : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (g x) ^ 2 ≤ K) :
    l2Sq g ≤ K := by
  have hint_g : IntegrableOn (fun x => (g x) ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    (hg.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint_K : IntegrableOn (fun _ : ℝ => K) (Set.Ioo (0 : ℝ) 1) :=
    continuous_const.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hle : ∫ x in Set.Ioo (0 : ℝ) 1, (g x) ^ 2 ≤
      ∫ _x in Set.Ioo (0 : ℝ) 1, K :=
    setIntegral_mono_on hint_g hint_K measurableSet_Ioo hK
  rw [setIntegral_const, Measure.real, Real.volume_Ioo] at hle
  simpa [l2Sq] using hle

private lemma hasDerivAt_sin_mul (k x : ℝ) :
    HasDerivAt (fun y => Real.sin (k * y)) (k * Real.cos (k * x)) x := by
  have h1 : HasDerivAt (fun y => k * y) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have h2 := h1.sin
  simpa [mul_comm] using h2

private lemma hasDerivAt_cos_mul (k x : ℝ) :
    HasDerivAt (fun y => Real.cos (k * y)) (-(k * Real.sin (k * x))) x := by
  have h1 : HasDerivAt (fun y => k * y) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have h2 := h1.cos
  simpa [mul_comm, neg_mul] using h2

private lemma iteratedDeriv_two_a_sin (a k x : ℝ) :
    iteratedDeriv 2 (fun y => a * Real.sin (k * y)) x = -(a * k ^ 2 * Real.sin (k * x)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun y => a * Real.sin (k * y)) = fun y => a * (k * Real.cos (k * y)) := by
    funext y
    exact ((hasDerivAt_sin_mul k y).const_mul a).deriv
  rw [hd1]
  have hd2 : HasDerivAt (fun y => a * (k * Real.cos (k * y)))
      (a * (k * (-(k * Real.sin (k * x))))) x :=
    ((hasDerivAt_cos_mul k x).const_mul k).const_mul a
  rw [hd2.deriv]
  ring

private lemma integral_sin_sq_on_third (m : ℕ) (hm : 1 ≤ m) :
    ∫ x in Set.Ioo (1 / 3 : ℝ) (2 / 3),
      (Real.sin (6 * Real.pi * (m : ℝ) * x)) ^ 2 = 1 / 6 := by
  set k : ℝ := 6 * Real.pi * (m : ℝ)
  have hk_pos : 0 < k := by
    dsimp [k]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hpi := Real.pi_pos
    positivity
  have hk_ne : k ≠ 0 := ne_of_gt hk_pos
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)]
  let F : ℝ → ℝ := fun x => x / 2 - Real.sin (2 * k * x) / (4 * k)
  have hderiv : ∀ x ∈ Set.uIcc (1 / 3 : ℝ) (2 / 3),
      HasDerivAt F ((Real.sin (k * x)) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun y => y / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun y => Real.sin (2 * k * y) / (4 * k))
        ((2 * k * Real.cos (2 * k * x)) / (4 * k)) x :=
      (hasDerivAt_sin_mul (2 * k) x).div_const (4 * k)
    have hsub := h1.sub h2
    have hval : 1 / 2 - 2 * k * Real.cos (2 * k * x) / (4 * k) = (Real.sin (k * x)) ^ 2 := by
      have hcos2 : Real.cos (2 * k * x) = 1 - 2 * (Real.sin (k * x)) ^ 2 := by
        rw [show 2 * k * x = 2 * (k * x) by ring, Real.cos_two_mul]
        have hsc := Real.sin_sq_add_cos_sq (k * x)
        linarith
      rw [hcos2]
      field_simp
      ring
    rwa [hval] at hsub
  have hint : IntervalIntegrable (fun x => (Real.sin (k * x)) ^ 2) volume (1 / 3) (2 / 3) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hhi : 2 * k * (2 / 3 : ℝ) = ((8 * m : ℕ) : ℝ) * Real.pi := by
    dsimp [k]; push_cast; ring
  have hlo : 2 * k * (1 / 3 : ℝ) = ((4 * m : ℕ) : ℝ) * Real.pi := by
    dsimp [k]; push_cast; ring
  rw [hhi, hlo, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
  norm_num

private lemma iteratedDeriv_two_add {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : ℝ) :
    iteratedDeriv 2 (fun y => f y + g y) x = iteratedDeriv 2 f x + iteratedDeriv 2 g x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun y => f y + g y) = fun y => deriv f y + deriv g y := by
    funext y
    exact deriv_add (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)
  rw [hd1]
  have h1lt : (1 : WithTop ℕ∞) < (⊤ : ℕ∞) := by
    exact_mod_cast (ENat.natCast_lt_top 1)
  have hdf : Differentiable ℝ (deriv f) := by
    rw [← iteratedDeriv_one]
    exact hf.differentiable_iteratedDeriv 1 h1lt
  have hdg : Differentiable ℝ (deriv g) := by
    rw [← iteratedDeriv_one]
    exact hg.differentiable_iteratedDeriv 1 h1lt
  exact deriv_add (hdf x) (hdg x)

private lemma exists_perturbation (W : ℝ → ℝ) (hW : IsSmoothCompactSupport W)
    (ε : ℝ) (hε : 0 < ε) (B : ℝ) :
    ∃ f : ℝ → ℝ,
      IsSmoothCompactSupport f ∧
      h1Sq (fun x => f x - W x) ≤ ε ^ 2 ∧
      B < l2Sq (iteratedDeriv 2 f) := by
  rcases exists_bound_deriv_bump with ⟨M, hM0, hM⟩
  set C : ℝ := M + 2
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have hC_ge : 2 ≤ C := by dsimp [C]; linarith
  have h2le : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hW2_cont : Continuous (iteratedDeriv 2 W) :=
    hW.1.continuous_iteratedDeriv 2 h2le
  set I_W : ℝ := ∫ x in Set.Ioo (1 / 3 : ℝ) (2 / 3), (iteratedDeriv 2 W x) ^ 2
  set coeff : ℝ := (ε ^ 2 / (12 * C ^ 2)) * (6 * Real.pi) ^ 2
  have hcoeff_pos : 0 < coeff := by
    dsimp [coeff]
    have hpi := Real.pi_pos
    positivity
  rcases exists_nat_gt ((max B 0 + I_W + 1) / coeff) with ⟨m0, hm0⟩
  set m : ℕ := max m0 1
  have hm1 : 1 ≤ m := le_max_right m0 1
  have hm_gt : (max B 0 + I_W + 1) / coeff < (m : ℝ) :=
    lt_of_lt_of_le hm0 (by exact_mod_cast le_max_left m0 1)
  set k : ℝ := 6 * Real.pi * (m : ℝ)
  have hk_ge_one : 1 ≤ k := by
    dsimp [k]
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hk_pos : 0 < k := by linarith
  set a : ℝ := ε / (C * k)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  let p : ℝ → ℝ := fun x => a * (bump : ℝ → ℝ) x * Real.sin (k * x)
  have hp_smooth : ContDiff ℝ (⊤ : ℕ∞) p := by
    have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.sin (k * x)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    exact (contDiff_const.mul bump_contDiff).mul hsin
  have hp_tsupp : tsupport p ⊆ Set.Ioo (0 : ℝ) 1 := by
    refine Set.Subset.trans ?_ bump_tsupport_subset
    apply closure_mono
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro hb0
    apply hx
    dsimp [p]
    rw [hb0, mul_zero, zero_mul]
  let f : ℝ → ℝ := fun x => W x + p x
  refine ⟨f, ?_, ?_, ?_⟩
  · refine ⟨hW.1.add hp_smooth, ?_⟩
    exact Set.Subset.trans (tsupport_add (f := W) (g := p)) (Set.union_subset hW.2 hp_tsupp)
  · have hsub : (fun x => f x - W x) = p := by
      funext x; dsimp [f]; ring
    rw [hsub, h1Sq]
    have hp_l2 : l2Sq p ≤ a ^ 2 := by
      refine l2Sq_le_of_pointwise_le hp_smooth.continuous fun x _ => ?_
      have hbp : |(bump : ℝ → ℝ) x| ≤ 1 := by
        rw [abs_of_nonneg bump.nonneg]
        exact bump.le_one
      have hsn : |Real.sin (k * x)| ≤ 1 := Real.abs_sin_le_one _
      have habs : |p x| ≤ a := by
        dsimp [p]
        rw [abs_mul, abs_mul, abs_of_pos ha_pos]
        have h1 : |(bump : ℝ → ℝ) x| * |Real.sin (k * x)| ≤ 1 := by
          nlinarith [abs_nonneg ((bump : ℝ → ℝ) x), abs_nonneg (Real.sin (k * x))]
        nlinarith
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hdp_eq : ∀ x : ℝ,
        deriv p x = a * deriv (bump : ℝ → ℝ) x * Real.sin (k * x) +
          a * (bump : ℝ → ℝ) x * (k * Real.cos (k * x)) := by
      intro x
      have hb_d : HasDerivAt (bump : ℝ → ℝ) (deriv (bump : ℝ → ℝ) x) x :=
        (bump_contDiff.differentiable (by simp) x).hasDerivAt
      have h1 : HasDerivAt (fun y => a * (bump : ℝ → ℝ) y)
          (a * deriv (bump : ℝ → ℝ) x) x := hb_d.const_mul a
      have h2 := hasDerivAt_sin_mul k x
      exact (h1.mul h2).deriv
    have hdp_l2 : l2Sq (deriv p) ≤ (a * (M + 1) * k) ^ 2 := by
      refine l2Sq_le_of_pointwise_le (hp_smooth.continuous_deriv (by simp)) fun x hx => ?_
      rw [hdp_eq x]
      have hbp : |(bump : ℝ → ℝ) x| ≤ 1 := by
        rw [abs_of_nonneg bump.nonneg]
        exact bump.le_one
      have hdb : |deriv (bump : ℝ → ℝ) x| ≤ M := hM x hx
      have hsn : |Real.sin (k * x)| ≤ 1 := Real.abs_sin_le_one _
      have hcs : |Real.cos (k * x)| ≤ 1 := Real.abs_cos_le_one _
      have habs : |a * deriv (bump : ℝ → ℝ) x * Real.sin (k * x) +
          a * (bump : ℝ → ℝ) x * (k * Real.cos (k * x))| ≤ a * (M + 1) * k := by
        calc |a * deriv (bump : ℝ → ℝ) x * Real.sin (k * x) +
              a * (bump : ℝ → ℝ) x * (k * Real.cos (k * x))|
            ≤ |a * deriv (bump : ℝ → ℝ) x * Real.sin (k * x)| +
              |a * (bump : ℝ → ℝ) x * (k * Real.cos (k * x))| := abs_add_le _ _
          _ = a * |deriv (bump : ℝ → ℝ) x| * |Real.sin (k * x)| +
              a * |(bump : ℝ → ℝ) x| * (k * |Real.cos (k * x)|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_pos hk_pos]
          _ ≤ a * M * 1 + a * 1 * (k * 1) := by
              have t1 : a * |deriv (bump : ℝ → ℝ) x| * |Real.sin (k * x)| ≤ a * M * 1 := by
                have h1 : |deriv (bump : ℝ → ℝ) x| * |Real.sin (k * x)| ≤ M * 1 :=
                  mul_le_mul hdb hsn (abs_nonneg _) hM0
                nlinarith
              have t2 : a * |(bump : ℝ → ℝ) x| * (k * |Real.cos (k * x)|) ≤ a * 1 * (k * 1) := by
                have h2 : |(bump : ℝ → ℝ) x| * (k * |Real.cos (k * x)|) ≤ 1 * (k * 1) :=
                  mul_le_mul hbp (mul_le_mul_of_nonneg_left hcs hk_pos.le) (by positivity) zero_le_one
                nlinarith
              linarith
          _ = a * M + a * k := by ring
          _ ≤ a * M * k + a * k := by nlinarith [mul_nonneg ha_pos.le hM0]
          _ = a * (M + 1) * k := by ring
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum_le : a ^ 2 + (a * (M + 1) * k) ^ 2 ≤ (a * C * k) ^ 2 := by
      have hk2 : 1 ≤ k ^ 2 := by nlinarith
      have hC2 : 1 + (M + 1) ^ 2 ≤ C ^ 2 := by dsimp [C]; nlinarith
      calc a ^ 2 + (a * (M + 1) * k) ^ 2
          ≤ a ^ 2 * k ^ 2 + (a * (M + 1) * k) ^ 2 := by nlinarith [sq_nonneg a]
        _ = a ^ 2 * (1 + (M + 1) ^ 2) * k ^ 2 := by ring
        _ ≤ a ^ 2 * C ^ 2 * k ^ 2 := by
            have : 0 ≤ a ^ 2 * k ^ 2 := by positivity
            nlinarith
        _ = (a * C * k) ^ 2 := by ring
    have haCk : a * C * k = ε := by
      dsimp [a]
      field_simp
    calc l2Sq p + l2Sq (deriv p)
        ≤ a ^ 2 + (a * (M + 1) * k) ^ 2 := add_le_add hp_l2 hdp_l2
      _ ≤ (a * C * k) ^ 2 := hsum_le
      _ = ε ^ 2 := by rw [haCk]
  · have hf2_cont : Continuous (iteratedDeriv 2 f) :=
      (hW.1.add hp_smooth).continuous_iteratedDeriv 2 h2le
    have hsub_set : Set.Ioo (1 / 3 : ℝ) (2 / 3) ⊆ Set.Ioo (0 : ℝ) 1 := by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hmono : ∫ x in Set.Ioo (1 / 3 : ℝ) (2 / 3), (iteratedDeriv 2 f x) ^ 2 ≤
        l2Sq (iteratedDeriv 2 f) := by
      refine setIntegral_mono_set ((hf2_cont.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        (Filter.Eventually.of_forall fun x => sq_nonneg _)
        (Filter.Eventually.of_forall hsub_set)
    have hp2_on : ∀ x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3),
        iteratedDeriv 2 p x = -(a * k ^ 2 * Real.sin (k * x)) := by
      intro x hx
      have hev : p =ᶠ[𝓝 x] fun y => a * Real.sin (k * y) := by
        filter_upwards [bump_eventuallyEq_one hx] with y hy
        dsimp [p]
        rw [hy, mul_one]
      rw [hev.iteratedDeriv_eq 2, iteratedDeriv_two_a_sin]
    have hpw : ∀ x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3),
        (1 / 2 : ℝ) * (a ^ 2 * k ^ 4 * (Real.sin (k * x)) ^ 2) - (iteratedDeriv 2 W x) ^ 2 ≤
          (iteratedDeriv 2 f x) ^ 2 := by
      intro x hx
      have hadd : iteratedDeriv 2 f x = iteratedDeriv 2 W x + iteratedDeriv 2 p x :=
        iteratedDeriv_two_add hW.1 hp_smooth x
      rw [hadd, hp2_on x hx]
      have hsq : (-(a * k ^ 2 * Real.sin (k * x))) ^ 2 = a ^ 2 * k ^ 4 * (Real.sin (k * x)) ^ 2 := by
        ring
      nlinarith [sq_nonneg (2 * iteratedDeriv 2 W x + (-(a * k ^ 2 * Real.sin (k * x))))]
    have hint_sin : IntegrableOn (fun x => (Real.sin (k * x)) ^ 2) (Set.Ioo (1 / 3 : ℝ) (2 / 3)) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hint_W2 : IntegrableOn (fun x => (iteratedDeriv 2 W x) ^ 2) (Set.Ioo (1 / 3 : ℝ) (2 / 3)) :=
      (hW2_cont.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_lhs : IntegrableOn
        (fun x => (1 / 2 : ℝ) * (a ^ 2 * k ^ 4 * (Real.sin (k * x)) ^ 2) - (iteratedDeriv 2 W x) ^ 2)
        (Set.Ioo (1 / 3 : ℝ) (2 / 3)) :=
      ((hint_sin.const_mul (a ^ 2 * k ^ 4)).const_mul (1 / 2 : ℝ)).sub hint_W2
    have hint_rhs : IntegrableOn (fun x => (iteratedDeriv 2 f x) ^ 2) (Set.Ioo (1 / 3 : ℝ) (2 / 3)) :=
      (hf2_cont.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hlow :
        (1 / 2 : ℝ) * (a ^ 2 * k ^ 4 * (1 / 6 : ℝ)) - I_W ≤
          ∫ x in Set.Ioo (1 / 3 : ℝ) (2 / 3), (iteratedDeriv 2 f x) ^ 2 := by
      have h1 := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo hpw
      rw [integral_sub ((hint_sin.const_mul (a ^ 2 * k ^ 4)).const_mul (1 / 2 : ℝ)) hint_W2,
        integral_const_mul, integral_const_mul, integral_sin_sq_on_third m hm1] at h1
      exact h1
    have hval : (1 / 2 : ℝ) * (a ^ 2 * k ^ 4 * (1 / 6 : ℝ)) = coeff * (m : ℝ) ^ 2 := by
      dsimp [a, k, coeff]
      field_simp
      ring
    have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith
    have hcoeff_m : max B 0 + I_W + 1 < coeff * (m : ℝ) := by
      have := (div_lt_iff₀ hcoeff_pos).mp hm_gt
      linarith
    have hcoeff_m2 : max B 0 + I_W + 1 < coeff * (m : ℝ) ^ 2 := by
      nlinarith
    have hB_le : B ≤ max B 0 := le_max_left B 0
    linarith [hmono, hlow, hval, hcoeff_m2, hB_le]

private lemma unbounded_laplacian :
    ∀ (W : ℝ → ℝ), IsSmoothCompactSupport W →
      ∀ (ε : ℕ → ℝ), (∀ n : ℕ, 0 < ε n) →
      ∀ (B : ℕ → ℝ),
        ∃ (Wn : ℕ → ℝ → ℝ), ∀ n : ℕ,
          IsSmoothCompactSupport (Wn n) ∧
          h1Sq (fun x => Wn n x - W x) ≤ (ε n) ^ 2 ∧
          B n < l2Sq (iteratedDeriv 2 (Wn n)) := by
  intro W hW ε hε B
  choose Wn hWn using fun n : ℕ => exists_perturbation W hW (ε n) (hε n) (B n)
  exact ⟨Wn, hWn⟩

private lemma no_uniform_bound :
    ¬ ∃ (Φ : ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ),
      ∀ (W : ℝ → ℝ), IsSmoothCompactSupport W →
        ∀ (ε : ℕ → ℝ), (∀ n : ℕ, 0 < ε n) →
          Filter.Tendsto ε Filter.atTop (nhds 0) →
        ∀ (Wn : ℕ → ℝ → ℝ),
          (∀ n : ℕ, IsSmoothCompactSupport (Wn n)) →
          (∀ n : ℕ, h1Sq (fun x => Wn n x - W x) ≤ (ε n) ^ 2) →
          ∀ n : ℕ, l2Sq (iteratedDeriv 2 (Wn n)) ≤ Φ (h1Sq W) (l2Sq (deriv W)) ε n := by
  rintro ⟨Φ, hΦ⟩
  let W : ℝ → ℝ := fun _ => 0
  have hW : IsSmoothCompactSupport W := by
    refine ⟨contDiff_const, ?_⟩
    simp [W, tsupport]
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rcases unbounded_laplacian W hW ε hε_pos (fun n => Φ (h1Sq W) (l2Sq (deriv W)) ε n) with
    ⟨Wn, hWn⟩
  have hle := hΦ W hW ε hε_pos hε_tend Wn (fun n => (hWn n).1) (fun n => (hWn n).2.1) 0
  have hlt := (hWn 0).2.2
  linarith

end OMA_mo_132087_Proof

theorem OMA.solution : type_of% @OMA.S_mo_132087.main :=
  ⟨OMA_mo_132087_Proof.unbounded_laplacian, OMA_mo_132087_Proof.no_uniform_bound⟩
