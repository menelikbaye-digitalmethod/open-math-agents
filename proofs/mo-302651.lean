import OMAStatements.S_mo_302651

/-!
Proof of MO 302651:
We construct `H = lp (fun _ : ℕ => ℂ) 2` and `A(t) = D + (1/2 + t) • (u ⊗ u)`, where `D` is the
compact self-adjoint diagonal operator `(D v)_n = -2⁻ⁿ v_n` and `u_n = 2⁻ⁿ`. For `t ∈ (0, 1/2)`,
there is a unique positive analytic eigenvalue branch `λ(t)` satisfying
`∑_{n=0}^∞ 4⁻ⁿ / (λ(t) + 2⁻ⁿ) = 1 / (1/2 + t)`, with `λ(t) → 0⁺` as `t → 0⁺`. Any continuous
extension `μ` across `0` must be negative on `(-δ', 0)` (since `A(t)` has no nonnegative
eigenvalues for `t < 0`), hence by the Intermediate Value Theorem must take the value `-2⁻ᴺ` at
some `t_* < 0` with `1/2 + t_* > 0`, which is impossible because no `-2⁻ᴺ` is an eigenvalue of
`A(t)` when `1/2 + t ≠ 0`.
-/

namespace OMA.P_mo_302651

open Filter Topology
open scoped NNReal ENNReal ComplexConjugate

abbrev H : Type := lp (fun _ : ℕ => ℂ) 2

lemma summable_geom_four : Summable (fun n : ℕ => ((4 : ℝ)⁻¹) ^ n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma summable_geom_two : Summable (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma tsum_geom_two : (∑' n : ℕ, ((2 : ℝ)⁻¹) ^ n) = 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma tsum_geom_four : (∑' n : ℕ, ((4 : ℝ)⁻¹) ^ n) = 4 / 3 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma lp_norm_sq_eq (v : H) : ‖v‖ ^ 2 = ∑' n : ℕ, ‖v n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) v
  simpa using h

lemma lp_norm_le_of_pointwise {C : ℝ} (hC : 0 ≤ C) (f g : H)
    (hle : ∀ n : ℕ, ‖f n‖ ≤ C * ‖g n‖) : ‖f‖ ≤ C * ‖g‖ := by
  have hf_sum : Summable (fun n : ℕ => ‖f n‖ ^ 2) := by
    have h := (memℓp_gen_iff (by norm_num)).mp f.2
    simpa using h
  have hg_sum : Summable (fun n : ℕ => C ^ 2 * ‖g n‖ ^ 2) := by
    have h := (memℓp_gen_iff (by norm_num)).mp g.2
    have h' : Summable (fun n : ℕ => ‖g n‖ ^ 2) := by simpa using h
    exact h'.mul_left (C ^ 2)
  have hsq : ‖f‖ ^ 2 ≤ (C * ‖g‖) ^ 2 := by
    rw [lp_norm_sq_eq f, mul_pow, lp_norm_sq_eq g, ← tsum_mul_left]
    refine hf_sum.tsum_le_tsum (fun n => ?_) hg_sum
    have h0 : ‖f n‖ ^ 2 ≤ (C * ‖g n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hle n) 2
    simpa [mul_pow] using h0
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg g))

noncomputable def uFun (n : ℕ) : ℂ := (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ)

lemma memℓp_uFun : Memℓp uFun 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h : (fun n : ℕ => ‖uFun n‖ ^ ((2 : ℝ≥0∞).toReal)) = fun n : ℕ => ((4 : ℝ)⁻¹) ^ n := by
    ext n
    rw [uFun, ENNReal.toReal_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n),
      ← Real.rpow_natCast]
    norm_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h]
  exact summable_geom_four

noncomputable def u : H := ⟨uFun, memℓp_uFun⟩

lemma u_apply (n : ℕ) : u n = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := rfl

noncomputable def P : H →L[ℂ] H := (innerSL ℂ u).smulRight u

lemma P_apply (v : H) : P v = (inner ℂ u v) • u := rfl

lemma isCompactOperator_smulRight (f : H →L[ℂ] ℂ) (w : H) :
    IsCompactOperator (f.smulRight w) := by
  have hcomp : (f.smulRight w : H → H) = (((1 : ℂ →L[ℂ] ℂ).smulRight w).comp f : H → H) := by
    ext v n
    simp [ContinuousLinearMap.smulRight_apply]
  rw [hcomp]
  exact (isCompactOperator_of_locallyCompactSpace_rng ((1 : ℂ →L[ℂ] ℂ).smulRight w)).comp_clm f

lemma isCompactOperator_P : IsCompactOperator P :=
  isCompactOperator_smulRight (innerSL ℂ u) u

lemma isSelfAdjoint_P : IsSelfAdjoint P := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change inner ℂ (P x) y = inner ℂ x (P y)
  rw [P_apply, P_apply, inner_smul_left, inner_smul_right, inner_conj_symm x u, mul_comm]

lemma memℓp_of_norm_le {f g : ℕ → ℂ} (hg : Memℓp g 2) (hle : ∀ n, ‖f n‖ ≤ ‖g n‖) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num)] at hg ⊢
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hg
  simpa using pow_le_pow_left₀ (norm_nonneg _) (hle n) 2

lemma memℓp_D_apply (v : H) : Memℓp (fun n : ℕ => (-((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * v n) 2 := by
  refine memℓp_of_norm_le v.2 fun n => ?_
  rw [norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))

noncomputable def DFun (v : H) : H :=
  ⟨fun n : ℕ => (-((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * v n, memℓp_D_apply v⟩

lemma DFun_apply (v : H) (n : ℕ) : DFun v n = (-((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * v n := rfl

noncomputable def D : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := DFun
      map_add' := fun x y => by
        ext n
        simp [DFun_apply, mul_add]
      map_smul' := fun c x => by
        ext n
        simp [DFun_apply]
        ring }
    1
    (fun v => by
      change ‖DFun v‖ ≤ 1 * ‖v‖
      refine lp_norm_le_of_pointwise zero_le_one (DFun v) v fun n => ?_
      rw [one_mul, DFun_apply, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))

lemma D_apply (v : H) (n : ℕ) : D v n = (-((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * v n := rfl

lemma isSelfAdjoint_D : IsSelfAdjoint D := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change inner ℂ (D x) y = inner ℂ x (D y)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [D_apply, D_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul, map_neg,
    Complex.conj_ofReal]
  ring

noncomputable def DTrunc (N : ℕ) : H →L[ℂ] H :=
  ∑ n ∈ Finset.range N,
    (-((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) •
      ((innerSL ℂ (lp.single 2 n (1 : ℂ))).smulRight (lp.single 2 n (1 : ℂ)))

lemma DTrunc_apply (N : ℕ) (v : H) (m : ℕ) :
    DTrunc N v m = if m < N then (-((2 : ℝ)⁻¹ ^ m : ℝ) : ℂ) * v m else 0 := by
  have hterm : ∀ n : ℕ,
      (((-((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) •
        ((innerSL ℂ (lp.single 2 n (1 : ℂ))).smulRight (lp.single 2 n (1 : ℂ))) : H →L[ℂ] H) v) m =
      if m = n then (-((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * v n else 0 := by
    intro n
    rw [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      lp.inner_single_left, lp.coeFn_smul, lp.coeFn_smul, lp.coeFn_single,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Pi.single_apply]
    have h1 : inner ℂ (1 : ℂ) (v n) = v n := by simp [RCLike.inner_apply]
    rw [h1]
    by_cases hmn : m = n
    · rw [if_pos hmn, if_pos hmn, mul_one]
    · rw [if_neg hmn, if_neg hmn, mul_zero, mul_zero]
  rw [DTrunc, FunLike.coe_sum, Finset.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  trans ∑ n ∈ Finset.range N, if m = n then (-((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * v n else 0
  · exact Finset.sum_congr rfl fun n _ => hterm n
  · by_cases hm : m < N
    · rw [if_pos hm, Finset.sum_eq_single m]
      · simp
      · intro n _ hnm; simp [Ne.symm hnm]
      · intro hm_mem; exact absurd (Finset.mem_range.mpr hm) hm_mem
    · rw [if_neg hm]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hmn : m ≠ n := fun h => hm (h ▸ Finset.mem_range.mp hn)
      simp [hmn]

lemma isCompactOperator_DTrunc (N : ℕ) : IsCompactOperator (DTrunc N) := by
  classical
  induction N with
  | zero =>
    simpa [DTrunc] using (isCompactOperator_zero : IsCompactOperator (0 : H → H))
  | succ N ih =>
    have hsplit : DTrunc (N + 1) = DTrunc N +
        (-((2 : ℝ)⁻¹ ^ N : ℝ) : ℂ) •
          ((innerSL ℂ (lp.single 2 N (1 : ℂ))).smulRight (lp.single 2 N (1 : ℂ))) := by
      simp only [DTrunc, Finset.sum_range_succ]
    rw [hsplit]
    exact ih.add ((isCompactOperator_smulRight _ _).smul _)

lemma isCompactOperator_D : IsCompactOperator D := by
  have hnorm : ∀ N : ℕ, ‖D - DTrunc N‖ ≤ (2 : ℝ)⁻¹ ^ N := by
    intro N
    refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (by norm_num) N) fun v => ?_
    refine lp_norm_le_of_pointwise (pow_nonneg (by norm_num) N) ((D - DTrunc N) v) v fun m => ?_
    rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, D_apply, DTrunc_apply]
    by_cases hm : m < N
    · simp [hm]
    · simp only [hm, ↓reduceIte, sub_zero, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) m)]
      have hm_ge : N ≤ m := Nat.le_of_not_lt hm
      have hpow : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_ge
      exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
  have htend : Tendsto DTrunc atTop (𝓝 D) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) h0
    simpa [norm_sub_rev] using hnorm N
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall isCompactOperator_DTrunc)

noncomputable def A (t : ℝ) : H →L[ℂ] H := D + (((1 / 2 + t : ℝ) : ℂ)) • P

lemma analyticAt_A (t : ℝ) : AnalyticAt ℝ A t := by
  have h1 : AnalyticAt ℝ (fun _ : ℝ => D) t := analyticAt_const
  have h2 : AnalyticAt ℝ (fun s : ℝ => ((1 / 2 + s : ℝ) : ℂ)) t :=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.add analyticAt_id)
  have h3 : AnalyticAt ℝ (fun s : ℝ => (((1 / 2 + s : ℝ) : ℂ)) • P) t :=
    h2.smul analyticAt_const
  exact h1.add h3

lemma isCompactOperator_A (t : ℝ) : IsCompactOperator (A t) :=
  isCompactOperator_D.add (isCompactOperator_P.smul _)

lemma isSelfAdjoint_A (t : ℝ) : IsSelfAdjoint (A t) := by
  refine isSelfAdjoint_D.add ?_
  rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, isSelfAdjoint_P.star_eq]

lemma A_apply (t : ℝ) (v : H) (n : ℕ) :
    A t v n = (-((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * v n +
      (((1 / 2 + t : ℝ) : ℂ) * inner ℂ u v) * (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by
  simp only [A, add_apply, smul_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    D_apply, P_apply, u_apply, smul_eq_mul]
  ring

noncomputable def phi (x : ℝ) : ℝ :=
  ∑' n : ℕ, (4 : ℝ)⁻¹ ^ n / (x + (2 : ℝ)⁻¹ ^ n)

lemma phi_term_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ‖(4 : ℝ)⁻¹ ^ n / (x + (2 : ℝ)⁻¹ ^ n)‖ ≤ (2 : ℝ)⁻¹ ^ n := by
  have hden_pos : 0 < x + (2 : ℝ)⁻¹ ^ n := add_pos_of_nonneg_of_pos hx (pow_pos (by norm_num) n)
  have hnonneg : 0 ≤ (4 : ℝ)⁻¹ ^ n / (x + (2 : ℝ)⁻¹ ^ n) :=
    div_nonneg (pow_nonneg (by norm_num) n) hden_pos.le
  rw [Real.norm_of_nonneg hnonneg, div_le_iff₀ hden_pos]
  calc
    (4 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ n := by
      rw [← mul_pow]; norm_num
    _ ≤ (2 : ℝ)⁻¹ ^ n * (x + (2 : ℝ)⁻¹ ^ n) := by
      gcongr
      linarith

lemma summable_phi {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun n : ℕ => (4 : ℝ)⁻¹ ^ n / (x + (2 : ℝ)⁻¹ ^ n)) :=
  Summable.of_norm_bounded summable_geom_two (phi_term_le hx)

lemma phi_zero : phi 0 = 2 := by
  have h : (fun n : ℕ => (4 : ℝ)⁻¹ ^ n / ((0 : ℝ) + (2 : ℝ)⁻¹ ^ n)) = fun n => (2 : ℝ)⁻¹ ^ n := by
    ext n
    rw [zero_add]
    have h4 : (4 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ n := by rw [← mul_pow]; norm_num
    rw [h4, mul_div_cancel_right₀ _ (pow_ne_zero n (by norm_num))]
  simp only [phi, h, tsum_geom_two]

lemma phi_two_lt_one : phi 2 < 1 := by
  have hle : phi 2 ≤ ∑' n : ℕ, (4 : ℝ)⁻¹ ^ n / 2 := by
    refine (summable_phi (by norm_num)).tsum_le_tsum (fun n => ?_) (summable_geom_four.div_const 2)
    have hpos : (0 : ℝ) < 2 := by norm_num
    have hle' : (2 : ℝ) ≤ 2 + (2 : ℝ)⁻¹ ^ n := le_add_of_nonneg_right (pow_nonneg (by norm_num) n)
    exact div_le_div_of_nonneg_left (pow_nonneg (by norm_num) n) hpos hle'
  have hsum : (∑' n : ℕ, (4 : ℝ)⁻¹ ^ n / 2) = 2 / 3 := by
    rw [tsum_div_const, tsum_geom_four]
    norm_num
  linarith

lemma phi_strictAntiOn : StrictAntiOn phi (Set.Ici 0) := by
  intro x hx y hy hxy
  refine (summable_phi hy).tsum_lt_tsum (i := 0) (fun n => ?_) ?_ (summable_phi hx)
  · have hx_pos : 0 < x + (2 : ℝ)⁻¹ ^ n := add_pos_of_nonneg_of_pos hx (pow_pos (by norm_num) n)
    exact div_le_div_of_nonneg_left (pow_nonneg (by norm_num) n) hx_pos (by linarith)
  · have hx_pos : 0 < x + (2 : ℝ)⁻¹ ^ 0 := add_pos_of_nonneg_of_pos hx (by norm_num)
    exact div_lt_div_of_pos_left (by norm_num) hx_pos (by linarith)

lemma phi_continuousOn : ContinuousOn phi (Set.Ici 0) := by
  refine continuousOn_tsum (u := fun n : ℕ => (2 : ℝ)⁻¹ ^ n) (fun n => ?_) summable_geom_two ?_
  · refine ContinuousOn.div continuousOn_const (continuousOn_id.add continuousOn_const) ?_
    intro x hx
    exact (add_pos_of_nonneg_of_pos hx (pow_pos (by norm_num) n)).ne'
  · intro n x hx
    exact phi_term_le hx n

lemma exists_phi_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 2, phi x = (1 / 2 + t)⁻¹ := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have hinv_lt : (1 / 2 + t)⁻¹ < 2 := by
    rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
    linarith
  have hinv_gt : 1 < (1 / 2 + t)⁻¹ := by
    rw [one_lt_inv₀ (by linarith)]
    linarith
  have hcont : ContinuousOn phi (Set.Icc 0 2) :=
    phi_continuousOn.mono (fun x hx => hx.1)
  have hmem : (1 / 2 + t)⁻¹ ∈ Set.Icc (phi 2) (phi 0) := by
    rw [phi_zero]
    exact ⟨le_trans phi_two_lt_one.le hinv_gt.le, hinv_lt.le⟩
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' (by norm_num) hcont hmem
  have hx_ne0 : x ≠ 0 := by
    rintro rfl
    rw [phi_zero] at hx_eq
    linarith
  have hx_ne2 : x ≠ 2 := by
    rintro rfl
    linarith [phi_two_lt_one]
  exact ⟨x, ⟨lt_of_le_of_ne hx_mem.1 hx_ne0.symm, lt_of_le_of_ne hx_mem.2 hx_ne2⟩, hx_eq⟩

noncomputable def lam (t : ℝ) : ℝ :=
  if ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2) then Classical.choose (exists_phi_eq ht) else 0

lemma lam_spec {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    lam t ∈ Set.Ioo (0 : ℝ) 2 ∧ phi (lam t) = (1 / 2 + t)⁻¹ := by
  simp only [lam, dif_pos ht]
  exact Classical.choose_spec (exists_phi_eq ht)

lemma phi_hasFPowerSeriesAt {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ c : ℕ → ℝ, HasFPowerSeriesAt phi (FormalMultilinearSeries.ofScalars ℝ c) x₀ ∧ c 1 < 0 := by
  let c : ℕ → ℝ := fun k => ∑' n : ℕ, (-1 : ℝ) ^ k * (4 : ℝ)⁻¹ ^ n / (x₀ + (2 : ℝ)⁻¹ ^ n) ^ (k + 1)
  refine ⟨c, ?_, ?_⟩
  · let r : ℝ := x₀ / 2
    have hr_pos : 0 < r := half_pos hx₀
    let a : ℕ → ℕ → ℝ := fun n k =>
      (-1 : ℝ) ^ k * (4 : ℝ)⁻¹ ^ n / (x₀ + (2 : ℝ)⁻¹ ^ n) ^ (k + 1)
    have ha_norm : ∀ n k : ℕ, ‖a n k‖ ≤ ((4 : ℝ)⁻¹ ^ n / x₀) * (x₀⁻¹) ^ k := by
      intro n k
      have hden_ge : x₀ ≤ x₀ + (2 : ℝ)⁻¹ ^ n := le_add_of_nonneg_right (pow_nonneg (by norm_num) n)
      have hden_pos : 0 < x₀ + (2 : ℝ)⁻¹ ^ n := lt_of_lt_of_le hx₀ hden_ge
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg (by norm_num) n), abs_of_pos (pow_pos hden_pos (k + 1))]
      calc
        (4 : ℝ)⁻¹ ^ n / (x₀ + (2 : ℝ)⁻¹ ^ n) ^ (k + 1)
          ≤ (4 : ℝ)⁻¹ ^ n / x₀ ^ (k + 1) :=
            div_le_div_of_nonneg_left (pow_nonneg (by norm_num) n) (pow_pos hx₀ (k + 1))
              (pow_le_pow_left₀ hx₀.le hden_ge (k + 1))
        _ = ((4 : ℝ)⁻¹ ^ n / x₀) * (x₀⁻¹) ^ k := by
          rw [pow_succ', ← div_div, div_eq_mul_inv, ← inv_pow]
    have ha_sum_n : ∀ k : ℕ, Summable (fun n : ℕ => a n k) := by
      intro k
      refine Summable.of_norm_bounded (g := fun n : ℕ => ((4 : ℝ)⁻¹ ^ n / x₀) * (x₀⁻¹) ^ k) ?_
        (fun n => ha_norm n k)
      exact ((summable_geom_four.div_const x₀).mul_right _)
    have hck : ∀ k : ℕ, ‖c k‖ ≤ ((4 / 3 : ℝ) / x₀) * (x₀⁻¹) ^ k := by
      intro k
      have hsum_norm : Summable (fun n : ℕ => ‖a n k‖) := (ha_sum_n k).norm
      have hsum_bd : Summable (fun n : ℕ => ((4 : ℝ)⁻¹ ^ n / x₀) * (x₀⁻¹) ^ k) :=
        (summable_geom_four.div_const x₀).mul_right _
      calc
        ‖c k‖ ≤ ∑' n : ℕ, ‖a n k‖ := norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' n : ℕ, ((4 : ℝ)⁻¹ ^ n / x₀) * (x₀⁻¹) ^ k :=
          hsum_norm.tsum_le_tsum (fun n => ha_norm n k) hsum_bd
        _ = ((4 / 3 : ℝ) / x₀) * (x₀⁻¹) ^ k := by
          rw [tsum_mul_right, tsum_div_const, tsum_geom_four]
    have hrad : (ENNReal.ofReal r) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius := by
      refine FormalMultilinearSeries.le_radius_of_bound _ (2 * ((4 / 3 : ℝ) / x₀)) ?_
      intro k
      have hrad_mul : ‖FormalMultilinearSeries.ofScalars ℝ c k‖ * r ^ k ≤
          ((4 / 3 : ℝ) / x₀) * (1 / 2 : ℝ) ^ k := by
        rw [FormalMultilinearSeries.ofScalars_norm_eq_mul]
        have h1 : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ‖ ≤ 1 :=
          le_trans ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (by simp)
        calc
          ‖c k‖ * ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ‖ * r ^ k
            ≤ ‖c k‖ * 1 * r ^ k := by gcongr
          _ = ‖c k‖ * r ^ k := by rw [mul_one]
          _ ≤ ((4 / 3 : ℝ) / x₀) * (x₀⁻¹) ^ k * r ^ k := by gcongr; exact hck k
          _ = ((4 / 3 : ℝ) / x₀) * (x₀⁻¹ * r) ^ k := by rw [mul_assoc, ← mul_pow]
          _ = ((4 / 3 : ℝ) / x₀) * (1 / 2 : ℝ) ^ k := by
            have hxr : x₀⁻¹ * r = 1 / 2 := by simp [r]; field_simp
            rw [hxr]
      have hle_const : ((4 / 3 : ℝ) / x₀) * (1 / 2 : ℝ) ^ k ≤ 2 * ((4 / 3 : ℝ) / x₀) := by
        have hpos1 : 0 ≤ (4 / 3 : ℝ) / x₀ := by positivity
        have hpow1 : (1 / 2 : ℝ) ^ k ≤ 2 :=
          le_trans (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
        nlinarith
      rw [Real.coe_toNNReal r hr_pos.le]
      exact hrad_mul.trans hle_const
    refine ⟨ENNReal.ofReal r, hrad, ENNReal.ofReal_pos.mpr hr_pos, fun {y} hy => ?_⟩
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff hr_pos] at hy
    have hy_lt_x₀ : ‖y‖ < x₀ := lt_trans hy (half_lt_self hx₀)
    have hyx₀_lt1 : ‖y‖ / x₀ < 1 := (div_lt_one hx₀).mpr hy_lt_x₀
    let b : ℕ → ℕ → ℝ := fun n k => a n k * y ^ k
    have hb_norm : ∀ p : ℕ × ℕ, ‖Function.uncurry b p‖ ≤
        ((4 : ℝ)⁻¹ ^ p.1 / x₀) * (‖y‖ / x₀) ^ p.2 := by
      intro ⟨n, k⟩
      calc
        ‖a n k * y ^ k‖ = ‖a n k‖ * ‖y‖ ^ k := by rw [norm_mul, norm_pow]
        _ ≤ (((4 : ℝ)⁻¹ ^ n / x₀) * (x₀⁻¹) ^ k) * ‖y‖ ^ k := by
          gcongr
          exact ha_norm n k
        _ = ((4 : ℝ)⁻¹ ^ n / x₀) * (‖y‖ / x₀) ^ k := by
          rw [mul_assoc, ← mul_pow, mul_comm (x₀⁻¹), ← div_eq_mul_inv]
    have hbd_summ : Summable (fun p : ℕ × ℕ => ((4 : ℝ)⁻¹ ^ p.1 / x₀) * (‖y‖ / x₀) ^ p.2) :=
      Summable.mul_of_nonneg (summable_geom_four.div_const x₀)
        (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hx₀.le) hyx₀_lt1)
        (fun n => div_nonneg (pow_nonneg (by norm_num) n) hx₀.le)
        (fun k => pow_nonneg (div_nonneg (norm_nonneg _) hx₀.le) k)
    have hb_summ : Summable (Function.uncurry b) := Summable.of_norm_bounded hbd_summ hb_norm
    have hb_col : ∀ k : ℕ, Summable (fun n : ℕ => b n k) := fun k =>
      (ha_sum_n k).mul_right (y ^ k)
    have hb_row : ∀ n : ℕ, Summable (b n) := by
      intro n
      have hden_pos : 0 < x₀ + (2 : ℝ)⁻¹ ^ n := add_pos hx₀ (pow_pos (by norm_num) n)
      have hq_lt : ‖-y / (x₀ + (2 : ℝ)⁻¹ ^ n)‖ < 1 := by
        rw [norm_div, norm_neg, Real.norm_of_nonneg hden_pos.le, div_lt_one hden_pos]
        exact lt_of_lt_of_le hy_lt_x₀ (le_add_of_nonneg_right (pow_nonneg (by norm_num) n))
      have hb_eq : (fun k : ℕ => b n k) =
          fun k => ((4 : ℝ)⁻¹ ^ n / (x₀ + (2 : ℝ)⁻¹ ^ n)) * (-y / (x₀ + (2 : ℝ)⁻¹ ^ n)) ^ k := by
        ext k
        simp only [b, a]
        rw [div_pow, pow_succ']
        field_simp [hden_pos.ne']
        rw [neg_pow]
        ring
      change Summable (fun k : ℕ => b n k)
      rw [hb_eq]
      exact (summable_geometric_of_norm_lt_one hq_lt).mul_left _
    have hrow_sum : ∀ n : ℕ, (∑' k : ℕ, b n k) = (4 : ℝ)⁻¹ ^ n / (x₀ + y + (2 : ℝ)⁻¹ ^ n) := by
      intro n
      have hden_pos : 0 < x₀ + (2 : ℝ)⁻¹ ^ n := add_pos hx₀ (pow_pos (by norm_num) n)
      have hq_lt : ‖-y / (x₀ + (2 : ℝ)⁻¹ ^ n)‖ < 1 := by
        rw [norm_div, norm_neg, Real.norm_of_nonneg hden_pos.le, div_lt_one hden_pos]
        exact lt_of_lt_of_le hy_lt_x₀ (le_add_of_nonneg_right (pow_nonneg (by norm_num) n))
      have hb_eq : (fun k : ℕ => b n k) =
          fun k => ((4 : ℝ)⁻¹ ^ n / (x₀ + (2 : ℝ)⁻¹ ^ n)) * (-y / (x₀ + (2 : ℝ)⁻¹ ^ n)) ^ k := by
        ext k
        simp only [b, a]
        rw [div_pow, pow_succ']
        field_simp [hden_pos.ne']
        rw [neg_pow]
        ring
      rw [hb_eq, tsum_mul_left, tsum_geometric_of_norm_lt_one hq_lt]
      have hsum_pos : 0 < x₀ + y + (2 : ℝ)⁻¹ ^ n := by
        have hy_gt : -x₀ < y := (abs_lt.mp hy_lt_x₀).1
        linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) n]
      have h1q : 1 - (-y / (x₀ + (2 : ℝ)⁻¹ ^ n)) = (x₀ + y + (2 : ℝ)⁻¹ ^ n) / (x₀ + (2 : ℝ)⁻¹ ^ n) := by
        field_simp [hden_pos.ne']
        ring
      rw [h1q]
      field_simp [hden_pos.ne', hsum_pos.ne']
    have hcol_sum : ∀ k : ℕ, (∑' n : ℕ, b n k) = c k * y ^ k := by
      intro k
      simp only [b, a, c, tsum_mul_right]
    have hcomm : (∑' k : ℕ, c k * y ^ k) = phi (x₀ + y) := by
      calc
        (∑' k : ℕ, c k * y ^ k) = ∑' k : ℕ, ∑' n : ℕ, b n k := by simp_rw [hcol_sum]
        _ = ∑' n : ℕ, ∑' k : ℕ, b n k := hb_summ.tsum_comm' hb_row hb_col
        _ = ∑' n : ℕ, (4 : ℝ)⁻¹ ^ n / (x₀ + y + (2 : ℝ)⁻¹ ^ n) := by simp_rw [hrow_sum]
        _ = phi (x₀ + y) := rfl
    have hsumm_k : Summable (fun k : ℕ => c k * y ^ k) := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hx₀.le) hyx₀_lt1).mul_left
          ((4 / 3 : ℝ) / x₀)) (fun k => ?_)
      rw [norm_mul, norm_pow]
      calc
        ‖c k‖ * ‖y‖ ^ k ≤ (((4 / 3 : ℝ) / x₀) * (x₀⁻¹) ^ k) * ‖y‖ ^ k := by
          gcongr; exact hck k
        _ = ((4 / 3 : ℝ) / x₀) * (‖y‖ / x₀) ^ k := by
          rw [mul_assoc, ← mul_pow, mul_comm (x₀⁻¹), ← div_eq_mul_inv]
    have hgoal : HasSum (fun k : ℕ => c k * y ^ k) (phi (x₀ + y)) := hcomm ▸ hsumm_k.hasSum
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, add_comm, mul_comm] using hgoal
  · have hpos_term : ∀ n : ℕ, 0 ≤ (4 : ℝ)⁻¹ ^ n / (x₀ + (2 : ℝ)⁻¹ ^ n) ^ 2 := fun n => by positivity
    have hsumm_sq : Summable (fun n : ℕ => (4 : ℝ)⁻¹ ^ n / (x₀ + (2 : ℝ)⁻¹ ^ n) ^ 2) := by
      refine Summable.of_nonneg_of_le hpos_term (fun n => ?_) (summable_geom_four.div_const (x₀ ^ 2))
      have hden_ge : x₀ ≤ x₀ + (2 : ℝ)⁻¹ ^ n := le_add_of_nonneg_right (pow_nonneg (by norm_num) n)
      exact div_le_div_of_nonneg_left (pow_nonneg (by norm_num) n) (pow_pos hx₀ 2)
        (pow_le_pow_left₀ hx₀.le hden_ge 2)
    have hpos_sum : 0 < ∑' n : ℕ, (4 : ℝ)⁻¹ ^ n / (x₀ + (2 : ℝ)⁻¹ ^ n) ^ 2 :=
      hsumm_sq.tsum_pos hpos_term 0 (by positivity)
    have hc1 : c 1 = - ∑' n : ℕ, (4 : ℝ)⁻¹ ^ n / (x₀ + (2 : ℝ)⁻¹ ^ n) ^ 2 := by
      simp only [c, pow_one, neg_one_mul, neg_div, tsum_neg]
    linarith

lemma lam_analyticOnNhd : AnalyticOnNhd ℝ lam (Set.Ioo (0 : ℝ) (1 / 2)) := by
  intro t₀ ht₀
  obtain ⟨hx₀_mem, hphi_lam⟩ := lam_spec ht₀
  let x₀ := lam t₀
  have hx₀ : 0 < x₀ := hx₀_mem.1
  obtain ⟨c, hp, hc1_neg⟩ := phi_hasFPowerSeriesAt hx₀
  have hc1_ne : c 1 ≠ 0 := hc1_neg.ne
  let i : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun s => c 1 * s
      invFun := fun s => (c 1)⁻¹ * s
      left_inv := fun s => by field_simp [hc1_ne]
      right_inv := fun s => by field_simp [hc1_ne]
      map_add' := fun a b => mul_add _ _ _
      map_smul' := fun r a => by simp [mul_left_comm]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hp1 : FormalMultilinearSeries.ofScalars ℝ c 1 =
      (continuousMultilinearCurryFin1 ℝ ℝ ℝ).symm i := by
    ext
    simp [FormalMultilinearSeries.ofScalars, i]
  have hsda : HasStrictFDerivAt phi (i : ℝ →L[ℝ] ℝ) x₀ := by
    have hf := hp.hasStrictFDerivAt
    rw [hp1] at hf
    simpa using hf
  let e := hsda.toOpenPartialHomeomorph phi
  have hx₀_src : x₀ ∈ e.source := hsda.mem_toOpenPartialHomeomorph_source
  have he_p : HasFPowerSeriesAt e (FormalMultilinearSeries.ofScalars ℝ c) x₀ := hp
  have he_symm : AnalyticAt ℝ e.symm (phi x₀) := by
    have hsymm_fp := e.hasFPowerSeriesAt_symm hx₀_src he_p hp1
    change HasFPowerSeriesAt e.symm ((FormalMultilinearSeries.ofScalars ℝ c).leftInv i x₀) (e x₀) at hsymm_fp
    rw [show e x₀ = phi x₀ from rfl] at hsymm_fp
    exact ⟨_, hsymm_fp⟩
  let g : ℝ → ℝ := fun t => (1 / 2 + t)⁻¹
  have hg_eq : g t₀ = phi x₀ := hphi_lam.symm
  have hg_an : AnalyticAt ℝ g t₀ :=
    (analyticAt_const.add analyticAt_id).inv (by change (1 / 2 + t₀ : ℝ) ≠ 0; linarith [ht₀.1])
  have hcomp_an : AnalyticAt ℝ (fun t => e.symm (g t)) t₀ := by
    change AnalyticAt ℝ (e.symm ∘ g) t₀
    exact he_symm.comp_of_eq hg_an hphi_lam.symm
  refine hcomp_an.congr ?_
  have hg_cont : ContinuousAt g t₀ := hg_an.continuousAt
  have hIoo_mem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  have htrg_mem : e.target ∈ 𝓝 (g t₀) := by
    rw [hg_eq]
    exact e.open_target.mem_nhds (e.map_source hx₀_src)
  have hpos_mem : Set.Ioi (0 : ℝ) ∈ 𝓝 (e.symm (g t₀)) := by
    rw [hg_eq]
    change Set.Ioi (0 : ℝ) ∈ 𝓝 (e.symm (e x₀))
    rw [e.left_inv hx₀_src]
    exact isOpen_Ioi.mem_nhds hx₀
  have he_symm_cont : ContinuousAt e.symm (g t₀) := by
    rw [hg_eq]
    exact he_symm.continuousAt
  filter_upwards [hIoo_mem, hg_cont.preimage_mem_nhds htrg_mem,
    (he_symm_cont.comp hg_cont).preimage_mem_nhds hpos_mem] with t ht hgt hpos
  have hphi_eq : phi (e.symm (g t)) = phi (lam t) := by
    have h1 : e (e.symm (g t)) = g t := e.right_inv hgt
    have h2 : e (e.symm (g t)) = phi (e.symm (g t)) := rfl
    rw [← h2, h1, (lam_spec ht).2]
  exact phi_strictAntiOn.injOn
    (show (0 : ℝ) ≤ e.symm (g t) from le_of_lt (Set.mem_Ioi.mp hpos))
    (show (0 : ℝ) ≤ lam t from (lam_spec ht).1.1.le)
    hphi_eq

lemma lam_tendsto_zero : Tendsto lam (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε one_pos
  have hphi_lt : phi ε' < 2 := by
    rw [← phi_zero]
    exact phi_strictAntiOn (by simp) hε'_pos.le hε'_pos
  have hphi_pos : 0 < phi ε' := by
    have h0 : 0 ≤ (4 : ℝ)⁻¹ ^ 0 / (ε' + (2 : ℝ)⁻¹ ^ 0) := by positivity
    exact (summable_phi hε'_pos.le).tsum_pos (fun n => by positivity) 0 (by positivity)
  let δ₀ : ℝ := min (1 / 2) ((phi ε')⁻¹ - 1 / 2)
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min (by norm_num) ?_
    have hhalf : (1 / 2 : ℝ) < (phi ε')⁻¹ := by
      rw [← one_div, lt_div_iff₀ hphi_pos]
      linarith
    linarith
  refine ⟨δ₀, hδ₀_pos, fun {t} ht hdist => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos ht] at hdist
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨ht, lt_of_lt_of_le hdist (min_le_left _ _)⟩
  have ht_lt2 : t < (phi ε')⁻¹ - 1 / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hinv_gt : phi ε' < (1 / 2 + t)⁻¹ := by
    have ht_pos : (0 : ℝ) < t := ht
    rw [← one_div, lt_div_iff₀ (by linarith)]
    have hmul := mul_lt_mul_of_pos_right (show (1 / 2 : ℝ) + t < (phi ε')⁻¹ by linarith) hphi_pos
    rwa [inv_mul_cancel₀ hphi_pos.ne', mul_comm] at hmul
  have hlam_lt : lam t < ε' := by
    by_contra hge
    push Not at hge
    have hphi_le : phi (lam t) ≤ phi ε' :=
      phi_strictAntiOn.antitoneOn hε'_pos.le (lam_spec ht_mem).1.1.le hge
    rw [(lam_spec ht_mem).2] at hphi_le
    linarith
  have hlam_pos : 0 < lam t := (lam_spec ht_mem).1.1
  rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]
  exact lt_of_lt_of_le hlam_lt (min_le_left _ _)

lemma lam_eigenvalue {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    lam t ≠ 0 ∧ ∃ v : H, v ≠ 0 ∧ A t v = (lam t : ℂ) • v := by
  obtain ⟨hlam_mem, hphi_eq⟩ := lam_spec ht
  have hlam_pos : 0 < lam t := hlam_mem.1
  refine ⟨hlam_pos.ne', ?_⟩
  let vFun : ℕ → ℂ := fun n => (((2 : ℝ)⁻¹ ^ n / (lam t + (2 : ℝ)⁻¹ ^ n) : ℝ) : ℂ)
  have hv_mem : Memℓp vFun 2 := by
    have hu_scaled : Memℓp (fun n : ℕ => ((lam t)⁻¹ : ℂ) * uFun n) 2 :=
      memℓp_uFun.const_smul ((lam t)⁻¹ : ℂ)
    refine memℓp_of_norm_le hu_scaled fun n => ?_
    have hpos_v : 0 ≤ (2 : ℝ)⁻¹ ^ n / (lam t + (2 : ℝ)⁻¹ ^ n) := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg hpos_v, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hlam_pos.le, uFun, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (by norm_num) n), inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (pow_nonneg (by norm_num) n) hlam_pos
      (le_add_of_nonneg_right (pow_nonneg (by norm_num) n))
  let v : H := ⟨vFun, hv_mem⟩
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    have h0 : v 0 = (0 : H) 0 := congrArg (fun w : H => w 0) hv0
    simp only [v, vFun, lp.coeFn_zero, Pi.zero_apply, pow_zero, Complex.ofReal_eq_zero,
      div_eq_zero_iff] at h0
    rcases h0 with h | h <;> linarith
  · have hinner : inner ℂ u v = (((1 / 2 + t : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [lp.inner_eq_tsum]
      have hterm : (fun n : ℕ => inner ℂ (u n) (v n)) =
          fun n => (((4 : ℝ)⁻¹ ^ n / (lam t + (2 : ℝ)⁻¹ ^ n) : ℝ) : ℂ) := by
        ext n
        simp only [u_apply, v, vFun, RCLike.inner_apply, Complex.conj_ofReal]
        norm_cast
        rw [div_mul_eq_mul_div, ← mul_pow]
        norm_num
      rw [hterm, ← Complex.ofReal_tsum]
      exact congrArg Complex.ofReal hphi_eq
    ext n
    rw [A_apply, hinner, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have h12t : (1 / 2 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have hmul : (((1 / 2 + t : ℝ) : ℂ) * (((1 / 2 + t : ℝ)⁻¹ : ℝ) : ℂ)) = 1 := by
      norm_cast
      exact mul_inv_cancel₀ h12t
    rw [hmul, one_mul]
    simp only [v, vFun]
    norm_cast
    have hden_ne : lam t + (2 : ℝ)⁻¹ ^ n ≠ 0 := (add_pos hlam_pos (pow_pos (by norm_num) n)).ne'
    field_simp [hden_ne]
    ring

lemma no_nonneg_eigenvalue_of_neg {t μ : ℝ} (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) 0) (hμ : 0 ≤ μ) :
    ¬ ∃ v : H, v ≠ 0 ∧ A t v = (μ : ℂ) • v := by
  rintro ⟨v, hv0, hv_eq⟩
  have hcoord : ∀ n : ℕ,
      ((μ + (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * v n =
        (((1 / 2 + t : ℝ) : ℂ) * inner ℂ u v) * (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by
    intro n
    have hn := congrArg (fun w : H => w n) hv_eq
    rw [A_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hn
    push_cast at hn ⊢
    linear_combination -hn
  have hinner_ne : inner ℂ u v ≠ 0 := by
    intro h0
    apply hv0
    ext n
    have hn := hcoord n
    rw [h0, mul_zero, zero_mul, mul_eq_zero] at hn
    rcases hn with hμ_zero | hvn
    · exfalso
      have hpos : 0 < μ + (2 : ℝ)⁻¹ ^ n := add_pos_of_nonneg_of_pos hμ (pow_pos (by norm_num) n)
      exact hpos.ne' (by exact_mod_cast hμ_zero)
    · exact hvn
  have hv_formula : ∀ n : ℕ, v n =
      (((1 / 2 + t : ℝ) : ℂ) * inner ℂ u v) *
        (((2 : ℝ)⁻¹ ^ n / (μ + (2 : ℝ)⁻¹ ^ n) : ℝ) : ℂ) := by
    intro n
    have hpos : 0 < μ + (2 : ℝ)⁻¹ ^ n := add_pos_of_nonneg_of_pos hμ (pow_pos (by norm_num) n)
    have hne : ((μ + (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    apply mul_left_cancel₀ hne
    have hn := hcoord n
    have hdiv : ((μ + (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) *
        (((2 : ℝ)⁻¹ ^ n / (μ + (2 : ℝ)⁻¹ ^ n) : ℝ) : ℂ) =
        (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by
      norm_cast
      field_simp [hpos.ne']
    linear_combination hn - (((1 / 2 + t : ℝ) : ℂ) * inner ℂ u v) * hdiv
  have hinner_eq : inner ℂ u v = (((1 / 2 + t : ℝ) * phi μ : ℝ) : ℂ) * inner ℂ u v := by
    have hterm : (fun n : ℕ => inner ℂ (u n) (v n)) =
        fun n => (((1 / 2 + t : ℝ) : ℂ) * inner ℂ u v) *
          (((4 : ℝ)⁻¹ ^ n / (μ + (2 : ℝ)⁻¹ ^ n) : ℝ) : ℂ) := by
      ext n
      rw [hv_formula n, u_apply, RCLike.inner_apply, Complex.conj_ofReal]
      have h4 : (((4 : ℝ)⁻¹ ^ n / (μ + (2 : ℝ)⁻¹ ^ n) : ℝ) : ℂ) =
          (((2 : ℝ)⁻¹ ^ n / (μ + (2 : ℝ)⁻¹ ^ n) : ℝ) : ℂ) * (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by
        norm_cast
        rw [div_mul_eq_mul_div, ← mul_pow]
        norm_num
      rw [h4]
      ring
    conv_lhs =>
      rw [lp.inner_eq_tsum, hterm, tsum_mul_left, ← Complex.ofReal_tsum]
    have hphi_eq : (∑' n : ℕ, (4 : ℝ)⁻¹ ^ n / (μ + (2 : ℝ)⁻¹ ^ n)) = phi μ := rfl
    rw [hphi_eq, Complex.ofReal_mul]
    ring
  have hcoeff : ((1 / 2 + t : ℝ) * phi μ : ℝ) = 1 := by
    have h1 : (((1 / 2 + t : ℝ) * phi μ : ℝ) : ℂ) * inner ℂ u v = 1 * inner ℂ u v := by
      simpa using hinner_eq.symm
    exact_mod_cast mul_right_cancel₀ hinner_ne h1
  have hphi_le : phi μ ≤ 2 := by
    rw [← phi_zero]
    exact phi_strictAntiOn.antitoneOn (by simp) hμ hμ
  have h12t_pos : 0 < 1 / 2 + t := by linarith [ht.1]
  have h12t_lt : 1 / 2 + t < 1 / 2 := by linarith [ht.2]
  have hphi_nonneg : 0 ≤ phi μ := tsum_nonneg fun n => by
    have hpos : 0 < μ + (2 : ℝ)⁻¹ ^ n := add_pos_of_nonneg_of_pos hμ (pow_pos (by norm_num) n)
    positivity
  nlinarith

lemma not_eigenvalue_neg_pow {t : ℝ} (ht : 1 / 2 + t ≠ 0) (N : ℕ) :
    ¬ ∃ v : H, v ≠ 0 ∧ A t v = (-((2 : ℝ)⁻¹ ^ N : ℝ) : ℂ) • v := by
  rintro ⟨v, hv0, hv_eq⟩
  have hN := congrArg (fun w : H => w N) hv_eq
  rw [A_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hN
  have hterm0 : (((1 / 2 + t : ℝ) : ℂ) * inner ℂ u v) * (((2 : ℝ)⁻¹ ^ N : ℝ) : ℂ) = 0 := by
    linear_combination hN
  have h2N_ne : (((2 : ℝ)⁻¹ ^ N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero N (by norm_num : (2 : ℝ)⁻¹ ≠ 0))
  have h12t_ne : ((1 / 2 + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht
  have hinner0 : inner ℂ u v = 0 := by
    rcases mul_eq_zero.mp hterm0 with h | h
    · exact (mul_eq_zero.mp h).resolve_left h12t_ne
    · exact absurd h h2N_ne
  have hm_zero : ∀ m : ℕ, m ≠ N → v m = 0 := by
    intro m hmN
    have hm := congrArg (fun w : H => w m) hv_eq
    rw [A_apply, hinner0, mul_zero, zero_mul, add_zero, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul] at hm
    have hdiff_ne : (-((2 : ℝ)⁻¹ ^ m : ℝ) - -((2 : ℝ)⁻¹ ^ N : ℝ) : ℝ) ≠ 0 := by
      intro heq
      have hpow_eq : (2 : ℝ)⁻¹ ^ m = (2 : ℝ)⁻¹ ^ N := by linarith
      exact hmN (pow_right_injective₀ (by norm_num) (by norm_num) hpow_eq)
    have hdiff_c : ((-((2 : ℝ)⁻¹ ^ m : ℝ) : ℂ) - (-((2 : ℝ)⁻¹ ^ N : ℝ) : ℂ)) * v m = 0 := by
      linear_combination hm
    exact (mul_eq_zero.mp hdiff_c).resolve_left (by exact_mod_cast hdiff_ne)
  have hinner_single : inner ℂ u v = (((2 : ℝ)⁻¹ ^ N : ℝ) : ℂ) * v N := by
    rw [lp.inner_eq_tsum, tsum_eq_single N]
    · rw [u_apply, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    · intro m hmN
      simp [hm_zero m hmN]
  have hvN : v N = 0 := by
    rw [hinner0] at hinner_single
    exact (mul_eq_zero.mp hinner_single.symm).resolve_left h2N_ne
  apply hv0
  ext m
  by_cases hmN : m = N
  · subst hmN; exact hvN
  · exact hm_zero m hmN

end OMA.P_mo_302651

open OMA.P_mo_302651 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_302651.main := by
  refine ⟨H, inferInstance, inferInstance, inferInstance, A, 1 / 2, lam, by norm_num,
    analyticAt_A, isCompactOperator_A, isSelfAdjoint_A, lam_analyticOnNhd,
    fun t ht => lam_eigenvalue ht, lam_tendsto_zero, ?_⟩
  intro ε hε mu hmu_an hmu_eq
  have hmu_cont : ContinuousOn mu (Set.Ioo (-ε) ε) := hmu_an.continuousOn
  have hmu0 : mu 0 = 0 := by
    have hcont0 : ContinuousAt mu 0 := hmu_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩)
    have htend_mu : Tendsto mu (nhdsWithin 0 (Set.Ioi 0)) (nhds (mu 0)) :=
      hcont0.tendsto.mono_left nhdsWithin_le_nhds
    have hmem : Set.Ioo 0 (min (1 / 2) ε) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (lt_min (by norm_num) hε)
    have htend_lam : Tendsto mu (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      lam_tendsto_zero.congr' (mem_of_superset hmem fun t ht => (hmu_eq t ht).symm)
    exact tendsto_nhds_unique htend_mu htend_lam
  let δ' : ℝ := min ε (1 / 4)
  have hδ'_pos : 0 < δ' := lt_min hε (by norm_num)
  have hδ'_le1 : δ' ≤ ε := min_le_left _ _
  have hδ'_le2 : δ' ≤ 1 / 4 := min_le_right _ _
  let t₁ : ℝ := -δ' / 2
  have ht₁_mem : t₁ ∈ Set.Ioo (-ε) ε := by dsimp only [t₁]; exact ⟨by linarith, by linarith⟩
  have ht₁_neg : t₁ ∈ Set.Ioo (-1 / 2 : ℝ) 0 := by dsimp only [t₁]; exact ⟨by linarith, by linarith⟩
  by_cases hneg : 0 ≤ mu t₁
  · exact ⟨t₁, ht₁_mem, no_nonneg_eigenvalue_of_neg ht₁_neg hneg⟩
  · push Not at hneg
    have hpow0 : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := (hpow0.eventually (gt_mem_nhds (neg_pos.mpr hneg))).exists
    have hIcc_sub : Set.Icc t₁ 0 ⊆ Set.Ioo (-ε) ε := by
      intro x hx
      exact ⟨lt_of_lt_of_le ht₁_mem.1 hx.1, lt_of_le_of_lt hx.2 hε⟩
    have hcont_Icc : ContinuousOn mu (Set.Icc t₁ 0) := hmu_cont.mono hIcc_sub
    have hmem_ivt : -((2 : ℝ)⁻¹ ^ N) ∈ Set.Icc (mu t₁) (mu 0) := by
      rw [hmu0]
      exact ⟨by linarith, neg_nonpos.mpr (pow_nonneg (by norm_num) N)⟩
    obtain ⟨t_star, ht_star_Icc, hmu_star⟩ := intermediate_value_Icc ht₁_neg.2.le hcont_Icc hmem_ivt
    have ht_star_mem : t_star ∈ Set.Ioo (-ε) ε := hIcc_sub ht_star_Icc
    have h12t_ne : 1 / 2 + t_star ≠ 0 := by
      have : -1 / 2 < t₁ := ht₁_neg.1
      linarith [ht_star_Icc.1]
    refine ⟨t_star, ht_star_mem, ?_⟩
    rw [hmu_star]
    simpa using not_eigenvalue_neg_pow h12t_ne N
