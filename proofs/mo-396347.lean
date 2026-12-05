import OMAStatements.S_mo_396347

namespace MO396347

open OMA.S_mo_396347

private noncomputable abbrev X := lp (fun _ : ℕ => ℂ) 2

private lemma two_pos_toReal : 0 < (2 : ENNReal).toReal := by norm_num

private lemma two_ne_top : (2 : ENNReal) ≠ ⊤ := by norm_num

private lemma two_ne_zero : (2 : ENNReal) ≠ 0 := by norm_num

private noncomputable def e (n : ℕ) : X := lp.single 2 n (1 : ℂ)

private lemma e_apply (n m : ℕ) : e n m = if m = n then 1 else 0 := by
  simp only [e, lp.single_apply, Pi.single_apply]

private lemma norm_e (n : ℕ) : ‖e n‖ = 1 := by
  simp [e, lp.norm_single]

private lemma mem_lp_diag (w : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hw : ∀ n, ‖w n‖ ≤ B)
    (x : X) : Memℓp (fun n => w n * x n) 2 := by
  rw [memℓp_gen_iff two_pos_toReal]
  have hx : Summable (fun n => ‖x n‖ ^ (2 : ENNReal).toReal) :=
    (lp.memℓp x).summable two_pos_toReal
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (hx.mul_left (B ^ (2 : ENNReal).toReal))
  rw [← Real.mul_rpow hB (norm_nonneg (x n)), norm_mul]
  gcongr
  exact hw n

private noncomputable def diagOp (w : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hw : ∀ n, ‖w n‖ ≤ B) :
    X →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => w n * x n, mem_lp_diag w B hB hw x⟩
      map_add' := fun x y => by ext n; exact mul_add (w n) (x n) (y n)
      map_smul' := fun c x => by ext n; exact mul_left_comm (w n) c (x n) }
    B fun x => by
      refine lp.norm_le_of_forall_sum_le two_pos_toReal (mul_nonneg hB (norm_nonneg x)) fun s => ?_
      calc ∑ i ∈ s, ‖w i * x i‖ ^ (2 : ENNReal).toReal
          ≤ ∑ i ∈ s, B ^ (2 : ENNReal).toReal * ‖x i‖ ^ (2 : ENNReal).toReal := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← Real.mul_rpow hB (norm_nonneg (x i)), norm_mul]
            gcongr
            exact hw i
        _ = B ^ (2 : ENNReal).toReal * ∑ i ∈ s, ‖x i‖ ^ (2 : ENNReal).toReal := by
            rw [← Finset.mul_sum]
        _ ≤ B ^ (2 : ENNReal).toReal * ‖x‖ ^ (2 : ENNReal).toReal := by
            gcongr
            exact lp.sum_rpow_le_norm_rpow two_pos_toReal x s
        _ = (B * ‖x‖) ^ (2 : ENNReal).toReal := by
            rw [Real.mul_rpow hB (norm_nonneg x)]

private lemma diagOp_apply (w : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hw : ∀ n, ‖w n‖ ≤ B)
    (x : X) (n : ℕ) : diagOp w B hB hw x n = w n * x n :=
  rfl

private lemma diagOp_e (w : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hw : ∀ n, ‖w n‖ ≤ B) (m : ℕ) :
    diagOp w B hB hw (e m) = w m • e m := by
  ext n
  simp only [diagOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e_apply]
  split_ifs with h <;> simp [h]

private noncomputable def rankOne (k m : ℕ) : X →L[ℂ] X :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 k).comp
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 m)

private lemma rankOne_apply (k m : ℕ) (x : X) : rankOne k m x = x m • e k := by
  ext n
  simp [rankOne, e, lp.evalCLM, Pi.single_apply]

private lemma isCompactOperator_rankOne (k m : ℕ) : IsCompactOperator (rankOne k m : X → X) :=
  (isCompactOperator_of_locallyCompactSpace_dom
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 m)).clm_comp
    (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 k)

private noncomputable def K : X →L[ℂ] X :=
  diagOp (fun n => (1 / 2 : ℂ) ^ n) 1 zero_le_one fun n => by
    rw [norm_pow, Complex.norm_div, norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma K_ne_zero : K ≠ 0 := by
  intro hK
  have h0 : K (e 0) 0 = (0 : X →L[ℂ] X) (e 0) 0 := by rw [hK]
  simp [K, diagOp_apply, e_apply] at h0

private noncomputable def K_N (N : ℕ) : X →L[ℂ] X :=
  ∑ n ∈ Finset.range N, ((1 / 2 : ℂ) ^ n) • rankOne n n

private lemma isCompactOperator_K_N (N : ℕ) : IsCompactOperator (K_N N : X → X) := by
  change IsCompactOperator (⇑(∑ n ∈ Finset.range N, ((1 / 2 : ℂ) ^ n) • rankOne n n))
  rw [FunLike.coe_sum]
  refine Finset.sum_induction _ (fun (f : X → X) => IsCompactOperator f)
    (fun _ _ ha hb => ha.add hb) isCompactOperator_zero fun n _ => ?_
  simpa using (isCompactOperator_rankOne n n).smul ((1 / 2 : ℂ) ^ n)

private lemma norm_K_sub_K_N (N : ℕ) : ‖K - K_N N‖ ≤ (1 / 2 : ℝ) ^ N := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hcoord : ∀ m, ((K - K_N N) x) m = if m < N then 0 else (1 / 2 : ℂ) ^ m * x m := by
    intro m
    simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, K, diagOp_apply,
      K_N, sum_apply, lp.coeFn_sum, Finset.sum_apply,
      smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      rankOne_apply, e_apply]
    by_cases hm : m < N
    · rw [if_pos hm, Finset.sum_eq_single m]
      · simp
      · intro n _ hnm
        simp [hnm.symm]
      · intro hm'
        exact absurd (Finset.mem_range.mpr hm) hm'
    · rw [if_neg hm, Finset.sum_eq_zero]
      · simp
      · intro n hn
        have hmn : m ≠ n := by
          have := Finset.mem_range.mp hn
          omega
        simp [hmn]
  refine lp.norm_le_of_forall_sum_le two_pos_toReal (by positivity) fun s => ?_
  have hbound : ∀ m, ‖((K - K_N N) x) m‖ ≤ (1 / 2 : ℝ) ^ N * ‖x m‖ := by
    intro m
    rw [hcoord m]
    split_ifs with hm
    · rw [norm_zero]; positivity
    · rw [norm_mul, norm_pow, Complex.norm_div, norm_one,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
      have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_not_lt hm)
      gcongr
  calc ∑ i ∈ s, ‖((K - K_N N) x) i‖ ^ (2 : ENNReal).toReal
      ≤ ∑ i ∈ s, ((1 / 2 : ℝ) ^ N) ^ (2 : ENNReal).toReal * ‖x i‖ ^ (2 : ENNReal).toReal := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Real.mul_rpow (by positivity) (norm_nonneg (x i))]
        gcongr
        exact hbound i
    _ = ((1 / 2 : ℝ) ^ N) ^ (2 : ENNReal).toReal * ∑ i ∈ s, ‖x i‖ ^ (2 : ENNReal).toReal := by
        rw [← Finset.mul_sum]
    _ ≤ ((1 / 2 : ℝ) ^ N) ^ (2 : ENNReal).toReal * ‖x‖ ^ (2 : ENNReal).toReal := by
        gcongr
        exact lp.sum_rpow_le_norm_rpow two_pos_toReal x s
    _ = ((1 / 2 : ℝ) ^ N * ‖x‖) ^ (2 : ENNReal).toReal := by
        rw [Real.mul_rpow (by positivity) (norm_nonneg x)]

private lemma isCompactOperator_K : IsCompactOperator (K : X → X) := by
  refine isCompactOperator_of_tendsto (l := Filter.atTop) ?_
    (Filter.Eventually.of_forall isCompactOperator_K_N)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => by
    simpa [norm_sub_rev] using norm_K_sub_K_N N) ?_
  simpa [one_div, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)

private noncomputable def T : X →L[ℂ] X :=
  diagOp (fun n => if Even n then 1 else 0) 1 zero_le_one fun n => by
    split_ifs <;> simp

private lemma T_e (m : ℕ) : T (e m) = (if Even m then (1 : ℂ) else 0) • e m :=
  diagOp_e _ _ _ _ m

private lemma T_not_scalar : ¬ ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ X := by
  rintro ⟨c, hc⟩
  have h0 : T (e 0) 0 = (c • ContinuousLinearMap.id ℂ X) (e 0) 0 := by rw [hc]
  have h1 : T (e 1) 1 = (c • ContinuousLinearMap.id ℂ X) (e 1) 1 := by rw [hc]
  simp [T, diagOp_apply, e_apply] at h0 h1
  rw [← h0] at h1
  norm_num at h1

private lemma half_pow_inj {n m : ℕ} (h : (1 / 2 : ℂ) ^ n = (1 / 2 : ℂ) ^ m) : n = m := by
  have hn : ‖(1 / 2 : ℂ) ^ n‖ = (1 / 2 : ℝ) ^ n := by
    rw [norm_pow, Complex.norm_div, norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hm : ‖(1 / 2 : ℂ) ^ m‖ = (1 / 2 : ℝ) ^ m := by
    rw [norm_pow, Complex.norm_div, norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hr : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ m := by rw [← hn, ← hm, h]
  exact StrictAnti.injective (fun a b hab => pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab) hr

private lemma ext_e {f g : X →L[ℂ] X} (h : ∀ n, f (e n) = g (e n)) : f = g := by
  refine lp.ext_continuousLinearMap two_ne_top fun n => ?_
  refine ContinuousLinearMap.ext fun c => ?_
  have hsc : lp.single 2 n c = c • e n := by
    ext k
    simp [e, Pi.single_apply]
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
  rw [hsc, map_smul, map_smul, h n]

private lemma T_mem_doubleCommutant_K : T ∈ doubleCommutant K := by
  intro S hS
  have hSK : S.comp K = K.comp S := hS
  have hSe : ∀ m, S (e m) = (S (e m) m) • e m := by
    intro m
    ext n
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e_apply]
    by_cases hnm : n = m
    · subst hnm; simp
    · rw [if_neg hnm, mul_zero]
      have hcomm : (K (S (e m))) n = (S (K (e m))) n := by
        have := congrArg (fun (f : X →L[ℂ] X) => f (e m) n) hSK
        exact this.symm
      have hKe : K (e m) = ((1 / 2 : ℂ) ^ m) • e m := diagOp_e _ _ _ _ m
      rw [hKe, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, K, diagOp_apply] at hcomm
      have hneq : (1 / 2 : ℂ) ^ n - (1 / 2 : ℂ) ^ m ≠ 0 :=
        sub_ne_zero.mpr fun heq => hnm (half_pow_inj heq)
      have hmul : ((1 / 2 : ℂ) ^ n - (1 / 2 : ℂ) ^ m) * S (e m) n = 0 := by
        linear_combination hcomm
      exact (mul_eq_zero.mp hmul).resolve_left hneq
  refine ext_e fun m => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hSe m, map_smul, T_e m, map_smul, hSe m]
  split_ifs <;> simp [e_apply, mul_comm]

private lemma rankOne_mem_commutant_T {k m : ℕ} (hkm : Even k ↔ Even m) :
    rankOne k m ∈ commutant T := by
  refine ext_e fun n => ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [rankOne_apply, T_e n, rankOne_apply, map_smul, T_e k]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e_apply]
  by_cases hnm : n = m
  · subst hnm
    by_cases hm : Even n <;> simp [hm, hkm]
  · simp [Ne.symm hnm]

private lemma eq_zero_of_seq_smul (C : X →L[ℂ] X) (hC : IsCompactOperator (C : X → X))
    (f : ℕ → ℕ) (hf : StrictMono f) (c : ℂ) (hCf : ∀ j, C (e (f j)) = c • e (f j)) :
    c = 0 := by
  by_contra hc
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcomp : IsCompact (closure (C '' Metric.closedBall 0 1)) :=
    hC.isCompact_closure_image_closedBall 1
  have hmem : ∀ j, C (e (f j)) ∈ closure (C '' Metric.closedBall 0 1) := fun j =>
    subset_closure ⟨e (f j), by simp [Metric.mem_closedBall, dist_zero_right, norm_e], rfl⟩
  obtain ⟨_, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ‖c‖ hcpos
  have hdist : dist (C (e (f (φ N)))) (C (e (f (φ (N + 1))))) < ‖c‖ :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : f (φ (N + 1)) ≠ f (φ N) :=
    (hf.comp hφ).injective.ne (Nat.succ_ne_self N)
  have h1 : 1 ≤ ‖e (f (φ N)) - e (f (φ (N + 1)))‖ := by
    have hla := lp.norm_apply_le_norm two_ne_zero (e (f (φ N)) - e (f (φ (N + 1)))) (f (φ N))
    simpa [lp.coeFn_sub, Pi.sub_apply, e_apply, hne.symm] using hla
  have h2 : ‖c‖ ≤ dist (C (e (f (φ N)))) (C (e (f (φ (N + 1))))) := by
    rw [dist_eq_norm, hCf, hCf, ← smul_sub, norm_smul]
    exact le_mul_of_one_le_right (norm_nonneg c) h1
  linarith

theorem main_proof : type_of% @OMA.S_mo_396347.main := by
  intro H
  obtain ⟨C, hCne, hCcpt, hCdc⟩ := H X K K_ne_zero isCompactOperator_K T T_mem_doubleCommutant_K T_not_scalar
  have hCe : ∀ k m, (Even k ↔ Even m) → C (e k) = (C (e m) m) • e k := by
    intro k m hkm
    have hcomm := congrArg (fun (f : X →L[ℂ] X) => f (e m)) (hCdc (rankOne k m) (rankOne_mem_commutant_T hkm))
    simp only [ContinuousLinearMap.comp_apply, rankOne_apply, e_apply, ↓reduceIte, one_smul] at hcomm
    exact hcomm
  have hc0 : C (e 0) 0 = 0 :=
    eq_zero_of_seq_smul C hCcpt (fun j => 2 * j) (fun a b hab => by dsimp; omega) (C (e 0) 0)
      fun j => hCe (2 * j) 0 (by simp)
  have hc1 : C (e 1) 1 = 0 :=
    eq_zero_of_seq_smul C hCcpt (fun j => 2 * j + 1) (fun a b hab => by dsimp; omega) (C (e 1) 1)
      fun j => hCe (2 * j + 1) 1 (by simp)
  have hCzero : C = 0 := by
    refine ext_e fun n => ?_
    rw [zero_apply]
    rcases Nat.even_or_odd n with hn | hn
    · have := hCe n 0 (by simp [hn])
      rw [this, hc0, zero_smul]
    · have := hCe n 1 (by simp [Nat.not_even_iff_odd.mpr hn])
      rw [this, hc1, zero_smul]
  exact hCne hCzero

end MO396347

theorem OMA.solution : type_of% @OMA.S_mo_396347.main := MO396347.main_proof
