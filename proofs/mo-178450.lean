import OMAStatements.S_mo_178450

open MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma subgaussian_lln_tail
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (μ : ℝ) (v : ℝ≥0) (hv : 0 < v)
    (h_indep : iIndepFun X P)
    (h_subG : ∀ i, HasSubgaussianMGF (fun ω => X i ω - μ) v P)
    {j : ℕ} (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) :
    P.real (⋃ (k : ℕ) (_ : j ≤ k),
      {ω | c < |(∑ i ∈ Finset.range k, X i ω) / (k : ℝ) - μ|}) ≤
      2 * Real.exp (-(j : ℝ) * c ^ 2 / (2 * (v : ℝ))) /
        (1 - Real.exp (-c ^ 2 / (2 * (v : ℝ)))) := by
  let Y : ℕ → Ω → ℝ := fun i ω => X i ω - μ
  have hY_indep : iIndepFun Y P := by
    refine h_indep.comp (fun _ x => x - μ) (fun _ => measurable_id.sub_const μ)
  have hY_neg_indep : iIndepFun (fun i ω => -Y i ω) P :=
    hY_indep.comp (fun _ x => -x) (fun _ => measurable_neg)
  have h_single : ∀ k : ℕ, 1 ≤ k →
      P.real {ω | c < |(∑ i ∈ Finset.range k, X i ω) / (k : ℝ) - μ|} ≤
        2 * Real.exp (-(k : ℝ) * c ^ 2 / (2 * (v : ℝ))) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have h_sub : {ω | c < |(∑ i ∈ Finset.range k, X i ω) / (k : ℝ) - μ|} ⊆
        {ω | (k : ℝ) * c ≤ ∑ i ∈ Finset.range k, Y i ω} ∪
          {ω | (k : ℝ) * c ≤ ∑ i ∈ Finset.range k, -Y i ω} := by
      intro ω hω
      change c < |(∑ i ∈ Finset.range k, X i ω) / (k : ℝ) - μ| at hω
      have h_eq : (∑ i ∈ Finset.range k, X i ω) / (k : ℝ) - μ =
          (∑ i ∈ Finset.range k, Y i ω) / (k : ℝ) := by
        dsimp [Y]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hk_pos.ne']
      rw [h_eq, abs_div, abs_of_pos hk_pos] at hω
      have hkc : (k : ℝ) * c < |∑ i ∈ Finset.range k, Y i ω| := by
        calc (k : ℝ) * c < (k : ℝ) * (|∑ i ∈ Finset.range k, Y i ω| / (k : ℝ)) :=
              mul_lt_mul_of_pos_left hω hk_pos
          _ = |∑ i ∈ Finset.range k, Y i ω| := mul_div_cancel₀ _ hk_pos.ne'
      rcases le_or_gt 0 (∑ i ∈ Finset.range k, Y i ω) with h_nonneg | h_neg
      · left
        change (k : ℝ) * c ≤ ∑ i ∈ Finset.range k, Y i ω
        rw [abs_of_nonneg h_nonneg] at hkc
        exact hkc.le
      · right
        change (k : ℝ) * c ≤ ∑ i ∈ Finset.range k, -Y i ω
        rw [abs_of_neg h_neg, ← Finset.sum_neg_distrib] at hkc
        exact hkc.le
    have h1 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hY_indep (n := k)
      (fun i _ => h_subG i) (by positivity : 0 ≤ (k : ℝ) * c)
    have h2 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hY_neg_indep (n := k)
      (fun i _ => (h_subG i).neg) (by positivity : 0 ≤ (k : ℝ) * c)
    have h_exp : Real.exp (-((k : ℝ) * c) ^ 2 / (2 * (k : ℝ) * (v : ℝ))) =
        Real.exp (-(k : ℝ) * c ^ 2 / (2 * (v : ℝ))) := by
      congr 1
      have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
      field_simp [hk_pos.ne', hv_ne]
    rw [h_exp] at h1 h2
    calc P.real {ω | c < |(∑ i ∈ Finset.range k, X i ω) / (k : ℝ) - μ|}
        ≤ P.real ({ω | (k : ℝ) * c ≤ ∑ i ∈ Finset.range k, Y i ω} ∪
            {ω | (k : ℝ) * c ≤ ∑ i ∈ Finset.range k, -Y i ω}) := measureReal_mono h_sub
      _ ≤ P.real {ω | (k : ℝ) * c ≤ ∑ i ∈ Finset.range k, Y i ω} +
            P.real {ω | (k : ℝ) * c ≤ ∑ i ∈ Finset.range k, -Y i ω} := measureReal_union_le _ _
      _ ≤ Real.exp (-(k : ℝ) * c ^ 2 / (2 * (v : ℝ))) +
            Real.exp (-(k : ℝ) * c ^ 2 / (2 * (v : ℝ))) := add_le_add h1 h2
      _ = 2 * Real.exp (-(k : ℝ) * c ^ 2 / (2 * (v : ℝ))) := by ring
  let r : ℝ := Real.exp (-c ^ 2 / (2 * (v : ℝ)))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := by
    rw [Real.exp_lt_one_iff]
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hc)) (by positivity)
  have h_reidx : (⋃ (k : ℕ) (_ : j ≤ k),
      {ω | c < |(∑ i ∈ Finset.range k, X i ω) / (k : ℝ) - μ|}) =
      ⋃ (n : ℕ), {ω | c < |(∑ i ∈ Finset.range (j + n), X i ω) / ((j + n : ℕ) : ℝ) - μ|} := by
    ext ω
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨k, hk, hω⟩
      refine ⟨k - j, ?_⟩
      rwa [Nat.add_sub_of_le hk]
    · rintro ⟨n, hω⟩
      exact ⟨j + n, Nat.le_add_right j n, hω⟩
  have h_sum_term : ∀ n : ℕ, 2 * Real.exp (-((j + n : ℕ) : ℝ) * c ^ 2 / (2 * (v : ℝ))) =
      2 * r ^ j * r ^ n := by
    intro n
    have hexp : Real.exp (-((j + n : ℕ) : ℝ) * c ^ 2 / (2 * (v : ℝ))) = r ^ (j + n) := by
      dsimp [r]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp, pow_add]
    ring
  have h_summable : Summable (fun n : ℕ => 2 * r ^ j * r ^ n) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _
  have h_tsum_val : (∑' n : ℕ, 2 * r ^ j * r ^ n) =
      2 * Real.exp (-(j : ℝ) * c ^ 2 / (2 * (v : ℝ))) /
        (1 - Real.exp (-c ^ 2 / (2 * (v : ℝ)))) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
    have h_rj : r ^ j = Real.exp (-(j : ℝ) * c ^ 2 / (2 * (v : ℝ))) := by
      dsimp [r]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [h_rj]
    ring
  have h_meas_le : P (⋃ (k : ℕ) (_ : j ≤ k),
      {ω | c < |(∑ i ∈ Finset.range k, X i ω) / (k : ℝ) - μ|}) ≤
      ENNReal.ofReal (∑' n : ℕ, 2 * r ^ j * r ^ n) := by
    rw [h_reidx]
    calc P (⋃ n : ℕ, {ω | c < |(∑ i ∈ Finset.range (j + n), X i ω) / ((j + n : ℕ) : ℝ) - μ|})
        ≤ ∑' n : ℕ, P {ω | c < |(∑ i ∈ Finset.range (j + n), X i ω) / ((j + n : ℕ) : ℝ) - μ|} :=
            measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (2 * r ^ j * r ^ n) := by
            refine ENNReal.tsum_le_tsum fun n => ?_
            rw [← h_sum_term n, ← ofReal_measureReal]
            exact ENNReal.ofReal_le_ofReal (h_single (j + n) (by omega))
      _ = ENNReal.ofReal (∑' n : ℕ, 2 * r ^ j * r ^ n) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h_summable).symm
  rw [← h_tsum_val]
  exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun n => by positivity) h_meas_le

private lemma kolmogorov_maximal
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : iIndepFun Y P) (hY_mem : ∀ i, MemLp (Y i) 2 P)
    (hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    {v : ℝ} (hY_var : ∀ i, ∫ ω, (Y i ω) ^ 2 ∂P ≤ v)
    (N : ℕ) {t : ℝ} (ht : 0 < t) :
    P.real {ω | ∃ k ≤ N, t ≤ |∑ i ∈ Finset.range k, Y i ω|} ≤ (N : ℝ) * v / t ^ 2 := by
  classical
  let S : ℕ → Ω → ℝ := fun k ω => ∑ i ∈ Finset.range k, Y i ω
  have hS_meas : ∀ k, Measurable (S k) := fun k =>
    Finset.measurable_sum _ fun i _ => hY_meas i
  have hS_mem : ∀ k, MemLp (S k) 2 P := fun k =>
    memLp_finsetSum _ fun i _ => hY_mem i
  let B : ℕ → Set Ω := fun k => {ω | (∀ r < k, |S r ω| < t) ∧ t ≤ |S k ω|}
  have hB_meas : ∀ k, MeasurableSet (B k) := by
    intro k
    have h_eq : B k = (⋂ r ∈ Finset.range k, {ω | |S r ω| < t}) ∩ {ω | t ≤ |S k ω|} := by
      ext ω
      simp [B]
    rw [h_eq]
    refine MeasurableSet.inter ?_ (measurableSet_le measurable_const (hS_meas k).norm)
    exact Finset.measurableSet_biInter _ fun r _ => measurableSet_lt (hS_meas r).norm measurable_const
  have hB_disj : Pairwise fun k₁ k₂ => Disjoint (B k₁) (B k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_iff]
    intro ω ⟨h1, h2⟩
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd (h2.1 k₁ hlt) (not_lt.mpr h1.2)
    · exact hne rfl
    · exact absurd (h1.1 k₂ hgt) (not_lt.mpr h2.2)
  have h_cover : {ω | ∃ k ≤ N, t ≤ |S k ω|} ⊆ ⋃ k ∈ Finset.range (N + 1), B k := by
    intro ω hω
    change ∃ k ≤ N, t ≤ |S k ω| at hω
    let k₀ : ℕ := Nat.find hω
    have hk₀_spec : k₀ ≤ N ∧ t ≤ |S k₀ ω| := Nat.find_spec hω
    have hk₀_min : ∀ r < k₀, |S r ω| < t := by
      intro r hr
      by_contra hnot
      exact Nat.find_min hω hr ⟨hr.le.trans hk₀_spec.1, not_lt.mp hnot⟩
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨k₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀_spec.1), hk₀_min, hk₀_spec.2⟩
  have h_step : ∀ k ≤ N, t ^ 2 * P.real (B k) ≤ ∫ ω in B k, (S N ω) ^ 2 ∂P := by
    intro k hk
    let π₁ : Ω → (Finset.range k → ℝ) := fun ω i => Y i ω
    let π₂ : Ω → (Finset.Ico k N → ℝ) := fun ω i => Y i ω
    have h_disj : Disjoint (Finset.range k) (Finset.Ico k N) := by
      rw [Finset.range_eq_Ico]
      exact Finset.Ico_disjoint_Ico_consecutive 0 k N
    have hπ_indep : IndepFun π₁ π₂ P :=
      hY_indep.indepFun_finset (Finset.range k) (Finset.Ico k N) h_disj hY_meas
    let s_sub : ℕ → (Finset.range k → ℝ) → ℝ := fun r u =>
      ∑ i : Finset.range k, if (i : ℕ) < r then u i else 0
    have hs_sub_meas : ∀ r, Measurable (s_sub r) := fun r =>
      Finset.measurable_sum _ fun i _ => by
        by_cases h : (i : ℕ) < r
        · simp [h, measurable_pi_apply]
        · simp [h]
    have hs_sub_eq : ∀ r ≤ k, ∀ ω, s_sub r (π₁ ω) = S r ω := by
      intro r hr ω
      dsimp [s_sub, π₁, S]
      rw [Finset.sum_attach (Finset.range k) (fun i => if i < r then Y i ω else 0),
        Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero]
      have h_filt : (Finset.range k).filter (fun i => i < r) = Finset.range r := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [h_filt]
    let C : Set (Finset.range k → ℝ) :=
      (⋂ r ∈ Finset.range k, {u | |s_sub r u| < t}) ∩ {u | t ≤ |s_sub k u|}
    have hC_meas : MeasurableSet C := by
      refine MeasurableSet.inter ?_ (measurableSet_le measurable_const (hs_sub_meas k).norm)
      exact Finset.measurableSet_biInter _ fun r _ => measurableSet_lt (hs_sub_meas r).norm measurable_const
    have hC_pre : π₁ ⁻¹' C = B k := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, C, B]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun r hr => ?_, ?_⟩
        · simpa [hs_sub_eq r hr.le ω] using h1 r (Finset.mem_range.mpr hr)
        · simpa [hs_sub_eq k le_rfl ω] using h2
      · rintro ⟨h1, h2⟩
        refine ⟨fun r hr => ?_, ?_⟩
        · rw [Finset.mem_range] at hr
          simpa [hs_sub_eq r hr.le ω] using h1 r hr
        · simpa [hs_sub_eq k le_rfl ω] using h2
    let φ : (Finset.range k → ℝ) → ℝ := C.indicator (s_sub k)
    let ψ : (Finset.Ico k N → ℝ) → ℝ := fun v => ∑ i, v i
    have hφ_meas : Measurable φ := (hs_sub_meas k).indicator hC_meas
    have hψ_meas : Measurable ψ := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    have h_indep_bk : IndepFun (φ ∘ π₁) (ψ ∘ π₂) P := hπ_indep.comp hφ_meas hψ_meas
    have hφ_eq : φ ∘ π₁ = (B k).indicator (S k) := by
      ext ω
      dsimp [φ, Function.comp]
      rw [← hC_pre]
      by_cases hω : ω ∈ π₁ ⁻¹' C
      · simp [Set.indicator_of_mem, hω, Set.mem_preimage.mp hω, hs_sub_eq k le_rfl ω]
      · simp [Set.indicator_of_notMem, hω, Set.mem_preimage.not.mp hω]
    have hψ_eq : ψ ∘ π₂ = fun ω => S N ω - S k ω := by
      ext ω
      dsimp [ψ, π₂, S, Function.comp]
      rw [Finset.sum_attach (Finset.Ico k N) (fun i => Y i ω)]
      have h_split := Finset.sum_range_add_sum_Ico (fun i => Y i ω) hk
      linarith
    rw [hφ_eq, hψ_eq] at h_indep_bk
    have h_diff_mem : MemLp (fun ω => S N ω - S k ω) 2 P := (hS_mem N).sub (hS_mem k)
    have h_ind_mem : MemLp ((B k).indicator (S k)) 2 P := (hS_mem k).indicator (hB_meas k)
    have h_cross_zero : ∫ ω, (B k).indicator (S k) ω * (S N ω - S k ω) ∂P = 0 := by
      rw [h_indep_bk.integral_fun_mul_eq_mul_integral
        h_ind_mem.aestronglyMeasurable h_diff_mem.aestronglyMeasurable]
      have h_diff_int : ∫ ω, (S N ω - S k ω) ∂P = 0 := by
        have h_eq : (fun ω => S N ω - S k ω) = fun ω => ∑ i ∈ Finset.Ico k N, Y i ω := by
          ext ω
          dsimp [S]
          have h_split := Finset.sum_range_add_sum_Ico (fun i => Y i ω) hk
          linarith
        rw [h_eq, integral_finsetSum _ fun i _ => (hY_mem i).integrable one_le_two]
        simp [hY_mean]
      change (∫ ω, (B k).indicator (S k) ω ∂P) * (∫ ω, (S N ω - S k ω) ∂P) = 0
      rw [h_diff_int, mul_zero]
    have h_int_sq_k : Integrable ((B k).indicator (fun ω => (S k ω) ^ 2)) P := by
      have h := ((hS_mem k).indicator (hB_meas k)).integrable_sq
      refine h.congr (ae_of_all _ fun ω => ?_)
      by_cases hω : ω ∈ B k <;> simp [hω]
    have h_int_sq_diff : Integrable ((B k).indicator (fun ω => (S N ω - S k ω) ^ 2)) P := by
      have h := (h_diff_mem.indicator (hB_meas k)).integrable_sq
      refine h.congr (ae_of_all _ fun ω => ?_)
      by_cases hω : ω ∈ B k <;> simp [hω]
    have h_int_cross : Integrable (fun ω => 2 * ((B k).indicator (S k) ω * (S N ω - S k ω))) P :=
      (h_ind_mem.integrable_mul h_diff_mem).const_mul 2
    have h_sq_expand : ∫ ω in B k, (S N ω) ^ 2 ∂P =
        (∫ ω in B k, (S k ω) ^ 2 ∂P) + (∫ ω in B k, (S N ω - S k ω) ^ 2 ∂P) := by
      rw [← integral_indicator (hB_meas k), ← integral_indicator (hB_meas k),
        ← integral_indicator (hB_meas k)]
      have h_pt : (B k).indicator (fun ω => (S N ω) ^ 2) =
          fun ω => (B k).indicator (fun ω => (S k ω) ^ 2) ω +
            2 * ((B k).indicator (S k) ω * (S N ω - S k ω)) +
            (B k).indicator (fun ω => (S N ω - S k ω) ^ 2) ω := by
        ext ω
        by_cases hω : ω ∈ B k
        · simp only [Set.indicator_of_mem hω]
          ring
        · simp [Set.indicator_of_notMem hω]
      have h1 := integral_add (h_int_sq_k.add h_int_cross) h_int_sq_diff
      have h2 := integral_add h_int_sq_k h_int_cross
      simp only [Pi.add_apply] at h1 h2
      rw [h_pt, h1, h2, integral_const_mul, h_cross_zero, mul_zero, add_zero]
    have h_nonneg_diff : 0 ≤ ∫ ω in B k, (S N ω - S k ω) ^ 2 ∂P :=
      setIntegral_nonneg (hB_meas k) fun ω _ => sq_nonneg _
    have h_lb : t ^ 2 * P.real (B k) ≤ ∫ ω in B k, (S k ω) ^ 2 ∂P := by
      have h_const : ∫ _ω in B k, t ^ 2 ∂P = t ^ 2 * P.real (B k) := by
        simp [smul_eq_mul, mul_comm]
      rw [← h_const]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P (B k)))
        ((hS_mem k).integrable_sq.integrableOn) (hB_meas k) fun ω hω => ?_
      have h_abs : t ≤ |S k ω| := hω.2
      have h_sq : t ^ 2 ≤ |S k ω| ^ 2 := by
        nlinarith [ht, h_abs]
      simpa [sq_abs] using h_sq
    linarith
  have h_sum_le : t ^ 2 * P.real {ω | ∃ k ≤ N, t ≤ |S k ω|} ≤ ∫ ω, (S N ω) ^ 2 ∂P := by
    calc t ^ 2 * P.real {ω | ∃ k ≤ N, t ≤ |S k ω|}
        ≤ t ^ 2 * P.real (⋃ k ∈ Finset.range (N + 1), B k) := by
            gcongr
            exact measure_ne_top P _
      _ = t ^ 2 * ∑ k ∈ Finset.range (N + 1), P.real (B k) := by
            congr 1
            rw [measureReal_biUnion_finset (fun k₁ _ k₂ _ hne => hB_disj hne)
              (fun k _ => hB_meas k)]
      _ = ∑ k ∈ Finset.range (N + 1), t ^ 2 * P.real (B k) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range (N + 1), ∫ ω in B k, (S N ω) ^ 2 ∂P :=
            Finset.sum_le_sum fun k hk => h_step k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = ∫ ω in ⋃ k ∈ Finset.range (N + 1), B k, (S N ω) ^ 2 ∂P := by
            rw [← integral_biUnion_finset (Finset.range (N + 1))
              (fun k _ => hB_meas k) (fun k₁ _ k₂ _ hne => hB_disj hne)
              (fun k _ => (hS_mem N).integrable_sq.integrableOn)]
      _ ≤ ∫ ω, (S N ω) ^ 2 ∂P :=
            setIntegral_le_integral (hS_mem N).integrable_sq (ae_of_all _ fun ω => sq_nonneg _)
  have h_var_eq : ∫ ω, (S N ω) ^ 2 ∂P = ∑ i ∈ Finset.range N, ∫ ω, (Y i ω) ^ 2 ∂P := by
    have hS_mean : ∫ ω, S N ω ∂P = 0 := by
      dsimp [S]
      rw [integral_finsetSum _ fun i _ => (hY_mem i).integrable one_le_two]
      simp [hY_mean]
    have h_vS : variance (S N) P = ∫ ω, (S N ω) ^ 2 ∂P := by
      rw [variance_eq_sub (hS_mem N), hS_mean, zero_pow two_ne_zero, sub_zero]
      simp [Pi.pow_apply]
    have h_vY : ∀ i, variance (Y i) P = ∫ ω, (Y i ω) ^ 2 ∂P := fun i => by
      rw [variance_eq_sub (hY_mem i), hY_mean i, zero_pow two_ne_zero, sub_zero]
      simp [Pi.pow_apply]
    have h_pair : Set.Pairwise (↑(Finset.range N)) fun i j => Y i ⟂ᵢ[P] Y j :=
      fun i _ j _ hij => hY_indep.indepFun hij
    have h_vsum := IndepFun.variance_sum (fun i _ => hY_mem i) h_pair
    have h_sum_fun : (∑ i ∈ Finset.range N, Y i) = S N := by
      ext ω
      simp [S]
    rw [h_sum_fun, h_vS] at h_vsum
    rw [h_vsum]
    exact Finset.sum_congr rfl fun i _ => h_vY i
  have h_var_bound : ∫ ω, (S N ω) ^ 2 ∂P ≤ (N : ℝ) * v := by
    rw [h_var_eq]
    calc ∑ i ∈ Finset.range N, ∫ ω, (Y i ω) ^ 2 ∂P
        ≤ ∑ _i ∈ Finset.range N, v := Finset.sum_le_sum fun i _ => hY_var i
      _ = (N : ℝ) * v := by simp
  have h_final : t ^ 2 * P.real {ω | ∃ k ≤ N, t ≤ |S k ω|} ≤ (N : ℝ) * v :=
    h_sum_le.trans h_var_bound
  rwa [le_div_iff₀ (sq_pos_of_pos ht), mul_comm]

private lemma l2_lln_tail
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (μ v : ℝ) (hv : 0 ≤ v)
    (h_indep : iIndepFun X P) (h_mem : ∀ i, MemLp (X i) 2 P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (h_var : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ v)
    {j : ℕ} (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) :
    P.real (⋃ (k : ℕ) (_ : j ≤ k),
      {ω | c < |(∑ i ∈ Finset.range k, X i ω) / (k : ℝ) - μ|}) ≤
      8 * v / (c ^ 2 * (j : ℝ)) := by
  let X' : ℕ → Ω → ℝ := fun i => (h_mem i).aestronglyMeasurable.mk (X i)
  have hX'_ae : ∀ i, X' i =ᵐ[P] X i := fun i =>
    (h_mem i).aestronglyMeasurable.ae_eq_mk.symm
  have hX'_meas : ∀ i, Measurable (X' i) := fun i =>
    (h_mem i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hX'_indep : iIndepFun X' P := h_indep.congr (fun i => (hX'_ae i).symm)
  have hX'_mem : ∀ i, MemLp (X' i) 2 P := fun i => (h_mem i).ae_eq (hX'_ae i).symm
  have hX'_mean : ∀ i, ∫ ω, X' i ω ∂P = μ := fun i => by
    rw [integral_congr_ae (hX'_ae i)]
    exact h_mean i
  have hX'_var : ∀ i, ∫ ω, (X' i ω - μ) ^ 2 ∂P ≤ v := fun i => by
    have h_ae : (fun ω => (X' i ω - μ) ^ 2) =ᵐ[P] fun ω => (X i ω - μ) ^ 2 := by
      filter_upwards [hX'_ae i] with ω hω
      rw [hω]
    rw [integral_congr_ae h_ae]
    exact h_var i
  have h_ae_all : ∀ᵐ ω ∂P, ∀ i, X' i ω = X i ω := ae_all_iff.mpr hX'_ae
  have h_set_ae : (⋃ (k : ℕ) (_ : j ≤ k),
      {ω | c < |(∑ i ∈ Finset.range k, X i ω) / (k : ℝ) - μ|}) =ᵐ[P]
      (⋃ (k : ℕ) (_ : j ≤ k),
      {ω | c < |(∑ i ∈ Finset.range k, X' i ω) / (k : ℝ) - μ|}) := by
    filter_upwards [h_ae_all] with ω hω
    have hsum : ∀ k, (∑ i ∈ Finset.range k, X i ω) = ∑ i ∈ Finset.range k, X' i ω :=
      fun k => Finset.sum_congr rfl fun i _ => (hω i).symm
    change (ω ∈ ⋃ (k : ℕ) (_ : j ≤ k),
        {ω | c < |(∑ i ∈ Finset.range k, X i ω) / (k : ℝ) - μ|}) =
      (ω ∈ ⋃ (k : ℕ) (_ : j ≤ k),
        {ω | c < |(∑ i ∈ Finset.range k, X' i ω) / (k : ℝ) - μ|})
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    simp_rw [hsum]
  rw [measureReal_congr h_set_ae]
  let Y : ℕ → Ω → ℝ := fun i ω => X' i ω - μ
  have hY_meas : ∀ i, Measurable (Y i) := fun i => (hX'_meas i).sub_const μ
  have hY_indep : iIndepFun Y P := hX'_indep.comp (fun _ x => x - μ) (fun _ => measurable_id.sub_const μ)
  have hY_mem : ∀ i, MemLp (Y i) 2 P := fun i => (hX'_mem i).sub (memLp_const μ)
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i => by
    dsimp [Y]
    rw [integral_sub ((hX'_mem i).integrable one_le_two) (integrable_const μ), hX'_mean i,
      integral_const, smul_eq_mul]
    simp
  let m₀ : ℕ := Nat.log 2 j
  have hm₀_le : 2 ^ m₀ ≤ j := Nat.pow_log_le_self 2 (by omega)
  have hj_lt : j < 2 ^ (m₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
  let S : ℕ → Ω → ℝ := fun k ω => ∑ i ∈ Finset.range k, Y i ω
  have h_dyadic_cover : (⋃ (k : ℕ) (_ : j ≤ k),
      {ω | c < |(∑ i ∈ Finset.range k, X' i ω) / (k : ℝ) - μ|}) ⊆
      ⋃ n : ℕ, {ω | ∃ k ≤ 2 ^ (m₀ + n + 1), ((2 ^ (m₀ + n) : ℕ) : ℝ) * c ≤ |S k ω|} := by
    intro ω hω
    simp only [Set.mem_iUnion, exists_prop] at hω ⊢
    rcases hω with ⟨k, hjk, hk_c⟩
    change c < |(∑ i ∈ Finset.range k, X' i ω) / (k : ℝ) - μ| at hk_c
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h_eq : (∑ i ∈ Finset.range k, X' i ω) / (k : ℝ) - μ = S k ω / (k : ℝ) := by
      dsimp [S, Y]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ _ hk_pos.ne']
    rw [h_eq, abs_div, abs_of_pos hk_pos] at hk_c
    have hkc : (k : ℝ) * c < |S k ω| := by
      calc (k : ℝ) * c < (k : ℝ) * (|S k ω| / (k : ℝ)) := mul_lt_mul_of_pos_left hk_c hk_pos
        _ = |S k ω| := mul_div_cancel₀ _ hk_pos.ne'
    let m : ℕ := Nat.log 2 k
    have hm_ge : m₀ ≤ m := Nat.log_mono_right hjk
    have hm_le : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hk_lt : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    refine ⟨m - m₀, k, ?_, ?_⟩
    · rw [Nat.add_sub_of_le hm_ge]
      exact hk_lt.le
    · rw [Nat.add_sub_of_le hm_ge]
      have h_pow_le : ((2 ^ m : ℕ) : ℝ) ≤ k := by exact_mod_cast hm_le
      calc ((2 ^ m : ℕ) : ℝ) * c ≤ (k : ℝ) * c := mul_le_mul_of_nonneg_right h_pow_le hc.le
        _ ≤ |S k ω| := hkc.le
  have h_block : ∀ n : ℕ,
      P.real {ω | ∃ k ≤ 2 ^ (m₀ + n + 1), ((2 ^ (m₀ + n) : ℕ) : ℝ) * c ≤ |S k ω|} ≤
        (2 * v / (c ^ 2 * (2 ^ m₀ : ℝ))) * (1 / 2 : ℝ) ^ n := by
    intro n
    have ht_pos : 0 < ((2 ^ (m₀ + n) : ℕ) : ℝ) * c := by positivity
    have h_kol := kolmogorov_maximal P Y hY_meas hY_indep hY_mem hY_mean hX'_var
      (2 ^ (m₀ + n + 1)) ht_pos
    refine h_kol.trans_eq ?_
    push_cast
    have h_pow1 : (2 : ℝ) ^ (m₀ + n + 1) = 2 * (2 : ℝ) ^ m₀ * (2 : ℝ) ^ n := by
      rw [pow_add, pow_add, pow_one]
      ring
    have h_pow2 : (2 : ℝ) ^ (m₀ + n) = (2 : ℝ) ^ m₀ * (2 : ℝ) ^ n := by
      rw [pow_add]
    rw [h_pow1, h_pow2]
    have hm₀_ne : (2 : ℝ) ^ m₀ ≠ 0 := by positivity
    have hn_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h_half : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    field_simp [hc.ne', hm₀_ne, hn_ne]
    rw [mul_right_comm, mul_comm ((2 : ℝ) ^ n), h_half, one_mul]
  have h_summable : Summable (fun n : ℕ => (2 * v / (c ^ 2 * (2 ^ m₀ : ℝ))) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_two).mul_left _
  have h_tsum_eq : (∑' n : ℕ, (2 * v / (c ^ 2 * (2 ^ m₀ : ℝ))) * (1 / 2 : ℝ) ^ n) =
      4 * v / (c ^ 2 * (2 ^ m₀ : ℝ)) := by
    rw [tsum_mul_left, tsum_geometric_two]
    ring
  have h_meas_le : P (⋃ (k : ℕ) (_ : j ≤ k),
      {ω | c < |(∑ i ∈ Finset.range k, X' i ω) / (k : ℝ) - μ|}) ≤
      ENNReal.ofReal (4 * v / (c ^ 2 * (2 ^ m₀ : ℝ))) := by
    calc P (⋃ (k : ℕ) (_ : j ≤ k),
          {ω | c < |(∑ i ∈ Finset.range k, X' i ω) / (k : ℝ) - μ|})
        ≤ P (⋃ n : ℕ, {ω | ∃ k ≤ 2 ^ (m₀ + n + 1), ((2 ^ (m₀ + n) : ℕ) : ℝ) * c ≤ |S k ω|}) :=
            measure_mono h_dyadic_cover
      _ ≤ ∑' n : ℕ, P {ω | ∃ k ≤ 2 ^ (m₀ + n + 1), ((2 ^ (m₀ + n) : ℕ) : ℝ) * c ≤ |S k ω|} :=
            measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal ((2 * v / (c ^ 2 * (2 ^ m₀ : ℝ))) * (1 / 2 : ℝ) ^ n) := by
            refine ENNReal.tsum_le_tsum fun n => ?_
            rw [← ofReal_measureReal]
            exact ENNReal.ofReal_le_ofReal (h_block n)
      _ = ENNReal.ofReal (∑' n : ℕ, (2 * v / (c ^ 2 * (2 ^ m₀ : ℝ))) * (1 / 2 : ℝ) ^ n) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h_summable).symm
      _ = ENNReal.ofReal (4 * v / (c ^ 2 * (2 ^ m₀ : ℝ))) := by rw [h_tsum_eq]
  have h_real_le : P.real (⋃ (k : ℕ) (_ : j ≤ k),
      {ω | c < |(∑ i ∈ Finset.range k, X' i ω) / (k : ℝ) - μ|}) ≤
      4 * v / (c ^ 2 * (2 ^ m₀ : ℝ)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) h_meas_le
  have hj_real : (j : ℝ) ≤ 2 * (2 ^ m₀ : ℝ) := by
    have h1 : (j : ℝ) ≤ (2 ^ (m₀ + 1) : ℕ) := by exact_mod_cast hj_lt.le
    simpa [pow_succ, mul_comm] using h1
  calc P.real (⋃ (k : ℕ) (_ : j ≤ k),
        {ω | c < |(∑ i ∈ Finset.range k, X' i ω) / (k : ℝ) - μ|})
      ≤ 4 * v / (c ^ 2 * (2 ^ m₀ : ℝ)) := h_real_le
    _ = 8 * v / (c ^ 2 * (2 * (2 ^ m₀ : ℝ))) := by ring
    _ ≤ 8 * v / (c ^ 2 * (j : ℝ)) := by
        have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
        gcongr

theorem OMA.solution : type_of% @OMA.S_mo_178450.main := by
  refine ⟨?_, ?_⟩
  · intro Ω _ P _ X μ v hv h_indep h_subG j hj c hc
    exact subgaussian_lln_tail P X μ v hv h_indep h_subG hj hc
  · intro Ω _ P _ X μ v hv h_indep h_mem h_mean h_var j hj c hc
    exact l2_lln_tail P X μ v hv h_indep h_mem h_mean h_var hj hc
