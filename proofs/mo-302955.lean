import OMAStatements.S_mo_302955

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_302955

/-- Number of entries of `x` that are at most `t`. -/
private noncomputable def cnt {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun j => x j ≤ t).card

private theorem orderStat_le {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    orderStat x i ≤ t ↔ i.val + 1 ≤ cnt x t := by
  set σ := Tuple.sort x
  have hm := Tuple.monotone_sort x
  have hc : (Finset.univ.filter fun j => x (σ j) ≤ t).card = cnt x t :=
    Finset.card_nbij' (fun j => σ j) (fun j => σ.symm j) (by intro j hj; simp_all)
      (by intro j hj; simp_all) (by intro j hj; simp_all) (by intro j hj; simp_all)
  rw [← hc]
  constructor
  · intro h
    rw [← Fin.card_Iic]
    exact Finset.card_le_card fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hm (Finset.mem_Iic.1 hj)).trans h
  · intro h
    by_contra hlt
    have : (Finset.univ.filter fun j => x (σ j) ≤ t).card ≤ (Finset.Iio i).card :=
      Finset.card_le_card fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_Iio.2 (hm.reflect_lt (lt_of_le_of_lt hj (not_le.1 hlt)))
    rw [Fin.card_Iio] at this
    omega

private theorem det {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (x : Fin n → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ k ≤ M, |(cnt x (k / M) : ℝ) - n * (k / M)| < n / M) (i : Fin n) :
    |orderStat x i - (i.val + 1) / n| ≤ 2 / M := by
  have hs : orderStat x i ∈ Set.Icc (0 : ℝ) 1 := hx _
  set s := orderStat x i
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set k := ⌈s * M⌉₊
  have hk1 : k ≤ M := Nat.ceil_le.2 (by nlinarith [hs.2])
  have hk2 : s * M ≤ k := Nat.le_ceil _
  have hk3 : (k : ℝ) < s * M + 1 := Nat.ceil_lt_add_one (by nlinarith [hs.1])
  rw [abs_le]
  constructor
  · have h1 := (orderStat_le x i _).1 (show s ≤ k / M by rw [le_div_iff₀ hM']; exact hk2)
    have h2 := (abs_lt.1 (h k hk1)).2
    have h1' : ((i.val + 1 : ℕ) : ℝ) ≤ cnt x (k / M) := by exact_mod_cast h1
    push_cast at h1'
    have ha : (k : ℝ) / M < s + 1 / M := by
      rw [div_lt_iff₀ hM', add_mul, one_div_mul_cancel hM'.ne']; linarith
    have : ((i : ℝ) + 1) / n ≤ s + 2 / M := by
      rw [div_le_iff₀ hn', div_eq_mul_one_div (n : ℝ)] at *
      rw [div_eq_mul_one_div 2]
      nlinarith
    linarith
  · rcases Nat.eq_zero_or_eq_succ_pred k with h0 | h0
    · have : s ≤ 0 := by
        have := hk2; rw [h0] at this; push_cast at this; nlinarith
      have : (0 : ℝ) ≤ ((i : ℝ) + 1) / n := by positivity
      have : (0 : ℝ) < 2 / M := by positivity
      linarith
    set m := k.pred
    have hlt : (m : ℝ) / M < s := by
      rw [div_lt_iff₀ hM']; exact Nat.lt_ceil.1 (by omega)
    have h1 : ¬ (i.val + 1 ≤ cnt x (m / M)) := fun h' =>
      absurd ((orderStat_le x i _).2 h') (not_le.2 hlt)
    have h1' : (cnt x (m / M) : ℝ) ≤ i := by exact_mod_cast (by omega : cnt x (m / M) ≤ i.val)
    have h2 := (abs_lt.1 (h m (by omega))).1
    have hb : s ≤ m / M + 1 / M := by
      rw [← add_div, le_div_iff₀ hM']
      have : (k : ℝ) = m + 1 := by exact_mod_cast h0
      linarith
    have : s ≤ ((i : ℝ) + 1) / n + 2 / M := by
      have : s * n ≤ (i + 1) + 2 * (n * (1 / M)) := by
        rw [div_eq_mul_one_div (n : ℝ)] at h2
        nlinarith
      rw [div_eq_mul_one_div 2, div_add' _ _ _ hn'.ne', le_div_iff₀ hn']
      nlinarith
    linarith

private theorem core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {X : Fin n → Ω → ℝ} (hm : ∀ j, Measurable (X j))
    (hind : iIndepFun X P) (hu : ∀ j, P.map (X j) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    ∃ B : Set Ω, P B ≤ ENNReal.ofReal ((M + 1) * M ^ 2 / n) ∧ ∀ᵐ ω ∂P, ω ∉ B → ∀ i,
      |orderStat (fun j => X j ω) i - ∫ ω', orderStat (fun j => X j ω') i ∂P| ≤
        4 / M + P.real B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hI : ∀ t : ℝ, Measurable ((Set.Iic t).indicator (1 : ℝ → ℝ)) := fun t =>
    measurable_one.indicator measurableSet_Iic
  have hA : ∀ᵐ ω ∂P, ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.2 fun j =>
    ae_of_ae_map (hm j).aemeasurable (by rw [hu j]; exact ae_restrict_mem measurableSet_Icc)
  let Y : ℝ → Fin n → Ω → ℝ := fun t j ω => (Set.Iic t).indicator 1 (X j ω)
  let N : ℝ → Ω → ℝ := fun t => ∑ j, Y t j
  have hN : ∀ t ω, N t ω = cnt (fun j => X j ω) t := by
    intro t ω; simp [N, Y, cnt, Set.indicator_apply, Finset.sum_boole]
  have hYm : ∀ t j, Measurable (Y t j) := fun t j => (hI t).comp (hm j)
  have hNm : ∀ t, Measurable (N t) := fun t => by
    rw [show N t = fun ω => ∑ j, Y t j ω from Finset.sum_fn _ _]
    exact Finset.measurable_sum _ fun j _ => hYm t j
  have hYb : ∀ t j ω, Y t j ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro t j ω; simp only [Y, Set.indicator_apply]; split_ifs <;> simp
  have hYL : ∀ t j, MemLp (Y t j) 2 P := fun t j =>
    MemLp.of_bound (hYm t j).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hYb t j ω).1, (hYb t j ω).2])
  have hcheb : ∀ k ≤ M, P {ω | (n : ℝ) / M ≤ |N (k / M) ω - n * (k / M)|} ≤
      ENNReal.ofReal (M ^ 2 / n) := by
    intro k hk
    set t : ℝ := k / M
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hM'.le
    have hE : ∫ ω, N t ω ∂P = n * t := by
      simp only [N, Finset.sum_apply]
      rw [integral_finsetSum _ fun j _ => (hYL t j).integrable one_le_two]
      have : ∀ j, ∫ ω, Y t j ω ∂P = t := fun j => by
        rw [← integral_map (hm j).aemeasurable (hI t).aestronglyMeasurable, hu j,
          integral_indicator_one measurableSet_Iic]
        rw [Measure.real, Measure.restrict_apply measurableSet_Iic,
          show Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 t by
            rw [← Set.Ici_inter_Iic, ← Set.Ici_inter_Iic, Set.inter_comm, Set.inter_assoc,
              Set.Iic_inter_Iic, inf_eq_right.2 ht1]]
        simp [ht0]
      simp [this]
    have hV : variance (N t) P ≤ n := by
      rw [IndepFun.variance_sum (fun j _ => hYL t j)
        (fun i _ j _ hij => (hind.indepFun hij).comp (hI t) (hI t))]
      calc ∑ j, variance (Y t j) P ≤ ∑ j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
            (variance_le_sq_of_bounded (ae_of_all _ (hYb t j)) (hYm t j).aemeasurable).trans
              (by norm_num)
        _ = n := by simp
    calc P {ω | (n : ℝ) / M ≤ |N t ω - n * t|} = P {ω | (n : ℝ) / M ≤ |N t ω - P[N t]|} := by
          rw [hE]
      _ ≤ ENNReal.ofReal (variance (N t) P / (n / M) ^ 2) :=
          meas_ge_le_variance_div_sq (memLp_finsetSum' _ fun j _ => hYL t j) (by positivity)
      _ ≤ ENNReal.ofReal (M ^ 2 / n) := ENNReal.ofReal_le_ofReal <|
          (div_le_div_of_nonneg_right hV (by positivity)).trans (le_of_eq (by field_simp))
  let B := ⋃ k ∈ Finset.range (M + 1), {ω | (n : ℝ) / M ≤ |N (k / M) ω - n * (k / M)|}
  have hBm : MeasurableSet B := Finset.measurableSet_biUnion _ fun k _ =>
    measurableSet_le measurable_const ((hNm _).sub measurable_const).abs
  have hPB : P B ≤ ENNReal.ofReal ((M + 1) * M ^ 2 / n) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k hk =>
      hcheb k (by simp at hk; omega)).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc,
      ENNReal.ofReal_mul (by positivity)]
    norm_cast
  have hgood : ∀ᵐ ω ∂P, ω ∉ B → ∀ i : Fin n,
      |orderStat (fun j => X j ω) i - (i.val + 1) / n| ≤ 2 / M := by
    filter_upwards [hA] with ω hω hB i
    refine det hn hM _ hω (fun k hk => ?_) i
    rw [← hN]
    by_contra hc
    exact hB (Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (by omega), not_lt.1 hc⟩)
  have hmeas : ∀ i, Measurable fun ω => orderStat (fun j => X j ω) i := fun i =>
    measurable_of_Iic fun t => by
      have : (fun ω => orderStat (fun j => X j ω) i) ⁻¹' Set.Iic t =
          {ω | ((i.val + 1 : ℕ) : ℝ) ≤ N t ω} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, orderStat_le, hN]
        norm_cast
      rw [this]; exact measurableSet_le measurable_const (hNm t)
  have hbd : ∀ i, ∀ᵐ ω ∂P, orderStat (fun j => X j ω) i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    filter_upwards [hA] with ω hω using hω _
  have hint : ∀ i : Fin n, |∫ ω, orderStat (fun j => X j ω) i ∂P - (i.val + 1) / n| ≤
      2 / M + P.real B := by
    intro i
    have hi : Integrable (fun ω => orderStat (fun j => X j ω) i) P :=
      Integrable.of_bound (hmeas i).aestronglyMeasurable 1 (by
        filter_upwards [hbd i] with ω h
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h.1, h.2])
    have hc0 : (0 : ℝ) ≤ (i.val + 1) / n := by positivity
    have hc1 : ((i.val : ℝ) + 1) / n ≤ 1 := by
      rw [div_le_one hn']; exact_mod_cast i.isLt
    have hBi : Integrable (B.indicator 1) P := (integrable_const (1 : ℝ)).indicator hBm
    calc _ = |∫ ω, (orderStat (fun j => X j ω) i - (i.val + 1) / n) ∂P| := by
          rw [integral_sub hi (integrable_const _)]; simp
      _ ≤ ∫ ω, |orderStat (fun j => X j ω) i - (i.val + 1) / n| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, ((2 : ℝ) / M + B.indicator 1 ω) ∂P := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            ((integrable_const _).add hBi) ?_
          filter_upwards [hgood, hbd i] with ω h1 h2
          by_cases hω : ω ∈ B
          · have : (0 : ℝ) < 2 / M := by positivity
            simp only [hω, Set.indicator_of_mem, Pi.one_apply]
            rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
          · simpa [hω] using h1 hω i
      _ = 2 / M + P.real B := by
          rw [integral_add (integrable_const _) hBi, integral_indicator_one hBm]; simp
  refine ⟨B, hPB, ?_⟩
  filter_upwards [hgood] with ω h hB i
  have h1 := abs_le.1 (hint i)
  have h2 := abs_le.1 (h hB i)
  have h4 : (4 : ℝ) / M = 2 / M + 2 / M := by ring
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem OMA.solution : type_of% @OMA.S_mo_302955.main := by
  intro Ω _ μ _ X hm hind hu
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / ε)
  have h8 : 0 < 8 / ε := by positivity
  have hM0 : 0 < M := by exact_mod_cast h8.trans hM
  have h4 : 4 / (M : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at hM; nlinarith
  have hT := (tendsto_const_div_atTop_nhds_zero_nat (((M : ℝ) + 1) * M ^ 2)).comp
    (tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal hT) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hT.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hu' : ∀ j : Fin (n + 1), μ.map (X n j) = volume.restrict (Set.Icc (0 : ℝ) 1) :=
    fun j => by simpa only [uniform01] using hu n j
  obtain ⟨B, hPB, hB⟩ := core (Nat.succ_pos n) hM0 (hm n) (hind n) hu'
  have hPB' : μ B ≤ ENNReal.ofReal (((M : ℝ) + 1) * M ^ 2 / (n + 1 : ℕ)) := hPB
  push_cast at hPB'
  have hPr : μ.real B ≤ ((M : ℝ) + 1) * M ^ 2 / ((n : ℝ) + 1) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hPB'
  refine (measure_mono_ae ?_).trans hPB'
  filter_upwards [hB] with ω h hε'
  by_contra hω
  have hdev_nn : 0 ≤ deviation μ (X n) ω := by
    dsimp [deviation]
    have h0 : 0 ≤ |orderStat (fun j => X n j ω) 0 -
        ∫ y, orderStat (fun j => X n j y) 0 ∂μ| := abs_nonneg _
    exact h0.trans (le_ciSup (Finite.bddAbove_range fun i : Fin (n + 1) =>
      |orderStat (fun j => X n j ω) i - ∫ y, orderStat (fun j => X n j y) i ∂μ|) 0)
  change ε ≤ dist (deviation μ (X n) ω) 0 at hε'
  have hdist : dist (deviation μ (X n) ω) 0 = deviation μ (X n) ω := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hdev_nn]
  rw [hdist] at hε'
  have hsup : deviation μ (X n) ω ≤ 4 / M + μ.real B := ciSup_le fun i => h hω i
  dsimp at hn
  push_cast at hn
  linarith
