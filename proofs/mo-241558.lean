import OMAStatements.S_mo_241558

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology
open OMA.S_mo_241558

private def prefixSum (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), f i

private lemma prefixSum_succ (f : ℕ → ℝ) (n : ℕ) :
    prefixSum f (n + 1) = prefixSum f n + f (n + 1) := Finset.sum_range_succ _ _

private noncomputable def logContribution (y t : ℝ) : ℝ := y * (1 + Real.log t - Real.log y)

private lemma initial_iterates_zero {x a : ℕ → ℝ} (h : FollowsLogRecurrence x a)
    {n : ℕ} (hz : prefixSum x n = 0) {i : ℕ} (hi : i ≤ n) : a i = 0 := by
  have hx (j : ℕ) (hj : j ≤ n) : x j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h.input_nonneg k).mp hz j
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  cases i with
  | zero => rw [h.first_eq, hx 0 (by omega)]
  | succ i =>
      have hs : prefixSum x i = 0 :=
        Finset.sum_eq_zero fun j hj => hx j (by have := Finset.mem_range.mp hj; omega)
      have he := h.step i
      change (if prefixSum x i = 0 then a (i + 1) = x (i + 1) else _) at he
      simp only [hs, ite_true] at he
      exact he.trans (hx _ hi)

private lemma sum_log_identity {x a : ℕ → ℝ} (h : FollowsLogRecurrence x a) (n : ℕ) :
    prefixSum x n = ∑ i ∈ Finset.range (n + 1), logContribution (a i) (a n) := by
  simp_rw [logContribution, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  change prefixSum x n =
    prefixSum a n * (1 + Real.log (a n)) - prefixSum (fun i => a i * Real.log (a i)) n
  induction n with
  | zero => simp [prefixSum, h.first_eq]; ring
  | succ n ih =>
      rw [prefixSum_succ x, ih, prefixSum_succ a, prefixSum_succ (fun i => a i * Real.log (a i))]
      have hs := h.step n
      change (if prefixSum x n = 0 then a (n + 1) = x (n + 1) else _) at hs
      split at hs
      · rename_i hz
        have ha : prefixSum a n = 0 :=
          Finset.sum_eq_zero fun i hi =>
            initial_iterates_zero h hz (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        rw [ha, hs]
        ring
      · obtain ⟨hpos, hnext, he⟩ := hs
        rw [he, Real.log_div hnext.ne' hpos.ne']
        change _ + (a (n + 1) + prefixSum a n * _) = _
        ring

private lemma iterate_pos_of_prefix_pos {x a : ℕ → ℝ} (h : FollowsLogRecurrence x a)
    {n : ℕ} (hx : 0 < prefixSum x n) : 0 < a n := by
  cases n with
  | zero => simpa [prefixSum, h.first_eq] using hx
  | succ n =>
      have hs := h.step n
      change (if prefixSum x n = 0 then a (n + 1) = x (n + 1) else _) at hs
      split at hs
      · rename_i hz
        rw [prefixSum_succ, hz, zero_add] at hx
        exact hs.symm ▸ hx
      · exact hs.2.1

private lemma logContribution_upper {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) :
    logContribution y t ≤ t := by
  obtain rfl | hy' := hy.eq_or_lt
  · simp [logContribution, ht.le]
  · have hh := Real.log_le_sub_one_of_pos (div_pos ht hy')
    rw [Real.log_div ht.ne' hy'.ne'] at hh
    calc
      logContribution y t = y + y * (Real.log t - Real.log y) := by unfold logContribution; ring
      _ ≤ y + y * (t / y - 1) := add_le_add (le_refl y) (mul_le_mul_of_nonneg_left hh hy)
      _ = t := by field_simp; ring

private lemma logContribution_lower {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) :
    2 * y - y ^ 2 / t ≤ logContribution y t := by
  obtain rfl | hy' := hy.eq_or_lt
  · simp [logContribution]
  · have hh := Real.log_le_sub_one_of_pos (div_pos hy' ht)
    rw [Real.log_div hy'.ne' ht.ne'] at hh
    have hh' : 1 - y / t ≤ Real.log t - Real.log y := by linarith
    calc
      2 * y - y ^ 2 / t = y + y * (1 - y / t) := by ring
      _ ≤ y + y * (Real.log t - Real.log y) := add_le_add (le_refl y)
        (mul_le_mul_of_nonneg_left hh' hy)
      _ = logContribution y t := by unfold logContribution; ring

private lemma logContribution_mono {y c t : ℝ} (hy : 0 ≤ y) (hc : 0 < c) (ht : c ≤ t) :
    logContribution y c ≤ logContribution y t := by
  unfold logContribution
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_log hc ht]) hy

private lemma eventual_domination {x a : ℕ → ℝ} {rate : ℝ}
    (h : FollowsLogRecurrence x a) (hrate : 0 < rate)
    (hav : Tendsto (fun n : ℕ => prefixSum x n / (n + 1 : ℝ)) atTop (𝓝 rate)) :
    ∀ᶠ n in atTop, prefixSum x n / (n + 1 : ℝ) ≤ a n := by
  filter_upwards [tendsto_const_nhds.eventually_lt hav hrate] with n hn
  have hd : 0 < (n + 1 : ℝ) := by positivity
  have ha := iterate_pos_of_prefix_pos h ((div_pos_iff_of_pos_right hd).mp hn)
  apply (div_le_iff₀ hd).mpr
  rw [sum_log_identity h n]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), a n :=
      Finset.sum_le_sum fun i _ => logContribution_upper (h.iterate_nonneg i) ha
    _ = a n * (n + 1 : ℝ) := by simp [nsmul_eq_mul, mul_comm]

private lemma quadratic_interval_lower {b c M y t : ℝ}
    (ht : 0 < t) (hcy : c ≤ y) (hyM : y ≤ M)
    (hc : b ≤ 2 * c - c ^ 2 / t) (hM : b ≤ 2 * M - M ^ 2 / t) :
    b ≤ 2 * y - y ^ 2 / t := by
  by_cases hyt : y ≤ t
  · apply hc.trans
    apply (mul_le_mul_iff_left₀ ht).mp
    simp only [sub_mul, div_mul_cancel₀ _ ht.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr hcy) (show 0 ≤ 2 * t - y - c by linarith)]
  · apply hM.trans
    apply (mul_le_mul_iff_left₀ ht).mp
    simp only [sub_mul, div_mul_cancel₀ _ ht.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr hyM) (show 0 ≤ M + y - 2 * t by linarith)]

private lemma eventually_not_of_tail_lower {x a : ℕ → ℝ} {rate t b : ℝ}
    (h : FollowsLogRecurrence x a)
    (hav : Tendsto (fun n : ℕ => prefixSum x n / (n + 1 : ℝ)) atTop (𝓝 rate))
    (ht : 0 < t) (hb : rate < b) (N : ℕ) (P : ℕ → Prop)
    (htP : ∀ n, P n → t ≤ a n)
    (hTail : ∀ n i, P n → N ≤ i → i ≤ n → b ≤ logContribution (a i) (a n)) :
    ∀ᶠ n in atTop, ¬P n := by
  let H : ℝ := ∑ i ∈ Finset.range N, logContribution (a i) t
  have hdiv : Tendsto (fun n : ℕ => (H - (N : ℝ) * b) / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have herr : Tendsto (fun n : ℕ => b + (H - (N : ℝ) * b) / (n + 1 : ℝ)) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).add hdiv
  filter_upwards [eventually_ge_atTop N, hav.eventually_lt herr hb] with n hn hlt hp
  have hsplit : n + 1 = N + (n + 1 - N) := by omega
  have hsum : H + ((n + 1 - N : ℕ) : ℝ) * b ≤ prefixSum x n := by
    rw [sum_log_identity h n, hsplit, Finset.sum_range_add]
    apply add_le_add
    · exact Finset.sum_le_sum fun i _ => logContribution_mono (h.iterate_nonneg i) ht (htP n hp)
    · calc
        _ = ∑ i ∈ Finset.range (n + 1 - N), b := by simp [nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i hi =>
          hTail n (N + i) hp (by omega) (by have := Finset.mem_range.mp hi; omega)
  have hcast : ((n + 1 - N : ℕ) : ℝ) = (n + 1 : ℝ) - (N : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    norm_cast
  rw [hcast] at hsum
  apply (not_le_of_gt hlt)
  have hd : 0 < (n + 1 : ℝ) := by positivity
  apply (le_div_iff₀ hd).mpr
  rw [add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma bounded_iterates {x a : ℕ → ℝ} {rate : ℝ}
    (h : FollowsLogRecurrence x a) (hrate : 0 < rate)
    (hav : Tendsto (fun n : ℕ => prefixSum x n / (n + 1 : ℝ)) atTop (𝓝 rate)) :
    ∃ M : ℝ, rate < M ∧ ∀ n, a n ≤ M := by
  let c := 3 * rate / 4
  let t := 2 * rate
  let b := 9 * rate / 8
  have hc : 0 < c := by dsimp [c]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hb : rate < b := by dsimp [b]; linarith
  have hct : b ≤ 2 * c - c ^ 2 / t := by
    apply (mul_le_mul_iff_left₀ ht).mp
    simp only [sub_mul, div_mul_cancel₀ _ ht.ne']
    dsimp [b, c, t]
    nlinarith [sq_nonneg rate]
  have hbt : b ≤ t := by dsimp [b, t]; linarith
  have hlow : ∀ᶠ i in atTop, c ≤ a i := by
    filter_upwards [eventual_domination h hrate hav,
      tendsto_const_nhds.eventually_lt hav (show c < rate by dsimp [c]; linarith)] with i hd hi
    exact hi.le.trans hd
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlow
  let record (n : ℕ) := t ≤ a n ∧ ∀ i ≤ n, a i ≤ a n
  have hNo : ∀ᶠ n in atTop, ¬record n := by
    apply eventually_not_of_tail_lower h hav ht hb N record (fun _ hn => hn.1)
    intro n i hn hi hin
    have hai := (hc.trans_le (hN i hi))
    by_cases hit : a i ≤ t
    · apply le_trans _ (logContribution_mono (h.iterate_nonneg i) ht hn.1)
      apply le_trans _ (logContribution_lower (h.iterate_nonneg i) ht)
      apply quadratic_interval_lower ht (hN i hi) hit hct
      rw [show 2 * t - t ^ 2 / t = t by field_simp; ring]
      exact hbt
    · have hlog := Real.log_le_log hai (hn.2 i hin)
      have hy := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + Real.log (a n) - Real.log (a i) by
        linarith) (h.iterate_nonneg i)
      dsimp [logContribution]
      linarith
  obtain ⟨K, hK⟩ := eventually_atTop.mp hNo
  let M := max t (∑ i ∈ Finset.range K, a i)
  have hMt : t ≤ M := le_max_left _ _
  have hsmall (i : ℕ) (hi : i < K) : a i ≤ M :=
    (Finset.single_le_sum (fun j _ => h.iterate_nonneg j) (Finset.mem_range.mpr hi)).trans
      (le_max_right _ _)
  refine ⟨M, by dsimp [t] at hMt; linarith, ?_⟩
  intro j
  by_contra! hj
  obtain ⟨i, hi, himax⟩ := Finset.exists_max_image (Finset.range (j + 1)) a
    ⟨j, Finset.mem_range.mpr (by omega)⟩
  have hji : a j ≤ a i := himax j (Finset.mem_range.mpr (by omega))
  have hKi : K ≤ i := by
    by_contra! hKi
    exact (not_le_of_gt hj) (hji.trans (hsmall i hKi))
  exact hK i hKi ⟨hMt.trans (hj.le.trans hji), fun k hk =>
    himax k (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))⟩

private lemma improve_iterate_bound {x a : ℕ → ℝ} {rate M : ℝ}
    (h : FollowsLogRecurrence x a) (hrate : 0 < rate) (hM : rate < M)
    (hav : Tendsto (fun n : ℕ => prefixSum x n / (n + 1 : ℝ)) atTop (𝓝 rate))
    (hupper : ∀ᶠ n in atTop, a n ≤ M) :
    ∀ᶠ n in atTop, a n ≤ (M + rate) / 2 := by
  let t := (M + rate) / 2
  have ht : 0 < t := by dsimp [t]; linarith
  have hpoly (z : ℝ) (hz : z = rate ∨ z = M) : rate < 2 * z - z ^ 2 / t := by
    apply (mul_lt_mul_iff_left₀ ht).mp
    simp only [sub_mul, div_mul_cancel₀ _ ht.ne']
    have hp := mul_pos hrate (sub_pos.mpr hM)
    rcases hz with rfl | rfl <;> dsimp [t] <;> nlinarith
  have hnear : ∀ᶠ z in 𝓝 rate, rate < 2 * z - z ^ 2 / t := by
    have htend : Tendsto (fun z : ℝ => 2 * z - z ^ 2 / t) (𝓝 rate)
        (𝓝 (2 * rate - rate ^ 2 / t)) := by
      exact (show Continuous fun z : ℝ => 2 * z - z ^ 2 / t by fun_prop).continuousAt
    exact tendsto_const_nhds.eventually_lt htend (hpoly rate (.inl rfl))
  have hleft : ∀ᶠ z in 𝓝[<] rate, z < rate := self_mem_nhdsWithin
  have hpos : ∀ᶠ z in 𝓝 rate, 0 < z :=
    tendsto_const_nhds.eventually_lt tendsto_id hrate
  obtain ⟨c, hcr, hc, hcp⟩ :=
    (hleft.and ((hpos.and hnear).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨b, hb, hmin⟩ := exists_between (lt_min hcp (hpoly M (.inr rfl)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hupper.and (show ∀ᶠ i in atTop, c ≤ a i from by
    filter_upwards [eventual_domination h hrate hav,
      tendsto_const_nhds.eventually_lt hav hcr] with i hi hci
    exact hci.le.trans hi))
  have hNo := eventually_not_of_tail_lower h hav ht hb N (fun n => t ≤ a n)
    (fun _ hn => hn) (by
      intro n i hn hi _
      apply le_trans _ (logContribution_mono (h.iterate_nonneg i) ht hn)
      apply le_trans _ (logContribution_lower (h.iterate_nonneg i) ht)
      exact quadratic_interval_lower ht (hN i hi).2 (hN i hi).1
        (hmin.le.trans (min_le_left _ _)) (hmin.le.trans (min_le_right _ _)))
  exact hNo.mono fun _ hn => (lt_of_not_ge hn).le

private lemma deterministic_convergence {x a : ℕ → ℝ} {rate : ℝ}
    (h : FollowsLogRecurrence x a) (hrate : 0 < rate)
    (hav : Tendsto (fun n : ℕ => prefixSum x n / (n + 1 : ℝ)) atTop (𝓝 rate)) :
    Tendsto a atTop (𝓝 rate) := by
  obtain ⟨M, hM, hall⟩ := bounded_iterates h hrate hav
  let bound (k : ℕ) := rate + (M - rate) * (1 / 2 : ℝ) ^ k
  have hbound : ∀ k, ∀ᶠ n in atTop, a n ≤ bound k := by
    intro k
    induction k with
    | zero => simpa [bound] using (Filter.Eventually.of_forall hall :
        ∀ᶠ n in atTop, a n ≤ M)
    | succ k ih =>
        have hp : rate < bound k := by
          have hp' := mul_pos (sub_pos.mpr hM) (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k)
          dsimp [bound]
          linarith
        have he : bound (k + 1) = (bound k + rate) / 2 := by unfold bound; rw [pow_succ]; ring
        rw [he]
        exact improve_iterate_bound h hrate hp hav ih
  have hbconv : Tendsto bound atTop (𝓝 rate) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    simpa [bound] using tendsto_const_nhds.add (tendsto_const_nhds.mul hp :
      Tendsto (fun k : ℕ => (M - rate) * (1 / 2 : ℝ) ^ k) atTop (𝓝 ((M - rate) * 0)))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventual_domination h hrate hav,
      tendsto_const_nhds.eventually_lt hav hb] with n hl hn
    exact hn.trans_le hl
  · intro b hb
    obtain ⟨k, hk⟩ := (hbconv.eventually_lt tendsto_const_nhds hb).exists
    exact (hbound k).mono fun _ hn => hn.trans_lt hk

private lemma poisson_mean (rate : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure rate) ∧
      (∫ n : ℕ, (n : ℝ) ∂poissonMeasure rate) = (rate : ℝ) := by
  let f (n : ℕ) : ℝ := Real.exp (-(rate : ℝ)) * (rate : ℝ) ^ n / (n.factorial : ℝ)
  let g (n : ℕ) : ℝ := (n : ℝ) * f n
  have hrec (n : ℕ) : g (n + 1) = (rate : ℝ) * f n := by
    dsimp [g, f]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hsumShift : HasSum (fun n => g (n + 1)) (rate : ℝ) := by
    simpa only [hrec, mul_one, f] using
      (hasSum_one_poissonMeasure rate).mul_left (rate : ℝ)
  have hsum := (hasSum_nat_add_iff (f := g) 1).mp hsumShift
  have hsum' : HasSum g (rate : ℝ) := by simpa [g] using hsum
  constructor
  · rw [integrable_poissonMeasure_iff]
    convert hsum'.summable using 1
    funext n
    simp [g, f, mul_comm]
  · rw [integral_poissonMeasure]
    simpa only [g, f, smul_eq_mul, mul_comm] using hsum'.tsum_eq

private lemma poisson_zero_observations {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℕ}
    (hlaw : ∀ n, HasLaw (X n) (poissonMeasure (0 : ℝ≥0)) μ) :
    ∀ᵐ ω ∂μ, ∀ n, X n ω = 0 := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  change μ ((X n) ⁻¹' ({0} : Set ℕ)ᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable (hlaw n).aemeasurable (by simp), (hlaw n).map_eq]
  rw [measure_compl (by simp) (measure_ne_top _ _), measure_univ]
  simp [poissonMeasure_singleton]

theorem OMA.solution : type_of% @OMA.S_mo_241558.main := by
  constructor
  · intro x a rate hr ha hx
    exact deterministic_convergence ha hr hx
  · intro Ω _ μ _ rate X a hind hlaw ha
    by_cases hr : rate = 0
    · subst rate
      filter_upwards [ha, poisson_zero_observations hlaw] with ω hω hz
      have hzero (n : ℕ) : a n ω = 0 :=
        initial_iterates_zero hω (n := n) (by simp [prefixSum, hz]) le_rfl
      simp [hzero]
    · let Y (n : ℕ) (ω : Ω) := (X n ω : ℝ)
      have hmeas : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
      have hm := poisson_mean rate
      have hInt : Integrable (Y 0) μ := by
        have hmapped : Integrable (Nat.cast : ℕ → ℝ) (μ.map (X 0)) := by
          rw [(hlaw 0).map_eq]
          exact hm.1
        exact (integrable_map_measure hmapped.aestronglyMeasurable (hlaw 0).aemeasurable).mp hmapped
      have hMean : (∫ ω, Y 0 ω ∂μ) = (rate : ℝ) := by
        change (∫ ω, (Nat.cast : ℕ → ℝ) (X 0 ω) ∂μ) = _
        rw [← integral_map (hlaw 0).aemeasurable hmeas.aestronglyMeasurable, (hlaw 0).map_eq]
        exact hm.2
      have hSLLN := strong_law_ae_real Y hInt
        (fun _ _ hij => (hind.indepFun hij).comp hmeas hmeas)
        (fun n => ((hlaw n).identDistrib (hlaw 0)).comp hmeas)
      filter_upwards [hSLLN, ha] with ω hω hrω
      apply deterministic_convergence hrω (by exact_mod_cast pos_of_ne_zero hr)
      have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
        tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
      simpa [prefixSum, Function.comp_def, Y, hMean] using hω.comp hshift
