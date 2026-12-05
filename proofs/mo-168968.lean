import OMAStatements.S_mo_168968


open MeasureTheory Filter Set Function
open scoped Topology ENNReal

noncomputable section

-- The maximum of zero and the first n partial sums along the orbit.
private def peak {Ω : Type*} (T : Ω → Ω) (d : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => max 0 (d x + peak T d n (T x))

private lemma peak_mono {Ω : Type*} (T : Ω → Ω) (d : Ω → ℝ) (n : ℕ) (x : Ω) :
    peak T d n x ≤ peak T d (n+1) x := by
  induction n generalizing x with
  | zero => exact le_max_left _ _
  | succ n ih => exact max_le_max_left 0 (add_le_add le_rfl (ih (T x)))

private lemma sum_le_peak {Ω : Type*} (T : Ω → Ω) (d : Ω → ℝ) (n : ℕ) (x : Ω) :
    birkhoffSum T d n x ≤ peak T d n x := by
  induction n generalizing x with
  | zero => simp [peak]
  | succ n ih =>
    rw [birkhoffSum_succ']
    exact (add_le_add le_rfl (ih (T x))).trans (le_max_right _ _)

private lemma maximal_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {d : Ω → ℝ} (hd : Measurable d)
    (hind : Integrable d μ) (hpos : ∀ x, ∃ n, 0 < birkhoffSum T d n x) :
    0 ≤ ∫ x, d x ∂μ := by
  let M := peak T d
  have hm (n : ℕ) : Measurable (M n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact measurable_const.max (hd.add (ih.comp hT.measurable))
  have hi (n : ℕ) : Integrable (M n) μ := by
    induction n with
    | zero => exact integrable_zero ..
    | succ n ih => simpa only [M,peak, Pi.add_apply, comp_apply,max_comm (0 : ℝ)] using (hind.add (hT.integrable_comp_of_integrable ih)).pos_part
  let e n := {x | 0 < M n x}
  have hem (n : ℕ) : MeasurableSet (e n) := measurableSet_lt measurable_const (hm n)
  have hmono : Monotone e := monotone_nat_of_le_succ fun n x hx => hx.trans_le (peak_mono T d n x)
  have hu : (⋃ n, e n) = univ := eq_univ_of_forall fun x => by
    obtain ⟨n,hn⟩ := hpos x
    exact mem_iUnion.mpr ⟨n,hn.trans_le (sum_le_peak _ _ _ _)⟩
  have he (n : ℕ) : 0 ≤ ∫ x in e (n+1), d x ∂μ := by
    have bound (x : Ω) : M (n+1) x - M (n+1) (T x) ≤ (e (n+1)).indicator d x := by
      have h0 : 0 ≤ M (n+1) x := le_max_left _ _
      have ht : 0 ≤ M (n+1) (T x) := le_max_left _ _
      by_cases h : x ∈ e (n+1)
      · rw [indicator_of_mem h]
        change 0 < max 0 (d x + M n (T x)) at h
        change max 0 (d x + M n (T x)) - M (n+1) (T x) ≤ _
        rw [max_eq_right (by simpa using (lt_max_iff.mp h).resolve_left (lt_irrefl _) |>.le : 0 ≤ d x + M n (T x))]
        exact sub_le_iff_le_add.mpr (add_le_add le_rfl (peak_mono T d n (T x)))
      · rw [indicator_of_notMem h]
        change ¬ 0 < M (n+1) x at h
        linarith
    have hh := integral_mono ((hi _).sub (hT.integrable_comp_of_integrable (hi (n+1))))
      (hind.indicator (hem (n+1))) bound
    have hmap : (∫ x, M (n+1) (T x) ∂μ) = ∫ x, M (n+1) x ∂μ := by
      rw [← integral_map hT.measurable.aemeasurable (hm _).aestronglyMeasurable, hT.map_eq]
    simp only [Pi.sub_apply] at hh
    rw [integral_sub (hi _) (hT.integrable_comp_of_integrable (hi (n+1))), Function.comp_def, hmap,sub_self, integral_indicator (hem _)] at hh
    exact hh
  have ht := tendsto_setIntegral_of_monotone hem hmono hind.integrableOn
  rw [hu,setIntegral_univ] at ht
  exact ge_of_tendsto ht (eventually_atTop.mpr ⟨1,fun n hn => by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact he m⟩)

private abbrev avg {Ω : Type*} (T : Ω → Ω) (f : Ω → ℝ) (x : Ω) (n : ℕ) :=
  birkhoffAverage ℝ T f n x
private abbrev upperAvg {Ω : Type*} (T : Ω → Ω) (f : Ω → ℝ) (x : Ω) :=
  limsup (avg T f x) atTop

private lemma avg_bounds {Ω : Type*} (T : Ω → Ω) {f : Ω → ℝ} (hb : ∀ x, |f x| ≤ 1)
    (x : Ω) (n : ℕ) : |avg T f x n| ≤ 1 := by
  cases n with
  | zero => simp [avg]
  | succ n =>
    simp only [avg,birkhoffAverage,birkhoffSum,smul_eq_mul,abs_mul,abs_inv]
    rw [inv_mul_le_iff₀ (by positivity)]
    calc
      |∑ i ∈ Finset.range (n+1), f (T^[i] x)| ≤ ∑ i ∈ Finset.range (n+1), |f (T^[i] x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (n+1), (1:ℝ) := Finset.sum_le_sum (fun i _ => hb _)
      _ = _ := by simp [abs_of_nonneg (show 0 ≤ (n:ℝ) + 1 by positivity)]

private lemma limsup_shift_aux {u v : ℕ → ℝ} (hu : ∀ n, |u n| ≤ 1) (hv : ∀ n, |v n| ≤ 1)
    (h : Tendsto (u-v) atTop (𝓝 0)) : limsup u atTop ≤ limsup v atTop := by
  let d := u-v
  have h₁ : IsBoundedUnder (· ≥ ·) atTop v := isBoundedUnder_of_eventually_ge
    (Eventually.of_forall fun n => (abs_le.mp (hv n)).1)
  have h₂ : IsBoundedUnder (· ≤ ·) atTop v := isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun n => (abs_le.mp (hv n)).2)
  have he : u = v + (u-v) := by abel
  conv_lhs => rw [he]
  simpa [h.limsup_eq] using limsup_add_le h₁ h₂ h.isBoundedUnder_ge.isCoboundedUnder_le h.isBoundedUnder_le

private lemma upper_bounds {Ω : Type*} (T : Ω → Ω) {f : Ω → ℝ} (hb : ∀ x, |f x| ≤ 1)
    (x : Ω) : |upperAvg T f x| ≤ 1 := by
  have lo := Eventually.of_forall (f := atTop) fun n => (abs_le.mp (avg_bounds T hb x n)).1
  have hi := Eventually.of_forall (f := atTop) fun n => (abs_le.mp (avg_bounds T hb x n)).2
  apply abs_le.mpr
  exact ⟨le_limsup_of_le (isBoundedUnder_of_eventually_le hi) (fun b hb => (lo.and hb).exists.elim
    (fun _ hh => hh.1.trans hh.2)),limsup_le_of_le (isBoundedUnder_of_eventually_ge lo).isCoboundedUnder_le hi⟩

private lemma upper_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) : Measurable (upperAvg T f) ∧ Integrable (upperAvg T f) μ := by
  have hm : Measurable (upperAvg T f) := by
    apply Measurable.limsup
    intro n
    unfold avg birkhoffAverage birkhoffSum
    apply Measurable.const_mul
    exact Finset.measurable_fun_sum _ fun i _ => hf.comp (hT.measurable.iterate i)
  exact ⟨hm,Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall (upper_bounds T hb))⟩

private lemma upper_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) : (∫ x, upperAvg T f x ∂μ) ≤ ∫ x, f x ∂μ := by
  let U := upperAvg T f
  have hfi := Integrable.of_bound (μ := μ) hf.aestronglyMeasurable 1 (Eventually.of_forall hb)
  obtain ⟨hUm,hUi⟩ := upper_integrable hT hf hb
  have hbounded : Bornology.IsBounded (range f) := Metric.isBounded_range_iff.mpr ⟨2,fun x y => by
    rw [Real.dist_eq]
    linarith [abs_sub (f x) (f y),hb x,hb y]⟩
  have hinv (x : Ω) : U (T x) = U x := by
    have ht := tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hbounded T x
    refine le_antisymm (limsup_shift_aux (avg_bounds T hb (T x)) (avg_bounds T hb x) ht) ?_
    apply limsup_shift_aux (avg_bounds T hb x) (avg_bounds T hb (T x))
    change Tendsto (fun n => avg T f x n - avg T f (T x) n) atTop (𝓝 0)
    simpa [avg, neg_sub] using ht.neg
  apply le_of_forall_pos_le_add
  intro ε hε
  let d := fun x => f x - U x + ε
  have hdi : Integrable d μ := (hfi.sub hUi).add (integrable_const ε)
  have hdm : Measurable d := (hf.sub hUm).add_const ε
  have hpos (x : Ω) : ∃ n, 0 < birkhoffSum T d n x := by
    have hlo := Eventually.of_forall (f := atTop) fun n => (abs_le.mp (avg_bounds T hb x n)).1
    have hfreq : ∃ᶠ n in atTop, U x-ε < avg T f x n :=
      frequently_lt_of_lt_limsup (isBoundedUnder_of_eventually_ge hlo).isCoboundedUnder_le (by linarith)
    obtain ⟨n,hn,havg⟩ := ((eventually_gt_atTop 0).and_frequently hfreq).exists
    have hiter (i : ℕ) : U (T^[i] x) = U x := by
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply',hinv,ih]
    have hsum : birkhoffSum T d n x = birkhoffSum T f n x - n*U x + n*ε := by
      simp [birkhoffSum,d,hiter,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    refine ⟨n,?_⟩
    rw [hsum]
    change U x - ε < (n : ℝ)⁻¹ * birkhoffSum T f n x at havg
    rw [← div_eq_inv_mul,lt_div_iff₀ (by positivity)] at havg
    linarith
  have h := maximal_pos hT hdm hdi hpos
  change 0 ≤ ∫ x, (f x - U x) + ε ∂μ at h
  have hsub : Integrable (fun x => f x - U x) μ := hfi.sub hUi
  rw [integral_add hsub (integrable_const ε),integral_sub hfi (show Integrable U μ from hUi)] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  change (∫ x, U x ∂μ) ≤ _
  linarith

private lemma bounded_ergodic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    ∀ᵐ x ∂μ, ∃ l, Tendsto (avg T f x) atTop (𝓝 l) := by
  let U := upperAvg T f
  let V := upperAvg T (-f)
  have hb' : ∀ x, |(-f) x| ≤ 1 := fun x => by simpa using hb x
  have hu := upper_integral_le hT hf hb
  have hv := upper_integral_le hT hf.neg hb'
  obtain ⟨_,hui⟩ := upper_integrable hT hf hb
  obtain ⟨_,hvi⟩ := upper_integrable hT hf.neg hb'
  have hi (x : Ω) := isBoundedUnder_of_eventually_le (f := atTop)
    (Eventually.of_forall fun n => (abs_le.mp (avg_bounds T hb x n)).2)
  have hj (x : Ω) := isBoundedUnder_of_eventually_le (f := atTop)
    (Eventually.of_forall fun n => (abs_le.mp (avg_bounds T hb' x n)).2)
  have pos (x : Ω) : 0 ≤ U x + V x := by
    by_contra! hn
    have hu' := eventually_lt_of_limsup_lt (show U x < (U x - V x)/2 by linarith) (hi x)
    have hv' := eventually_lt_of_limsup_lt (show V x < -(U x - V x)/2 by linarith) (hj x)
    obtain ⟨n,hn1,hn2⟩ := (hu'.and hv').exists
    simp only [avg,birkhoffAverage_neg,Pi.neg_apply] at hn1 hn2
    linarith
  have heq : (fun x => U x + V x) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall pos) (hui.add hvi)).mp
    apply le_antisymm _ (integral_nonneg pos)
    rw [integral_add hui hvi]
    change (∫ x, V x ∂μ) ≤ ∫ x, - f x ∂μ at hv
    rw [integral_neg] at hv
    linarith
  filter_upwards [heq] with x hx
  change U x + V x = 0 at hx
  refine ⟨U x,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    have hh := eventually_lt_of_limsup_lt (show V x < -a by linarith) (hj x)
    simpa [avg,birkhoffAverage_neg] using hh
  · exact fun b hb => eventually_lt_of_limsup_lt hb (hi x)


-- A fourth-moment estimate for bounded martingale differences.
private lemma mart_four {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : ℕ → MeasurableSpace Ω} {D : ℕ → Ω → ℝ}
    (hH : ∀ n, H n ≤ m) (monoH : Monotone H)
    (measD : ∀ n, Measurable[H (n+1)] (D n))
    (bddD : ∀ n, ∀ᵐ x ∂μ, |D n x| ≤ 1) (cen : ∀ n, μ[D n | H n] =ᵐ[μ] 0) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, D i x) / n) atTop (𝓝 0) := by
  let S (n : ℕ) (x : Ω) := ∑ i ∈ Finset.range n, D i x
  have step (n : ℕ) (x : Ω) : S (n+1) x = S n x + D n x := Finset.sum_range_succ _ _
  have mS (n : ℕ) : Measurable[H n] (S n) := Finset.measurable_fun_sum _ fun i hi =>
    (measD i).mono (monoH (Finset.mem_range.mp hi)) le_rfl
  have mD (n : ℕ) := (measD n).mono (hH (n+1)) le_rfl
  have mS' (n : ℕ) := (mS n).mono (hH n) le_rfl
  have bS (n : ℕ) : ∀ᵐ x ∂μ, |S n x| ≤ n := by
    filter_upwards [ae_all_iff.mpr bddD] with x hx
    calc
      _ ≤ ∑ i ∈ Finset.range n, |D i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, (1:ℝ) := Finset.sum_le_sum (fun i _ => hx i)
      _ = _ := by simp
  have iD (n : ℕ) : Integrable (D n) μ := Integrable.of_bound (mD n).aestronglyMeasurable 1 (bddD n)
  have iS (n p : ℕ) : Integrable (fun x => S n x ^ p) μ := by
    apply Integrable.of_bound ((mS' n).pow_const p).aestronglyMeasurable ((n:ℝ)^p)
    filter_upwards [bS n] with x hx
    simpa [Real.norm_eq_abs,abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hx p
  have iSD (n p : ℕ) : Integrable (fun x => S n x ^ p * D n x) μ :=
    (iS n p).mul_bdd (mD n).aestronglyMeasurable (bddD n)
  have cross (n p : ℕ) : (∫ x, S n x ^ p * D n x ∂μ) = 0 := by
    let f := fun x => S n x ^ p
    have hh := condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := H n) (f := f) (g := D n)
      ((mS n).pow_const p).stronglyMeasurable (iSD n p) (iD n)
    have hz : μ[f * D n | H n] =ᵐ[μ] 0 := by
      filter_upwards [hh,cen n] with x hx hzero
      simpa only [Pi.mul_apply,hzero,Pi.zero_apply,mul_zero] using hx
    calc
      _ = ∫ x, μ[f * D n | H n] x ∂μ := (integral_condExp (hH n)).symm
      _ = ∫ _ : Ω, (0 : ℝ) ∂μ := integral_congr_ae hz
      _ = 0 := by simp
  have two (n : ℕ) : (∫ x, S n x ^ 2 ∂μ) ≤ n := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      have hc := (iSD n 1).const_mul 2
      have hb : ∀ᵐ x ∂μ, S (n+1) x ^ 2 ≤ S n x ^ 2 + 2*(S n x ^ 1 * D n x) + 1 := by
        filter_upwards [bddD n] with x hx
        rw [step,pow_one]
        have hsq := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
        nlinarith
      have hi := integral_mono_ae (iS (n+1) 2) (((iS n 2).add hc).add (integrable_const (1:ℝ))) hb
      simp only [Pi.add_apply] at hi
      have hsc : Integrable (fun x => S n x ^ 2 + 2*(S n x ^ 1 * D n x)) μ := (iS n 2).add hc
      rw [integral_add hsc (integrable_const (1:ℝ))] at hi
      rw [integral_add (iS n 2) hc, integral_const_mul,cross] at hi
      simp only [mul_zero,add_zero,integral_const,probReal_univ,one_smul] at hi
      push_cast
      linarith
  have four (n : ℕ) : (∫ x, S n x ^ 4 ∂μ) ≤ 6*(n:ℝ)^2 := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      let g := fun x => S n x ^ 4 + 4*(S n x ^ 3 * D n x) + 6*S n x ^ 2
      have hc := (iSD n 3).const_mul 4
      have hs := (iS n 2).const_mul 6
      have ig : Integrable g μ := ((iS n 4).add hc).add hs
      have hb : ∀ᵐ x ∂μ, S (n+1) x ^ 4 ≤ g x + (4*(n:ℝ) + 1) := by
        filter_upwards [bddD n,bS n] with x hd hsn
        rw [step]
        dsimp [g]
        have h2 : D n x ^ 2 ≤ 1 := by simpa using sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2
        have h4 : D n x ^ 4 ≤ 1 := by simpa [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) h2 2
        have h3 : |S n x * D n x ^ 3| ≤ n := by
          rw [abs_mul,abs_pow]
          simpa using mul_le_mul hsn (pow_le_pow_left₀ (abs_nonneg _) hd 3) (by positivity) (by positivity)
        have hmix := mul_le_mul_of_nonneg_left h2 (sq_nonneg (S n x))
        nlinarith [le_abs_self (S n x * D n x ^ 3)]
      have hi := integral_mono_ae (iS (n+1) 4) (ig.add (integrable_const (4*(n:ℝ)+1))) hb
      change (∫ x, S (n+1) x ^ 4 ∂μ) ≤ ∫ x, g x + (4*(n:ℝ)+1) ∂μ at hi
      rw [integral_add ig (integrable_const _)] at hi
      dsimp only [g] at hi
      have hsc : Integrable (fun x => S n x ^ 4 + 4*(S n x ^ 3 * D n x)) μ := (iS n 4).add hc
      rw [integral_add hsc hs] at hi
      rw [integral_add (iS n 4) hc, integral_const_mul, cross,integral_const_mul] at hi
      simp only [integral_const,probReal_univ,one_smul,mul_zero,add_zero] at hi
      push_cast
      nlinarith [two n]
  let F (n : ℕ) (x : Ω) := (S n x / (n : ℝ))^4
  have im (n : ℕ) : Integrable (F n) μ := by simpa [F,div_pow] using (iS n 4).div_const ((n:ℝ)^4)
  have nn (n : ℕ) (x : Ω) : 0 ≤ F n x := by dsimp [F]; positivity
  have hi (n : ℕ) : (∫ x, F n x ∂μ) ≤ 6 * (1 / (n:ℝ)^2) := by
    rcases n with _ | n
    · simp [F]
    · simp only [F,div_pow,integral_div]
      calc
        _ ≤ 6 * ((n+1:ℕ):ℝ)^2 / ((n+1:ℕ):ℝ)^4 := div_le_div_of_nonneg_right (four _) (by positivity)
        _ = _ := by field_simp <;> ring
  have hsum := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (6:ℝ)).of_nonneg_of_le
    (fun n => integral_nonneg (nn n)) hi
  let K (n : ℕ) (x : Ω) := ENNReal.ofReal (F n x)
  have km (n : ℕ) : Measurable (K n) := by dsimp [K,F]; fun_prop (disch := exact mS' _)
  have fint : (∫⁻ x, ∑' n, K n x ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (km n).aemeasurable)]
    simp only [K,← ofReal_integral_eq_lintegral_ofReal (im _) (Eventually.of_forall (nn _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (nn n)) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum km) fint] with x hx
  have hsumx : Summable (fun n => F n x) := by
    have h := ENNReal.tsum_coe_ne_top_iff_summable.mp (show ∑' n, ((F n x).toNNReal : ℝ≥0∞) ≠ ∞ from hx.ne)
    simpa only [Real.coe_toNNReal _ (nn _ _)] using NNReal.summable_coe.mpr h
  have lim := hsumx.tendsto_atTop_zero
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [lim.eventually_lt_const (show 0 < ε ^ 4 by positivity)] with n hn
  rw [Real.dist_eq,sub_zero]
  apply lt_of_not_ge
  intro he
  have hh := pow_le_pow_left₀ hε.le he 4
  rw [← abs_pow, abs_of_nonneg (nn n x)] at hh
  exact hn.not_ge hh
open OMA.S_mo_168968

private lemma obs_bound (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] (k : ℕ) :
    observed X Y k ≤ (inferInstance : MeasurableSpace (ℤ → X × Y)) := by
  apply sup_le
  · apply iSup_le
    intro i
    exact (measurable_fst.comp (measurable_pi_apply _)).comap_le
  · apply iSup_le
    intro i
    exact (measurable_snd.comp (measurable_pi_apply _)).comap_le

private lemma obs_mono (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :
    Monotone (observed X Y) := by
  intro j k hj
  apply sup_le
  · apply iSup_le
    intro i
    exact le_sup_of_le_left (le_iSup_of_le (⟨i.val,by omega⟩ : Fin (2*k+1)) le_rfl)
  · apply iSup_le
    intro i
    exact le_sup_of_le_right (le_iSup_of_le (⟨i.val,by omega⟩ : Fin (k+1)) le_rfl)

private lemma hit_m {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    (a : X) (k : ℕ) : Measurable[observed X Y (k+1)] (hit (Y:=Y) a k) := by
  unfold hit
  apply Measurable.indicator measurable_const
  let j : Fin (2*(k+1)+1) := ⟨2*k+1,by omega⟩
  have hproj : @Measurable _ _ (observed X Y (k+1)) _ (fun ω : ℤ → X × Y => (ω (j.val:ℤ)).1) :=
    Measurable.of_comap_le (le_sup_of_le_left (le_iSup_of_le j le_rfl))
  have hi : (j.val:ℤ) = 2*(k:ℤ)+1 := by simp [j]
  rw [← hi]
  exact (measurableSet_singleton a).preimage hproj

theorem OMA.solution : type_of% @OMA.S_mo_168968.main := by
  classical
  intro X Y _ _ _ _ _ _ μ _ hshift _ a
  let H (i : ℕ) := observed X Y (i+1)
  let Z (i : ℕ) := hit (Y:=Y) a (i+1)
  let b (i : ℕ) := μ[Z i | H i]
  let D (i : ℕ) := Z i - b i
  have mZ (i : ℕ) : Measurable[H (i+1)] (Z i) := hit_m a _
  have mZ' (i : ℕ) : Measurable (Z i) := (mZ i).mono (obs_bound X Y _) le_rfl
  have z01 (i : ℕ) (ω : ℤ → X × Y) : Z i ω = 0 ∨ Z i ω = 1 := by
    simp only [Z,hit,indicator_apply]
    split <;> simp
  have iz (i : ℕ) : Integrable (Z i) μ := Integrable.of_bound (mZ' i).aestronglyMeasurable 1
    (Eventually.of_forall fun x => (z01 i x).elim (fun h => by simp [h]) (fun h => by simp [h]))
  have mb (i : ℕ) : StronglyMeasurable[H i] (b i) := stronglyMeasurable_condExp
  have hm : Monotone H := fun _ _ h => obs_mono X Y (Nat.add_le_add_right h 1)
  have err := mart_four (μ:=μ) (H:=H) (D:=D) (fun n => obs_bound X Y _) hm
    (fun i => (mZ i).sub ((mb i).measurable.mono (hm (Nat.le_succ _)) le_rfl))
    (by
      intro i
      have lo := condExp_nonneg (μ:=μ) (m:=H i) (f:=Z i)
        (Eventually.of_forall fun x => (z01 i x).elim (fun h => by simp [h]) (fun h => by simp [h]))
      have hi := condExp_mono (m:=H i) (iz i) (integrable_const (1:ℝ))
        (Eventually.of_forall fun x => (z01 i x).elim (fun h => by simp [h]) (fun h => by simp [h]))
      rw [condExp_const (obs_bound X Y _) 1] at hi
      filter_upwards [lo,hi] with x hl hu
      change 0 ≤ b i x at hl
      change b i x ≤ 1 at hu
      change |Z i x - b i x| ≤ 1
      rcases z01 i x with hz | hz <;> rw [hz,abs_le] <;> constructor <;> linarith)
    (by
      intro i
      have he := condExp_sub (iz i) (integrable_condExp (μ:=μ) (m:=H i) (f:=Z i)) (H i)
      have hb : μ[b i | H i] = b i := condExp_of_stronglyMeasurable (obs_bound X Y _) (mb i) integrable_condExp
      change μ[D i | H i] =ᵐ[μ] b i - μ[b i | H i] at he
      rwa [hb,sub_self] at he)
  let T (ω : ℤ → X × Y) (i : ℤ) := ω (i+2)
  have hT : MeasurePreserving T μ μ := by
    convert hshift.comp hshift using 1
    funext x i
    change x (i+2) = x (i+1+1)
    congr 1 <;> ring
  have erg := bounded_ergodic hT (mZ' 0) (fun x => (z01 0 x).elim (fun h => by simp [h]) (fun h => by simp [h]))
  have hit_iter (n : ℕ) (ω : ℤ → X × Y) : Z 0 (T^[n] ω) = Z n ω := by
    have iter (n : ℕ) (i : ℤ) : T^[n] ω i = ω (i + 2*(n:ℤ)) := by
      induction n generalizing i with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply']
        change T^[n] ω (i+2) = _
        rw [ih]
        congr 1
        push_cast
        ring
    simp [Z,hit,indicator_apply,iter]
    congr 1 <;> ring_nf
  filter_upwards [erg,err] with x ⟨l,hl⟩ he
  refine ⟨l,?_⟩
  have hh := hl.sub he
  rw [sub_zero] at hh
  apply hh.congr
  intro n
  change avg T (Z 0) x n - (∑ i ∈ Finset.range n, D i x) / n =
    (∑ k ∈ Finset.Icc 1 n, μ[hit (Y:=Y) a k | observed X Y k] x) / n
  simp only [avg,birkhoffAverage,birkhoffSum,smul_eq_mul,hit_iter,← div_eq_inv_mul,
    D,Pi.sub_apply,Finset.sum_sub_distrib,← sub_div,sub_sub_cancel]
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
  simp [b,Z,H,Nat.add_comm]
