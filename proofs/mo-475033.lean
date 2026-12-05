import OMAStatements.S_mo_475033

namespace OMA.P_mo_475033

open MeasureTheory ENNReal

private lemma aestronglyMeasurable_caratheodory {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : E → ℝ → ℝ} (hfc : ∀ᵐ x ∂μ, Continuous (f x))
    (hfm : ∀ r : ℝ, AEStronglyMeasurable (fun x => f x r) μ)
    {g : E → ℝ} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x => f x (g x)) μ := by
  let g' : E → ℝ := hg.mk g
  have hg'_meas : Measurable g' := hg.stronglyMeasurable_mk.measurable
  let c : ℕ → ℤ → ℝ := fun n k => (k : ℝ) / (2 : ℝ) ^ n
  let K : ℕ → Finset ℤ := fun n => Finset.Icc (-(n : ℤ) * 2 ^ n) ((n : ℤ) * 2 ^ n)
  let A : ℕ → ℤ → Set E := fun n k => {x | c n k ≤ g' x ∧ g' x < c n (k + 1)}
  have hA : ∀ n k, MeasurableSet (A n k) := fun n k =>
    (measurableSet_le measurable_const hg'_meas).inter (measurableSet_lt hg'_meas measurable_const)
  let F : ℕ → E → ℝ := fun n x => ∑ k ∈ K n, (A n k).indicator (fun y => f y (c n k)) x
  have hF : ∀ n, AEStronglyMeasurable (F n) μ := fun n =>
    Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hfm (c n k)).indicator (hA n k)
  have htend : ∀ᵐ x ∂μ, Filter.Tendsto (fun n => F n x) Filter.atTop (nhds (f x (g' x))) := by
    filter_upwards [hfc] with x hx_cont
    obtain ⟨N, hN⟩ := exists_nat_gt |g' x|
    have hEq : ∀ n, N ≤ n → F n x = f x (c n ⌊(2 : ℝ) ^ n * g' x⌋) := by
      intro n hn
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlt_abs : |g' x| < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      obtain ⟨hneg_lt, hpos_lt⟩ := abs_lt.mp hlt_abs
      let k : ℤ := ⌊(2 : ℝ) ^ n * g' x⌋
      have hk_mem : k ∈ K n := by
        rw [Finset.mem_Icc]
        refine ⟨Int.le_floor.mpr ?_, ?_⟩
        · push_cast
          nlinarith
        · have h1 : (k : ℝ) ≤ (2 : ℝ) ^ n * g' x := Int.floor_le _
          have h2 : (2 : ℝ) ^ n * g' x < ((n : ℤ) * 2 ^ n : ℤ) := by
            push_cast
            nlinarith
          exact le_of_lt (Int.cast_lt.mp (lt_of_le_of_lt h1 h2))
      have hx_in : x ∈ A n k := by
        refine ⟨(div_le_iff₀ hpos2).mpr ?_, (lt_div_iff₀ hpos2).mpr ?_⟩
        · rw [mul_comm]; exact Int.floor_le _
        · dsimp only [k]; rw [mul_comm]; push_cast; exact Int.lt_floor_add_one ((2 : ℝ) ^ n * g' x)
      have hx_uniq : ∀ k' ∈ K n, k' ≠ k → x ∉ A n k' := by
        intro k' _ hne hmem
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : k' + 1 ≤ k := hlt
          have hcle : c n (k' + 1) ≤ c n k := by
            apply div_le_div_of_nonneg_right _ hpos2.le
            exact_mod_cast hle
          linarith [hmem.2, hx_in.1]
        · have hle : k + 1 ≤ k' := hgt
          have hcle : c n (k + 1) ≤ c n k' := by
            apply div_le_div_of_nonneg_right _ hpos2.le
            exact_mod_cast hle
          linarith [hx_in.2, hmem.1]
      dsimp [F]
      rw [Finset.sum_eq_single k (fun k' hk' hne => Set.indicator_of_notMem (hx_uniq k' hk' hne) _)
        (fun h => absurd hk_mem h)]
      exact Set.indicator_of_mem hx_in _
    have happrox : Filter.Tendsto (fun n => c n ⌊(2 : ℝ) ^ n * g' x⌋) Filter.atTop (nhds (g' x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h1 : (⌊(2 : ℝ) ^ n * g' x⌋ : ℝ) ≤ (2 : ℝ) ^ n * g' x := Int.floor_le _
      have h2 : (2 : ℝ) ^ n * g' x < (⌊(2 : ℝ) ^ n * g' x⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hc1 : c n ⌊(2 : ℝ) ^ n * g' x⌋ ≤ g' x := (div_le_iff₀ hpos2).mpr (by linarith)
      have hc2 : g' x - c n ⌊(2 : ℝ) ^ n * g' x⌋ < (1 / 2 : ℝ) ^ n := by
        dsimp only [c]
        rw [one_div, inv_pow, ← one_div, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hpos2]
        linarith
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hc1)]
      exact hc2.le
    have hcomp : Filter.Tendsto (fun n => f x (c n ⌊(2 : ℝ) ^ n * g' x⌋)) Filter.atTop (nhds (f x (g' x))) :=
      (hx_cont.tendsto (g' x)).comp happrox
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    exact (hEq n hn).symm
  have hmeas_g' : AEStronglyMeasurable (fun x => f x (g' x)) μ :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop hF htend
  refine hmeas_g'.congr ?_
  filter_upwards [hg.ae_eq_mk] with x hx
  simp [g', hx]

private lemma rat_approx_in_Icc {q : ℚ} (hq : (0 : ℚ) ≤ q) {s δ : ℝ}
    (hs0 : 0 ≤ s) (hsq : s ≤ (q : ℝ)) (hδ : 0 < δ) :
    ∃ r : ℚ, (0 : ℚ) ≤ r ∧ r ≤ q ∧ |((r : ℝ) - s)| < δ := by
  by_cases hs : s = 0
  · refine ⟨0, le_rfl, hq, ?_⟩
    simpa [hs] using hδ
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    have hlt : max (0 : ℝ) (s - δ) < s := max_lt hs_pos (by linarith)
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn hlt
    have hr0 : (0 : ℚ) ≤ r := by
      exact_mod_cast le_of_lt (lt_of_le_of_lt (le_max_left _ _) h1)
    have hrq : r ≤ q := by
      exact_mod_cast le_of_lt (lt_of_lt_of_le h2 hsq)
    refine ⟨r, hr0, hrq, ?_⟩
    have h3 : s - δ < (r : ℝ) := lt_of_le_of_lt (le_max_right _ _) h1
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h2)]
    linarith

private lemma continuous_ennreal_le_iSup_of_mem {φ : ℝ → ℝ} (hcont : Continuous φ)
    {q : ℚ} (hq0 : (0 : ℚ) ≤ q) (hq1 : q ≤ 1)
    {g : {r : ℚ // (0 : ℚ) ≤ r ∧ r ≤ 1} → ℝ≥0∞}
    (hg : ∀ r, g r = ENNReal.ofReal |φ (r.1 : ℝ)|)
    {s : ℝ} (hs0 : 0 ≤ s) (hsq : s ≤ (q : ℝ)) :
    ENNReal.ofReal |φ s| ≤ ⨆ r : {r : {r : ℚ // (0 : ℚ) ≤ r ∧ r ≤ 1} // r.1 ≤ q}, g r.1 := by
  let M : ℝ≥0∞ := ⨆ r : {r : {r : ℚ // (0 : ℚ) ≤ r ∧ r ≤ 1} // r.1 ≤ q}, g r.1
  by_contra hlt
  rw [not_le] at hlt
  have hM_top : M < ⊤ := lt_of_lt_of_le hlt le_top
  have hM_real : (M.toReal) < |φ s| := by
    have h1 : ENNReal.ofReal (M.toReal) = M := ENNReal.ofReal_toReal hM_top.ne
    change M < ENNReal.ofReal |φ s| at hlt
    rw [← h1] at hlt
    by_contra hle
    rw [not_lt] at hle
    exact hlt.not_ge (ENNReal.ofReal_le_ofReal hle)
  let ε : ℝ := (|φ s| - M.toReal) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hcont.abs.continuousAt ε hε
  obtain ⟨r, hr0, hrq, hrs⟩ := rat_approx_in_Icc hq0 hs0 hsq hδ
  have hr1 : r ≤ 1 := le_trans hrq hq1
  let r' : {r : ℚ // (0 : ℚ) ≤ r ∧ r ≤ 1} := ⟨r, hr0, hr1⟩
  have hle_M : g r' ≤ M := le_iSup (fun x : {r : {r : ℚ // (0 : ℚ) ≤ r ∧ r ≤ 1} // r.1 ≤ q} => g x.1) ⟨r', hrq⟩
  rw [hg r'] at hle_M
  have hle_real : |φ (r : ℝ)| ≤ M.toReal :=
    ENNReal.ofReal_le_iff_le_toReal hM_top.ne |>.mp hle_M
  have hdist := hδ_cont (by simpa [Real.dist_eq] using hrs)
  rw [Real.dist_eq] at hdist
  have habs : |φ s| - |φ (r : ℝ)| < ε := (abs_sub_lt_iff.mp hdist).2
  dsimp only [ε] at habs
  linarith

private lemma exists_sup_integrable (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (hfc : ∀ᵐ x ∂(volume.restrict Ω), Continuous (f x))
    (hfm : ∀ r : ℝ, AEStronglyMeasurable (fun x => f x r) (volume.restrict Ω))
    (hNem : ∀ w : EuclideanSpace ℝ (Fin N) → ℝ,
      MemLp w p (volume.restrict Ω) → Integrable (fun x => f x (w x)) (volume.restrict Ω))
    (u v : EuclideanSpace ℝ (Fin N) → ℝ)
    (hu : MemLp u p (volume.restrict Ω)) (hv : MemLp v p (volume.restrict Ω)) :
    Integrable (fun x => ⨆ t ∈ Set.Icc (0 : ℝ) 1, |f x (u x + t * v x)|)
      (volume.restrict Ω) := by
  let μ := volume.restrict Ω
  let u' := hu.aestronglyMeasurable.mk u
  let v' := hv.aestronglyMeasurable.mk v
  have hu'_meas : Measurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hv'_meas : Measurable v' := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let D := {r : ℚ // (0 : ℚ) ≤ r ∧ r ≤ 1}
  have hΦ_meas : ∀ r : D,
      AEStronglyMeasurable (fun x => ENNReal.ofReal |f x (u' x + (r.1 : ℝ) * v' x)|) μ := by
    intro r
    have hg : AEStronglyMeasurable (fun x => u' x + (r.1 : ℝ) * v' x) μ :=
      (hu'_meas.add (measurable_const.mul hv'_meas)).aestronglyMeasurable
    exact (continuous_abs.comp_aestronglyMeasurable
      (aestronglyMeasurable_caratheodory hfc hfm hg)).aemeasurable.ennreal_ofReal.aestronglyMeasurable
  choose H hH_sm hH_ae using fun r : D => (hΦ_meas r).aemeasurable
  have hH_meas : ∀ r : D, Measurable (H r) := fun r => (hH_sm r)
  let M₀ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x => ⨆ r : D, H r x
  have hM₀_meas : Measurable M₀ := Measurable.iSup hH_meas
  let A : ℚ → Set (EuclideanSpace ℝ (Fin N)) := fun q =>
    if q < 0 then ∅
    else if 1 ≤ q then Set.univ
    else {x | (⨆ r : {r : D // r.1 ≤ q}, H r.1 x) = M₀ x}
  have hA_meas : ∀ q : ℚ, MeasurableSet (A q) := by
    intro q
    dsimp [A]
    split_ifs
    · exact MeasurableSet.empty
    · exact MeasurableSet.univ
    · exact measurableSet_eq_fun (Measurable.iSup fun r => hH_meas r.1) hM₀_meas
  have hA_mono : ∀ q₁ q₂ : ℚ, q₁ ≤ q₂ → A q₁ ⊆ A q₂ := by
    intro q₁ q₂ hle x hx
    by_cases hq₁0 : q₁ < 0
    · simp [A, hq₁0] at hx
    · by_cases hq₁1 : 1 ≤ q₁
      · have hq₂0 : ¬ q₂ < 0 := not_lt_of_ge (le_trans (by norm_num) (le_trans hq₁1 hle))
        have hq₂1 : 1 ≤ q₂ := le_trans hq₁1 hle
        simp [A, hq₂0, hq₂1]
      · by_cases hq₂0 : q₂ < 0
        · exact absurd (lt_of_le_of_lt (le_of_not_gt hq₁0) (lt_of_le_of_lt hle hq₂0)) (lt_irrefl _)
        · by_cases hq₂1 : 1 ≤ q₂
          · simp [A, hq₂0, hq₂1]
          · simp only [A, hq₁0, hq₁1, hq₂0, hq₂1, ↓reduceIte, Set.mem_ofPred_eq] at hx ⊢
            have hsup1 : (⨆ r : {r : D // r.1 ≤ q₁}, H r.1 x) ≤
                ⨆ r : {r : D // r.1 ≤ q₂}, H r.1 x :=
              iSup_le fun r => le_iSup (fun r' : {r : D // r.1 ≤ q₂} => H r'.1 x)
                ⟨r.1, le_trans r.2 hle⟩
            have hsup2 : (⨆ r : {r : D // r.1 ≤ q₂}, H r.1 x) ≤ M₀ x :=
              iSup_le fun r => le_iSup (fun r' : D => H r' x) r.1
            exact le_antisymm hsup2 (hx ▸ hsup1)
  let t : EuclideanSpace ℝ (Fin N) → ℝ := fun x =>
    sInf ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | x ∈ A q})
  have ht_nonempty : ∀ x, ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | x ∈ A q}).Nonempty := by
    intro x
    refine ⟨(1 : ℚ), 1, ?_, rfl⟩
    simp [A]
  have ht_lb : ∀ x, ∀ y ∈ (fun q : ℚ => (q : ℝ)) '' {q : ℚ | x ∈ A q}, (0 : ℝ) ≤ y := by
    intro x y hy
    rcases hy with ⟨q, hq, rfl⟩
    dsimp [A] at hq
    split_ifs at hq with hq0
    · exact absurd hq (Set.notMem_empty x)
    · exact Rat.cast_nonneg.mpr (le_of_not_gt hq0)
    · exact Rat.cast_nonneg.mpr (le_of_not_gt hq0)
  have ht_bdd : ∀ x, BddBelow ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | x ∈ A q}) :=
    fun x => ⟨0, ht_lb x⟩
  have ht_mem : ∀ x, t x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    refine ⟨le_csInf (ht_nonempty x) (ht_lb x), csInf_le (ht_bdd x) ?_⟩
    refine ⟨(1 : ℚ), ?_, by norm_num⟩
    simp [A]
  have ht_meas : Measurable t := by
    refine measurable_of_Iic fun α => ?_
    have hpre : t ⁻¹' Set.Iic α = ⋂ q : {q : ℚ // α < (q : ℝ)}, A q.1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Subtype.forall]
      constructor
      · intro hle q hαq
        have hlt : t x < (q : ℝ) := lt_of_le_of_lt hle hαq
        obtain ⟨y, ⟨q', hq', rfl⟩, hyq⟩ := (csInf_lt_iff (ht_bdd x) (ht_nonempty x)).mp hlt
        exact hA_mono q' q (le_of_lt (Rat.cast_lt.mp hyq)) hq'
      · intro hall
        by_contra hlt
        rw [not_le] at hlt
        obtain ⟨q, hαq, hqt⟩ := exists_rat_btwn hlt
        have hle : t x ≤ (q : ℝ) := csInf_le (ht_bdd x) ⟨q, hall q hαq, rfl⟩
        exact hqt.not_ge hle
    rw [hpre]
    exact MeasurableSet.iInter fun q => hA_meas q.1
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun x => u x + t x * v x
  have hw_meas : AEStronglyMeasurable w μ :=
    hu.aestronglyMeasurable.add (ht_meas.aestronglyMeasurable.mul hv.aestronglyMeasurable)
  have hw_bound : ∀ x, ‖w x‖ ≤ ‖u x‖ + ‖v x‖ := by
    intro x
    have htx : |t x| ≤ 1 := abs_le.mpr ⟨by linarith [(ht_mem x).1], (ht_mem x).2⟩
    calc
      ‖w x‖ = |u x + t x * v x| := rfl
      _ ≤ |u x| + |t x * v x| := abs_add_le _ _
      _ = |u x| + |t x| * |v x| := by rw [abs_mul]
      _ ≤ |u x| + 1 * |v x| := add_le_add_right (mul_le_mul_of_nonneg_right htx (abs_nonneg _)) _
      _ = ‖u x‖ + ‖v x‖ := by simp [Real.norm_eq_abs]
  have hw_Lp : MemLp w p μ := (hu.norm.add hv.norm).mono' hw_meas (Filter.Eventually.of_forall hw_bound)
  have hint_abs : Integrable (fun x => |f x (w x)|) μ := (hNem w hw_Lp).abs
  refine hint_abs.congr ?_
  filter_upwards [hfc, hu.aestronglyMeasurable.ae_eq_mk, hv.aestronglyMeasurable.ae_eq_mk,
    ae_all_iff.mpr hH_ae] with x hx_cont hux hvx hHx
  have hux' : u' x = u x := hux.symm
  have hvx' : v' x = v x := hvx.symm
  let φ : ℝ → ℝ := fun s => |f x (u x + s * v x)|
  have hφ_cont : Continuous φ :=
    (hx_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).abs
  have hHx' : ∀ r : D, H r x = ENNReal.ofReal (φ (r.1 : ℝ)) := by
    intro r
    simpa [φ, hux', hvx'] using (hHx r).symm
  have hφ_nonneg : ∀ s, 0 ≤ φ s := fun s => abs_nonneg _
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : (Set.Icc (0 : ℝ) 1).Nonempty) hφ_cont.continuousOn
  have hsup_eq : (⨆ s ∈ Set.Icc (0 : ℝ) 1, φ s) = φ s₀ := by
    have hbdd_outer : BddAbove (Set.range fun s => ⨆ (_ : s ∈ Set.Icc (0 : ℝ) 1), φ s) := by
      refine ⟨φ s₀, ?_⟩
      rintro _ ⟨s, rfl⟩
      dsimp only
      by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · rw [ciSup_pos hs]; exact hs₀_max hs
      · rw [ciSup_neg hs, Real.sSup_empty]; exact hφ_nonneg s₀
    refine le_antisymm (ciSup_le fun s => ?_) ?_
    · by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · rw [ciSup_pos hs]; exact hs₀_max hs
      · rw [ciSup_neg hs, Real.sSup_empty]; exact hφ_nonneg s₀
    · have h0 : (⨆ (_ : s₀ ∈ Set.Icc (0 : ℝ) 1), φ s₀) = φ s₀ := ciSup_pos hs₀_mem
      rw [← h0]
      exact le_ciSup hbdd_outer s₀
  rw [hsup_eq]
  change φ (t x) = φ s₀
  refine Eq.symm ?_
  have hM₀_eq : M₀ x = ENNReal.ofReal (φ s₀) := by
    refine le_antisymm (iSup_le fun r => ?_) ?_
    · rw [hHx' r]
      exact ENNReal.ofReal_le_ofReal (hs₀_max ⟨by exact_mod_cast r.2.1, by exact_mod_cast r.2.2⟩)
    · have hle := continuous_ennreal_le_iSup_of_mem hφ_cont (q := 1) zero_le_one le_rfl
        (g := fun r => H r x) (fun r => by rw [hHx' r, abs_of_nonneg (hφ_nonneg _)]) hs₀_mem.1
        (by simpa using hs₀_mem.2)
      rw [abs_of_nonneg (hφ_nonneg s₀)] at hle
      refine le_trans hle (iSup_le fun r => le_iSup (fun y : D => H y x) r.1)
  have hbelow_lt : ∀ q : ℚ, (0 : ℚ) ≤ q → q ≤ 1 → (q : ℝ) < t x →
      ∀ s : ℝ, 0 ≤ s → s ≤ (q : ℝ) → φ s < φ s₀ := by
    intro q hq0 hq1 hqt s hs0 hsq
    by_contra hge
    rw [not_lt] at hge
    have hle : φ s = φ s₀ := le_antisymm (hs₀_max ⟨hs0, le_trans hsq (by exact_mod_cast hq1)⟩) hge
    have hsup_le := continuous_ennreal_le_iSup_of_mem hφ_cont hq0 hq1
      (g := fun r => H r x) (fun r => by rw [hHx' r, abs_of_nonneg (hφ_nonneg _)]) hs0 hsq
    rw [abs_of_nonneg (hφ_nonneg s), hle, ← hM₀_eq] at hsup_le
    have hM_le : (⨆ r : {r : D // r.1 ≤ q}, H r.1 x) ≤ M₀ x :=
      iSup_le fun r => le_iSup (fun y : D => H y x) r.1
    have hxAq : x ∈ A q := by
      dsimp [A]
      split_ifs with hneg hone
      · exact absurd hq0 (not_le_of_gt hneg)
      · exact Set.mem_univ x
      · exact le_antisymm hM_le hsup_le
    exact hqt.not_ge (csInf_le (ht_bdd x) ⟨q, hxAq, rfl⟩)
  refine le_antisymm ?_ (hs₀_max (ht_mem x))
  by_cases ht1 : t x = 1
  · by_cases hs₀1 : s₀ = 1
    · rw [ht1, hs₀1]
    · have hs₀_lt : s₀ < 1 := lt_of_le_of_ne hs₀_mem.2 hs₀1
      obtain ⟨q, hsq, hq1⟩ := exists_rat_btwn hs₀_lt
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast le_of_lt (lt_of_le_of_lt hs₀_mem.1 hsq)
      have hqt : (q : ℝ) < t x := by rw [ht1]; exact hq1
      exact absurd (hbelow_lt q hq0 (by exact_mod_cast le_of_lt hq1) hqt s₀ hs₀_mem.1 hsq.le) (lt_irrefl _)
  · have ht_lt1 : t x < 1 := lt_of_le_of_ne (ht_mem x).2 ht1
    by_contra hlt_max
    rw [not_le] at hlt_max
    let ε : ℝ := (φ s₀ - φ (t x)) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt ε hε
    obtain ⟨q, hqt, hq_bound⟩ := exists_rat_btwn (lt_min ht_lt1 (lt_add_of_pos_right (t x) hδ))
    have hq1 : q ≤ 1 := by exact_mod_cast le_of_lt (lt_of_lt_of_le hq_bound (min_le_left _ _))
    have hq_δ : (q : ℝ) < t x + δ := lt_of_lt_of_le hq_bound (min_le_right _ _)
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast le_of_lt (lt_of_le_of_lt (ht_mem x).1 hqt)
    have hlt_q : ∃ q' : ℚ, q' ≤ q ∧ x ∈ A q' := by
      obtain ⟨y, ⟨q', hq', rfl⟩, hyq⟩ := (csInf_lt_iff (ht_bdd x) (ht_nonempty x)).mp hqt
      exact ⟨q', le_of_lt (Rat.cast_lt.mp hyq), hq'⟩
    obtain ⟨q', hq'q, hxq'⟩ := hlt_q
    have hxAq : x ∈ A q := hA_mono q' q hq'q hxq'
    have heq_sup : (⨆ r : {r : D // r.1 ≤ q}, H r.1 x) = M₀ x := by
      dsimp [A] at hxAq
      split_ifs at hxAq with hneg hone
      · exact absurd hq0 (not_le_of_gt hneg)
      · have hq_eq1 : q = 1 := le_antisymm hq1 hone
        subst hq_eq1
        exact absurd (lt_of_lt_of_le hq_bound (min_le_left _ _)) (by norm_num)
      · exact hxAq
    obtain ⟨s, hs_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0, Set.left_mem_Icc.mpr (by exact_mod_cast hq0)⟩ : (Set.Icc (0 : ℝ) (q : ℝ)).Nonempty)
      hφ_cont.continuousOn
    have hs_eq_max : φ s = φ s₀ := by
      refine le_antisymm (hs₀_max ⟨hs_mem.1, le_trans hs_mem.2 (by exact_mod_cast hq1)⟩) ?_
      have hM_le : M₀ x ≤ ENNReal.ofReal (φ s) := by
        rw [← heq_sup]
        refine iSup_le fun r => ?_
        rw [hHx' r.1]
        exact ENNReal.ofReal_le_ofReal (hs_max ⟨by exact_mod_cast r.1.2.1, by exact_mod_cast r.2⟩)
      rw [hM₀_eq] at hM_le
      exact ENNReal.ofReal_le_ofReal_iff (hφ_nonneg s) |>.mp hM_le
    have hts : t x ≤ s := by
      by_contra hst
      rw [not_le] at hst
      obtain ⟨q'', hsq'', hq''t⟩ := exists_rat_btwn hst
      have hq''0 : (0 : ℚ) ≤ q'' := by exact_mod_cast le_of_lt (lt_of_le_of_lt hs_mem.1 hsq'')
      have hq''1 : q'' ≤ 1 :=
        le_trans (le_of_lt (Rat.cast_lt.mp (hq''t.trans hqt))) hq1
      have hlt_strict := hbelow_lt q'' hq''0 hq''1 hq''t s hs_mem.1 hsq''.le
      linarith
    have hdist_s : dist s (t x) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
      linarith [hs_mem.2]
    have hφ_dist := hδ_cont hdist_s
    rw [Real.dist_eq, hs_eq_max] at hφ_dist
    have hdiff := (abs_sub_lt_iff.mp hφ_dist).1
    dsimp only [ε] at hdiff
    linarith

end OMA.P_mo_475033

open OMA.S_mo_475033 OMA.P_mo_475033 in
theorem OMA.solution : type_of% @OMA.S_mo_475033.main := by
  intro N Ω _ _ p _ _ f hfc hfm hNem u v hu hv
  exact exists_sup_integrable N Ω p f hfc hfm hNem u v hu hv
