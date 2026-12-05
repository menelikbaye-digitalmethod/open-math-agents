import OMAStatements.S_mo_306069

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction RealInnerProductSpace ENNReal

namespace OMA_mo_306069

private abbrev I01 : Set ℝ := Set.Icc (0 : ℝ) 1
private noncomputable abbrev μ01 : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

private instance : IsFiniteMeasure μ01 := by
  change IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1))
  infer_instance

private lemma volterra_eq_zero_at_zero (f : ℝ → ℝ) :
    OMA.S_mo_306069.volterra f 0 = 0 := by
  simp [OMA.S_mo_306069.volterra]

private lemma volterra_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f I01) :
    ContinuousOn (OMA.S_mo_306069.volterra f) I01 := by
  have h1 : IntegrableOn f (Set.uIcc 0 1) volume := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hf.integrableOn_Icc
  have hcont := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) h1
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hcont
  exact hcont

private lemma volterraIter_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f I01) :
    ∀ k : ℕ, ContinuousOn (OMA.S_mo_306069.volterra^[k] f) I01
  | 0 => hf
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact volterra_continuousOn (volterraIter_continuousOn hf k)

private lemma volterra_congrOn {f g : ℝ → ℝ} (hfg : Set.EqOn f g I01) :
    Set.EqOn (OMA.S_mo_306069.volterra f) (OMA.S_mo_306069.volterra g) I01 := by
  intro x hx
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hx.1] at ht
  exact hfg ⟨ht.1, ht.2.trans hx.2⟩

private lemma volterraIter_congrOn {f g : ℝ → ℝ} (hfg : Set.EqOn f g I01) :
    ∀ k : ℕ, Set.EqOn (OMA.S_mo_306069.volterra^[k] f) (OMA.S_mo_306069.volterra^[k] g) I01
  | 0 => hfg
  | k + 1 => by
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact volterra_congrOn (volterraIter_congrOn hfg k) hx

private lemma volterra_sub {f g : ℝ → ℝ} (hf : ContinuousOn f I01) (hg : ContinuousOn g I01) :
    Set.EqOn (OMA.S_mo_306069.volterra (f - g))
      (OMA.S_mo_306069.volterra f - OMA.S_mo_306069.volterra g) I01 := by
  intro x hx
  simp only [OMA.S_mo_306069.volterra, Pi.sub_apply]
  have hfi : IntervalIntegrable f volume 0 x :=
    (hf.mono (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
  have hgi : IntervalIntegrable g volume 0 x :=
    (hg.mono (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
  exact intervalIntegral.integral_sub hfi hgi

private lemma volterraIter_sub {f g : ℝ → ℝ} (hf : ContinuousOn f I01) (hg : ContinuousOn g I01) :
    ∀ k : ℕ, Set.EqOn (OMA.S_mo_306069.volterra^[k] (f - g))
      (OMA.S_mo_306069.volterra^[k] f - OMA.S_mo_306069.volterra^[k] g) I01
  | 0 => fun _ _ => rfl
  | k + 1 => by
    intro x hx
    rw [Function.iterate_succ_apply', Pi.sub_apply, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    have h1 := volterra_congrOn (volterraIter_sub hf hg k) hx
    have h2 := volterra_sub (volterraIter_continuousOn hf k) (volterraIter_continuousOn hg k) hx
    rw [h1, h2]
    rfl

private lemma volterraIter_abs_le {f : ℝ → ℝ} (hf : ContinuousOn f I01) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ I01, |f x| ≤ M) :
    ∀ k : ℕ, ∀ x ∈ I01, |OMA.S_mo_306069.volterra^[k] f x| ≤ M * x ^ k / (k.factorial : ℝ)
  | 0, x, hx => by simpa using hbound x hx
  | k + 1, x, hx => by
    rw [Function.iterate_succ_apply', OMA.S_mo_306069.volterra]
    have hcont : ContinuousOn (OMA.S_mo_306069.volterra^[k] f) (Set.uIcc 0 x) :=
      (volterraIter_continuousOn hf k).mono (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)
    have h1 : |∫ t in (0 : ℝ)..x, OMA.S_mo_306069.volterra^[k] f t| ≤
        ∫ t in (0 : ℝ)..x, |OMA.S_mo_306069.volterra^[k] f t| :=
      intervalIntegral.abs_integral_le_integral_abs hx.1
    have h2 : ∫ t in (0 : ℝ)..x, |OMA.S_mo_306069.volterra^[k] f t| ≤
        ∫ t in (0 : ℝ)..x, M * t ^ k / (k.factorial : ℝ) := by
      apply intervalIntegral.integral_mono_on hx.1
      · exact hcont.abs.intervalIntegrable
      · exact (by fun_prop : Continuous fun t : ℝ => M * t ^ k / (k.factorial : ℝ)).intervalIntegrable 0 x
      · intro t ht
        exact volterraIter_abs_le hf hM hbound k t ⟨ht.1, ht.2.trans hx.2⟩
    have h3 : ∫ t in (0 : ℝ)..x, M * t ^ k / (k.factorial : ℝ) =
        M * x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      have hconst : (fun t : ℝ => M * t ^ k / (k.factorial : ℝ)) =
          fun t => (M / (k.factorial : ℝ)) * t ^ k := by ext t; ring
      rw [hconst, intervalIntegral.integral_const_mul, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      field_simp
    exact (h1.trans h2).trans_eq h3

private lemma volterraIter_abs_le_div_factorial {f : ℝ → ℝ} (hf : ContinuousOn f I01) {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ x ∈ I01, |f x| ≤ M) (k : ℕ) {x : ℝ} (hx : x ∈ I01) :
    |OMA.S_mo_306069.volterra^[k] f x| ≤ M / (k.factorial : ℝ) := by
  have h1 := volterraIter_abs_le hf hM hbound k x hx
  have hxk : x ^ k ≤ 1 := pow_le_one₀ hx.1 hx.2
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  calc |OMA.S_mo_306069.volterra^[k] f x|
      ≤ M * x ^ k / (k.factorial : ℝ) := h1
    _ ≤ M * 1 / (k.factorial : ℝ) := by gcongr
    _ = M / (k.factorial : ℝ) := by ring

private lemma volterraIter_cauchy :
    ∀ k : ℕ, ∀ g : ℝ → ℝ, ContinuousOn g I01 → ∀ x ∈ I01,
      OMA.S_mo_306069.volterra^[k + 1] g x =
        ∫ t in (0 : ℝ)..x, ((x - t) ^ k / (k.factorial : ℝ)) * g t
  | 0, g, _, x, _ => by
    simp [OMA.S_mo_306069.volterra]
  | k + 1, g, hg, x, hx => by
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp [Function.iterate_succ_apply', OMA.S_mo_306069.volterra]
    rw [Function.iterate_succ_apply]
    rw [volterraIter_cauchy k (OMA.S_mo_306069.volterra g) (volterra_continuousOn hg) x hx]
    let u : ℝ → ℝ := fun t => -((x - t) ^ (k + 1) / ((k + 1).factorial : ℝ))
    let u' : ℝ → ℝ := fun t => (x - t) ^ k / (k.factorial : ℝ)
    let v : ℝ → ℝ := OMA.S_mo_306069.volterra g
    have hu : ContinuousOn u (Set.uIcc 0 x) := by fun_prop
    have hv : ContinuousOn v (Set.uIcc 0 x) :=
      (volterra_continuousOn hg).mono (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)
    have huu' : ∀ t ∈ Set.Ioo (min (0 : ℝ) x) (max (0 : ℝ) x), HasDerivAt u (u' t) t := by
      intro t _
      have hsub : HasDerivAt (fun s : ℝ => x - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub x
      have hpow : HasDerivAt (fun s : ℝ => (x - s) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (x - t) ^ k * (-1)) t := hsub.pow (k + 1)
      have hdiv : HasDerivAt u (-((((k + 1 : ℕ) : ℝ) * (x - t) ^ k * (-1)) /
          ((k + 1).factorial : ℝ))) t := (hpow.div_const _).neg
      convert hdiv using 1
      simp only [u', Nat.factorial_succ, Nat.cast_mul]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
    have hvv' : ∀ t ∈ Set.Ioo (min (0 : ℝ) x) (max (0 : ℝ) x), HasDerivAt v (g t) t := by
      intro t ht
      rw [min_eq_left hx.1, max_eq_right hx.1] at ht
      have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩
      have hcont_at : ContinuousAt g t := hg.continuousAt (Icc_mem_nhds ht_mem.1 ht_mem.2)
      have hint : IntervalIntegrable g volume 0 t :=
        (hg.mono (by rw [Set.uIcc_of_le ht.1.le]; exact Set.Icc_subset_Icc_right (ht.2.le.trans hx.2))).intervalIntegrable
      have hmeas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Set.Ioo_subset_Icc_self) t ht_mem
      exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
    have hu'_int : IntervalIntegrable u' volume 0 x :=
      (by fun_prop : Continuous u').intervalIntegrable 0 x
    have hv'_int : IntervalIntegrable g volume 0 x :=
      (hg.mono (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu hv huu' hvv' hu'_int hv'_int
    have hux : u x = 0 := by simp [u]
    have hv0 : v 0 = 0 := volterra_eq_zero_at_zero g
    rw [hux, hv0] at hibp
    simp only [zero_mul, mul_zero, sub_zero, zero_sub] at hibp
    have hneg : ∫ t in (0 : ℝ)..x, u t * g t =
        -(∫ t in (0 : ℝ)..x, ((x - t) ^ (k + 1) / ((k + 1).factorial : ℝ)) * g t) := by
      rw [← intervalIntegral.integral_neg]
      congr 1
      ext t
      simp [u]
    rw [hneg] at hibp
    linarith

/-! ### Part 2: Compactness of `K L` via Arzelà–Ascoli -/

private def K (L : ℝ) : Set (I01 →ᵇ ℝ) :=
  { g | g ⟨0, by norm_num⟩ = 0 ∧
        ∀ x y : I01, x.val ≤ y.val →
          y.val - x.val ≤ g y - g x ∧ g y - g x ≤ L * (y.val - x.val) }

private lemma abs_sub_le_of_mem_K {L : ℝ} {g : I01 →ᵇ ℝ} (hg : g ∈ K L) (x y : I01) :
    |g x - g y| ≤ L * |x.val - y.val| := by
  rcases le_total x.val y.val with hxy | hyx
  · obtain ⟨h1, h2⟩ := hg.2 x y hxy
    have h0 : 0 ≤ g y - g x := le_trans (sub_nonneg.mpr hxy) h1
    rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h2
  · obtain ⟨h1, h2⟩ := hg.2 y x hyx
    have h0 : 0 ≤ g x - g y := le_trans (sub_nonneg.mpr hyx) h1
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h2

private lemma isCompact_K {L : ℝ} (hL : 1 ≤ L) : IsCompact (K L) := by
  have hclosed : IsClosed (K L) := by
    have h1 : IsClosed { g : I01 →ᵇ ℝ | g ⟨0, by norm_num⟩ = 0 } :=
      isClosed_eq (continuous_eval_const _) continuous_const
    have h2 : IsClosed { g : I01 →ᵇ ℝ | ∀ x y : I01, x.val ≤ y.val →
        y.val - x.val ≤ g y - g x ∧ g y - g x ≤ L * (y.val - x.val) } := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => ?_
      refine IsClosed.inter ?_ ?_
      · exact isClosed_le (f := fun _ : I01 →ᵇ ℝ => y.val - x.val)
          (g := fun g : I01 →ᵇ ℝ => g y - g x)
          continuous_const ((continuous_eval_const y).sub (continuous_eval_const x))
      · exact isClosed_le (f := fun g : I01 →ᵇ ℝ => g y - g x)
          (g := fun _ : I01 →ᵇ ℝ => L * (y.val - x.val))
          ((continuous_eval_const y).sub (continuous_eval_const x)) continuous_const
    exact h1.inter h2
  have hin : ∀ (g : I01 →ᵇ ℝ) (x : I01), g ∈ K L → g x ∈ Set.Icc 0 L := by
    intro g x hg
    obtain ⟨h1, h2⟩ := hg.2 ⟨0, by norm_num⟩ x x.property.1
    rw [hg.1, sub_zero, sub_zero] at h1 h2
    refine ⟨x.property.1.trans h1, h2.trans ?_⟩
    nlinarith [x.property.2]
  have hequi : Equicontinuous ((↑) : K L → I01 → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / L, div_pos hε (by linarith), fun y hy ⟨g, hg⟩ => ?_⟩
    rw [Real.dist_eq]
    have hdist : |x.val - y.val| < ε / L := by
      rw [abs_sub_comm]
      simpa [Subtype.dist_eq, Real.dist_eq] using hy
    change |g x - g y| < ε
    calc |g x - g y| ≤ L * |x.val - y.val| := abs_sub_le_of_mem_K hg x y
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  exact BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc 0 L) isCompact_Icc (K L) hclosed hin hequi

private noncomputable def restrictI01 {f : ℝ → ℝ} (hf : ContinuousOn f I01) : I01 →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x : I01 => f x.val, continuousOn_iff_continuous_domRestrict.mp hf⟩

private noncomputable def extI01 (g : I01 →ᵇ ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ I01 then g ⟨x, hx⟩ else 0

private lemma extI01_continuousOn (g : I01 →ᵇ ℝ) : ContinuousOn (extI01 g) I01 := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : I01.domRestrict (extI01 g) = g := by
    ext x
    simp [Set.domRestrict, extI01, x.property]
  rw [this]
  exact g.continuous

private lemma volterra_mem_K {L : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f I01)
    (hfb : ∀ x ∈ I01, 1 ≤ f x ∧ f x ≤ L) :
    restrictI01 (volterra_continuousOn hf) ∈ K L := by
  refine ⟨?_, ?_⟩
  · change OMA.S_mo_306069.volterra f 0 = 0
    exact volterra_eq_zero_at_zero f
  · intro x y hxy
    simp only [restrictI01, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
      OMA.S_mo_306069.volterra]
    have hix : IntervalIntegrable f volume 0 x.val :=
      (hf.mono (by rw [Set.uIcc_of_le x.property.1]; exact Set.Icc_subset_Icc_right x.property.2)).intervalIntegrable
    have hiy : IntervalIntegrable f volume x.val y.val :=
      (hf.mono (by rw [Set.uIcc_of_le hxy]; exact Set.Icc_subset_Icc x.property.1 y.property.2)).intervalIntegrable
    have hsub : (∫ t in (0 : ℝ)..y.val, f t) - (∫ t in (0 : ℝ)..x.val, f t) =
        ∫ t in x.val..y.val, f t := by
      linarith [intervalIntegral.integral_add_adjacent_intervals hix hiy]
    rw [hsub]
    constructor
    · have h1 := intervalIntegral.integral_mono_on hxy
        (intervalIntegrable_const (c := (1 : ℝ))) hiy
        (fun t ht => (hfb t ⟨x.property.1.trans ht.1, ht.2.trans y.property.2⟩).1)
      simpa using h1
    · have h2 := intervalIntegral.integral_mono_on hxy hiy
        (intervalIntegrable_const (c := L))
        (fun t ht => (hfb t ⟨x.property.1.trans ht.1, ht.2.trans y.property.2⟩).2)
      simpa [mul_comm] using h2

/-! ### Part 3: Mikusiński's Lemma (zero complex analysis) -/

private lemma hasSum_one_sub_exp_neg (y : ℝ) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k / ((k + 1).factorial : ℝ) * y ^ (k + 1))
      (1 - Real.exp (-y)) := by
  have h0 : HasSum (fun k : ℕ => (-y) ^ k / (k.factorial : ℝ)) (Real.exp (-y)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-y)
  have h1 : HasSum (fun k : ℕ => (-y) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (Real.exp (-y) - ∑ i ∈ Finset.range 1, (-y) ^ i / (i.factorial : ℝ)) :=
    (hasSum_nat_add_iff' 1).mpr h0
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
  have h2 := h1.neg
  have h3 : -(Real.exp (-y) - 1) = 1 - Real.exp (-y) := by ring
  rw [h3] at h2
  refine h2.congr_fun fun k => ?_
  rw [neg_pow y (k + 1), pow_succ (-1 : ℝ) k]
  ring

private lemma mikusinski_lemma {a : ℝ} (ha : 0 < a) {H : ℝ → ℝ}
    (hH : IntegrableOn H (Set.Ioc 0 a) volume) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n : ℕ, 1 ≤ n → |∫ t in (0 : ℝ)..a, Real.exp ((n : ℝ) * t) * H t| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) a) :
    ∫ t in x..a, H t = 0 := by
  let g : ℕ → ℝ → ℝ := fun n t => 1 - Real.exp (-Real.exp (((n + 1 : ℕ) : ℝ) * (t - x)))
  have hg_bounds : ∀ n t, 0 ≤ g n t ∧ g n t ≤ 1 := fun n t => by
    have hpos : 0 < Real.exp (((n + 1 : ℕ) : ℝ) * (t - x)) := Real.exp_pos _
    have hle : Real.exp (-Real.exp (((n + 1 : ℕ) : ℝ) * (t - x))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    exact ⟨by linarith, by linarith [Real.exp_pos (-Real.exp (((n + 1 : ℕ) : ℝ) * (t - x)))]⟩
  -- Step 1: Dominated convergence as n → ∞
  have hlim : Tendsto (fun n => ∫ t in Set.Ioc 0 a, g n t * H t) atTop
      (nhds (∫ t in Set.Ioc 0 a, Set.indicator (Set.Ioc x a) H t)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun t => ‖H t‖)
      (fun n => ((by fun_prop : Continuous (g n)).aestronglyMeasurable.mul hH.aestronglyMeasurable))
      hH.norm
      (fun n => Eventually.of_forall fun t => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hg_bounds n t).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hg_bounds n t).2)
      ?_
    have hne : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 a)), t ≠ x := by
      rw [ae_iff]
      have : {t | ¬ t ≠ x} = {x} := by ext t; simp
      rw [this, Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null Set.inter_subset_left (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with t ht htx
    rcases lt_or_gt_of_ne htx with hlt | hgt
    · have hnot : t ∉ Set.Ioc x a := fun h => not_lt.mpr h.1.le hlt
      rw [Set.indicator_of_notMem hnot]
      have htx_neg : t - x < 0 := sub_neg.mpr hlt
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (t - x)) atTop atBot := by
        have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        exact Tendsto.atTop_mul_neg htx_neg hnat tendsto_const_nhds
      have h2 : Tendsto (fun n : ℕ => Real.exp (((n + 1 : ℕ) : ℝ) * (t - x))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp h1
      have h3 : Tendsto (fun n : ℕ => g n t) atTop (nhds 0) := by
        have h2' : Tendsto (fun n : ℕ => -Real.exp (((n + 1 : ℕ) : ℝ) * (t - x))) atTop (nhds 0) := by
          simpa using h2.neg
        have := (Real.continuous_exp.tendsto 0).comp h2'
        simpa [g] using (tendsto_const_nhds (x := (1 : ℝ))).sub this
      simpa using h3.mul_const (H t)
    · have hmem : t ∈ Set.Ioc x a := ⟨hgt, ht.2⟩
      rw [Set.indicator_of_mem hmem]
      have htx_pos : 0 < t - x := sub_pos.mpr hgt
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (t - x)) atTop atTop := by
        have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        exact Tendsto.atTop_mul_const htx_pos hnat
      have h2 : Tendsto (fun n : ℕ => -Real.exp (((n + 1 : ℕ) : ℝ) * (t - x))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp h1)
      have h3 : Tendsto (fun n : ℕ => g n t) atTop (nhds 1) := by
        have := Real.tendsto_exp_atBot.comp h2
        simpa [g] using tendsto_const_nhds.sub this
      simpa using h3.mul_const (H t)
  -- Step 2: Bound |∫ g n t * H t| via power series of exp
  have hgn_bound : ∀ n : ℕ,
      |∫ t in Set.Ioc 0 a, g n t * H t| ≤
        M * (Real.exp (Real.exp (-((n + 1 : ℕ) : ℝ) * x)) - 1) := by
    intro n
    let m : ℕ := n + 1
    let S : ℕ → ℝ → ℝ := fun N t =>
      ∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
          (Real.exp ((m : ℝ) * (t - x))) ^ (k + 1)
    have hS_lim : Tendsto (fun N => ∫ t in Set.Ioc 0 a, S N t * H t) atTop
        (nhds (∫ t in Set.Ioc 0 a, g n t * H t)) := by
      let B : ℝ := Real.exp ((m : ℝ) * (a - x))
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun t => Real.exp B * ‖H t‖)
        (fun N => ((by fun_prop : Continuous (S N)).aestronglyMeasurable.mul hH.aestronglyMeasurable))
        (hH.norm.const_mul (Real.exp B))
        (fun N => by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [norm_mul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hy_le : Real.exp ((m : ℝ) * (t - x)) ≤ B := by
            apply Real.exp_le_exp.mpr
            have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
            nlinarith [ht.2]
          calc |S N t|
              ≤ ∑ k ∈ Finset.range N,
                  |((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
                    (Real.exp ((m : ℝ) * (t - x))) ^ (k + 1)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.range N, B ^ (k + 1) / ((k + 1).factorial : ℝ) := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
                  abs_of_pos (by positivity : (0 : ℝ) < ((k + 1).factorial : ℝ)),
                  abs_of_pos (pow_pos (Real.exp_pos _) _), div_mul_eq_mul_div, one_mul]
                gcongr
            _ ≤ ∑ k ∈ Finset.range (N + 1), B ^ k / (k.factorial : ℝ) := by
                rw [Finset.sum_range_succ']
                simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
                linarith
            _ ≤ Real.exp B := Real.sum_le_exp_of_nonneg (Real.exp_pos _).le (N + 1))
        (Eventually.of_forall fun t => by
          have hs := (hasSum_one_sub_exp_neg (Real.exp ((m : ℝ) * (t - x)))).tendsto_sum_nat
          exact hs.mul_const (H t))
    have hSN_bound : ∀ N : ℕ,
        |∫ t in Set.Ioc 0 a, S N t * H t| ≤
          M * (Real.exp (Real.exp (-(m : ℝ) * x)) - 1) := by
      intro N
      have hsum_int : ∫ t in Set.Ioc 0 a, S N t * H t =
          ∑ k ∈ Finset.range N,
            ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
              Real.exp (-(((k + 1) * m : ℕ) : ℝ) * x) *
              (∫ t in (0 : ℝ)..a, Real.exp ((((k + 1) * m : ℕ) : ℝ) * t) * H t) := by
        have hrew : (fun t => S N t * H t) =
            fun t => ∑ k ∈ Finset.range N,
              (((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
                Real.exp (-(((k + 1) * m : ℕ) : ℝ) * x)) *
                (Real.exp ((((k + 1) * m : ℕ) : ℝ) * t) * H t) := by
          ext t
          simp only [S, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Real.exp_nat_mul]
          have hexp : Real.exp (((k + 1 : ℕ) : ℝ) * ((m : ℝ) * (t - x))) =
              Real.exp (-(((k + 1) * m : ℕ) : ℝ) * x) *
                Real.exp ((((k + 1) * m : ℕ) : ℝ) * t) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring
          rw [hexp]
          ring
        rw [hrew, MeasureTheory.integral_finsetSum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le ha.le]
        · intro k _
          have hcont : ContinuousOn (fun t : ℝ => Real.exp ((((k + 1) * m : ℕ) : ℝ) * t)) (Set.Icc 0 a) :=
            by fun_prop
          have hbd : ∀ t ∈ Set.Ioc 0 a, ‖Real.exp ((((k + 1) * m : ℕ) : ℝ) * t)‖ ≤
              Real.exp ((((k + 1) * m : ℕ) : ℝ) * a) := fun t ht => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
          have hint1 : IntegrableOn (fun t : ℝ => Real.exp ((((k + 1) * m : ℕ) : ℝ) * t) * H t)
              (Set.Ioc 0 a) volume := by
            refine hH.bdd_mul (c := Real.exp ((((k + 1) * m : ℕ) : ℝ) * a)) (by fun_prop) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact hbd t ht
          exact hint1.const_mul _
      rw [hsum_int]
      let u : ℝ := Real.exp (-(m : ℝ) * x)
      calc |∑ k ∈ Finset.range N,
              ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
                Real.exp (-(((k + 1) * m : ℕ) : ℝ) * x) *
                (∫ t in (0 : ℝ)..a, Real.exp ((((k + 1) * m : ℕ) : ℝ) * t) * H t)|
          ≤ ∑ k ∈ Finset.range N,
              |((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
                Real.exp (-(((k + 1) * m : ℕ) : ℝ) * x) *
                (∫ t in (0 : ℝ)..a, Real.exp ((((k + 1) * m : ℕ) : ℝ) * t) * H t)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, M * (u ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hkm_ge : 1 ≤ (k + 1) * m := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos n)
            have hbi := hbound ((k + 1) * m) hkm_ge
            rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
              abs_of_pos (by positivity : (0 : ℝ) < ((k + 1).factorial : ℝ)),
              abs_of_pos (Real.exp_pos _)]
            have hu_pow : Real.exp (-(((k + 1) * m : ℕ) : ℝ) * x) = u ^ (k + 1) := by
              simp only [u, ← Real.exp_nat_mul]
              congr 1
              push_cast
              ring
            rw [hu_pow]
            have hfac_nn : 0 ≤ 1 / ((k + 1).factorial : ℝ) * u ^ (k + 1) := by positivity
            calc 1 / ((k + 1).factorial : ℝ) * u ^ (k + 1) *
                  |∫ t in (0 : ℝ)..a, Real.exp ((((k + 1) * m : ℕ) : ℝ) * t) * H t|
                ≤ 1 / ((k + 1).factorial : ℝ) * u ^ (k + 1) * M :=
                  mul_le_mul_of_nonneg_left hbi hfac_nn
              _ = M * (u ^ (k + 1) / ((k + 1).factorial : ℝ)) := by ring
        _ = M * ∑ k ∈ Finset.range N, u ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ M * (Real.exp u - 1) := by
            refine mul_le_mul_of_nonneg_left ?_ hM
            have hle := Real.sum_le_exp_of_nonneg (Real.exp_pos (-(m : ℝ) * x)).le (N + 1)
            rw [Finset.sum_range_succ'] at hle
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hle
            linarith
    exact le_of_tendsto (continuous_abs.tendsto _ |>.comp hS_lim) (Eventually.of_forall hSN_bound)
  -- Step 3: Take n → ∞
  have hrhs_lim : Tendsto
      (fun n : ℕ => M * (Real.exp (Real.exp (-((n + 1 : ℕ) : ℝ) * x)) - 1)) atTop (nhds 0) := by
    have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun n : ℕ => -((n + 1 : ℕ) : ℝ) * x) atTop atBot := by
      have : (fun n : ℕ => -((n + 1 : ℕ) : ℝ) * x) = fun n => ((n + 1 : ℕ) : ℝ) * (-x) := by
        ext n; ring
      rw [this]
      exact Tendsto.atTop_mul_neg (neg_lt_zero.mpr hx.1) hnat tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ => Real.exp (-((n + 1 : ℕ) : ℝ) * x)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h1
    have h3 : Tendsto (fun n : ℕ => Real.exp (Real.exp (-((n + 1 : ℕ) : ℝ) * x)) - 1) atTop (nhds 0) := by
      simpa using ((Real.continuous_exp.tendsto 0).comp h2).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using h3.const_mul M
  have habs_le : |∫ t in Set.Ioc 0 a, Set.indicator (Set.Ioc x a) H t| ≤ 0 :=
    le_of_tendsto_of_tendsto (continuous_abs.tendsto _ |>.comp hlim) hrhs_lim
      (Eventually.of_forall hgn_bound)
  have hzero : ∫ t in Set.Ioc 0 a, Set.indicator (Set.Ioc x a) H t = 0 :=
    abs_nonpos_iff.mp habs_le
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left hx.1.le),
    ← intervalIntegral.integral_of_le hx.2.le] at hzero
  exact hzero

/-! ### Part 4: Zero primitive implies zero a.e. -/

private lemma ae_eq_zero_of_forall_integral_eq_zero {h : ℝ → ℝ} (hh : Integrable h μ01)
    (hzero : ∀ y ∈ I01, ∫ u in (0 : ℝ)..y, h u = 0) :
    h =ᵐ[μ01] 0 := by
  have hIoc : ∀ a b : ℝ, a < b → ∫ u in Set.Ioc a b, h u ∂μ01 = 0 := by
    intro a b _
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc]
    by_cases hlt : max a 0 ≤ min b 1
    · rw [← intervalIntegral.integral_of_le hlt]
      have hmax_mem : max a 0 ∈ I01 := ⟨le_max_right _ _, hlt.trans (min_le_right _ _)⟩
      have hmin_mem : min b 1 ∈ I01 := ⟨(le_max_right a 0).trans hlt, min_le_right _ _⟩
      have hi1 : IntervalIntegrable h volume 0 (max a 0) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hmax_mem.1]
        exact IntegrableOn.mono_set hh (Set.Ioc_subset_Ioc_right hmax_mem.2)
      have hi2 : IntervalIntegrable h volume (max a 0) (min b 1) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt]
        exact IntegrableOn.mono_set hh (Set.Ioc_subset_Ioc hmax_mem.1 hmin_mem.2)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      rw [hzero (max a 0) hmax_mem, hzero (min b 1) hmin_mem] at hadd
      linarith
    · push Not at hlt
      rw [Set.Ioc_eq_empty (not_lt.mpr hlt.le)]
      simp
  let hp : ℝ → ENNReal := fun x => ENNReal.ofReal (h x)
  let hm : ℝ → ENNReal := fun x => ENNReal.ofReal (-h x)
  have hpm : AEMeasurable hp μ01 := hh.aemeasurable.ennreal_ofReal
  have hmm : AEMeasurable hm μ01 := hh.neg.aemeasurable.ennreal_ofReal
  have hp_fin : ∫⁻ x, hp x ∂μ01 ≠ ∞ := by
    have : ∫⁻ x, hp x ∂μ01 ≤ ∫⁻ x, ‖h x‖ₑ ∂μ01 := by
      refine lintegral_mono fun x => ?_
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact ne_top_of_le_ne_top hh.hasFiniteIntegral.ne this
  have hm_fin : ∫⁻ x, hm x ∂μ01 ≠ ∞ := by
    have : ∫⁻ x, hm x ∂μ01 ≤ ∫⁻ x, ‖h x‖ₑ ∂μ01 := by
      refine lintegral_mono fun x => ?_
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    exact ne_top_of_le_ne_top hh.hasFiniteIntegral.ne this
  have hwd_eq : μ01.withDensity hp = μ01.withDensity hm := by
    refine Measure.ext_of_Ioc' _ _ ?_ ?_
    · intro a b _
      rw [withDensity_apply hp measurableSet_Ioc]
      exact ne_top_of_le_ne_top hp_fin (setLIntegral_le_lintegral _ _)
    · intro a b hab
      rw [withDensity_apply hp measurableSet_Ioc, withDensity_apply hm measurableSet_Ioc]
      have h1 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hh.integrableOn (s := Set.Ioc a b))
      rw [hIoc a b hab] at h1
      have hp_ne : ∫⁻ x in Set.Ioc a b, hp x ∂μ01 ≠ ∞ :=
        ne_top_of_le_ne_top hp_fin (setLIntegral_le_lintegral _ _)
      have hm_ne : ∫⁻ x in Set.Ioc a b, hm x ∂μ01 ≠ ∞ :=
        ne_top_of_le_ne_top hm_fin (setLIntegral_le_lintegral _ _)
      have hto : (∫⁻ x in Set.Ioc a b, hp x ∂μ01).toReal =
          (∫⁻ x in Set.Ioc a b, hm x ∂μ01).toReal := by linarith
      exact (ENNReal.toReal_eq_toReal_iff' hp_ne hm_ne).mp hto
  have hae : hp =ᵐ[μ01] hm := (withDensity_eq_iff hpm hmm hp_fin).mp hwd_eq
  filter_upwards [hae] with x hx
  change ENNReal.ofReal (h x) = ENNReal.ofReal (-h x) at hx
  simp only [Pi.zero_apply]
  rcases le_total (h x) 0 with hle | hge
  · have h1 : ENNReal.ofReal (h x) = 0 := ENNReal.ofReal_of_nonpos hle
    rw [h1] at hx
    have h2 : -h x ≤ 0 := ENNReal.ofReal_eq_zero.mp hx.symm
    linarith
  · have h1 : ENNReal.ofReal (-h x) = 0 := ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hge)
    rw [h1] at hx
    have h2 : h x ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
    linarith

/-! ### Part 5: Cyclicity of `{V^(k+1) g : k ≥ 0}` in `L²(0, 1)` for `g ∈ K L` -/

private lemma memLp_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f I01) :
    MemLp f 2 μ01 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ?_ C ?_
  · exact (hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x (Set.Ioc_subset_Icc_self hx)

private noncomputable def toL2 {f : ℝ → ℝ} (hf : ContinuousOn f I01) : Lp ℝ 2 μ01 :=
  (memLp_of_continuousOn hf).toLp f

private lemma norm_toL2_eq_sqrt {f : ℝ → ℝ} (hf : ContinuousOn f I01) :
    ‖toL2 hf‖ = Real.sqrt (∫ x in (0 : ℝ)..1, (f x) ^ 2) := by
  have hsq : ‖toL2 hf‖ ^ 2 = ∫ x in (0 : ℝ)..1, (f x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le (by norm_num)]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_of_continuousOn hf).coeFn_toLp] with x hx
    simp only [toL2, RCLike.inner_apply, conj_trivial, hx, sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma integral_sq_eq_zero_imp_eq_zero {F : ℝ → ℝ} (hF : ContinuousOn F I01)
    (h0 : ∫ s in (0 : ℝ)..1, (F s) ^ 2 = 0) : ∀ s ∈ I01, F s = 0 := by
  intro s hs
  by_contra hne
  have hpos : 0 < (F s) ^ 2 := sq_pos_of_ne_zero hne
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := (0 : ℝ)) (b := 1) (by norm_num) continuousOn_const (hF.pow 2)
    (fun x _ => sq_nonneg (F x)) ⟨s, hs, hpos⟩
  simp only [intervalIntegral.integral_zero, Pi.pow_apply] at hlt
  linarith

private lemma measurePreserving_sub_Ioc (a : ℝ) :
    MeasurePreserving (fun u : ℝ => a - u) (volume.restrict (Set.Ioc 0 a))
      (volume.restrict (Set.Ioc 0 a)) := by
  have h1 : MeasurePreserving (fun u : ℝ => a - u) volume volume :=
    volume.measurePreserving_sub_left a
  have hpre : (fun u : ℝ => a - u) ⁻¹' Set.Ioc 0 a = Set.Ico 0 a := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith
  have h2 := h1.restrict_preimage (s := Set.Ioc 0 a) measurableSet_Ioc
  rw [hpre, Measure.restrict_congr_set Ico_ae_eq_Ioc] at h2
  exact h2

private lemma integrable_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : β → ℝ} {g : α → β}
    (hf : Integrable f ν) (hg : MeasurePreserving g μ ν) :
    Integrable (f ∘ g) μ :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving hg)

private lemma lp_coeFn_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ01) :
    (↑(∑ i ∈ s, f i) : ℝ → ℝ) =ᵐ[μ01] fun x => ∑ i ∈ s, (f i : ℝ → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ01] with x hx
    simp only [Finset.sum_empty]
    exact hx
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ t, f i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert hat]

private lemma cyclicity_ortho_eq_zero {L : ℝ} (hL : 1 ≤ L) {g : ℝ → ℝ}
    (hg : ContinuousOn g I01) (hg_ge : ∀ x ∈ I01, x ≤ g x) (hg_le : ∀ x ∈ I01, g x ≤ L)
    (h : Lp ℝ 2 μ01)
    (hortho : ∀ k : ℕ, ⟪h, toL2 (volterraIter_continuousOn hg (k + 1))⟫ = 0) :
    h = 0 := by
  have hh_mem : MemLp (h : ℝ → ℝ) 2 μ01 := Lp.memLp h
  have hh_int : Integrable (h : ℝ → ℝ) μ01 := hh_mem.integrable one_le_two
  let h0 : ℝ → ℝ := Set.indicator (Set.Ioc (0 : ℝ) 1) (h : ℝ → ℝ)
  let g0 : ℝ → ℝ := Set.indicator (Set.Ioc (0 : ℝ) 1) g
  have hh0_int : Integrable h0 volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hh_int
  have hg_nonneg : ∀ x ∈ I01, 0 ≤ g x := fun x hx => hx.1.trans (hg_ge x hx)
  have hg0_bound : ∀ t, |g0 t| ≤ L := fun t => by
    simp only [g0]
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht, abs_of_nonneg (hg_nonneg t (Set.Ioc_subset_Icc_self ht))]
      exact hg_le t (Set.Ioc_subset_Icc_self ht)
    · rw [Set.indicator_of_notMem ht, abs_zero]
      linarith
  have hg0_meas : AEStronglyMeasurable g0 volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
      ((hg.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  -- Define F(s) = ∫ t, h0 (t + s) * g0 t = ∫ u, h0 u * g0 (u - s)
  let F : ℝ → ℝ := fun s => ∫ u : ℝ, h0 u * g0 (u - s)
  -- Step 1: F is continuous on ℝ
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro s0
    refine MeasureTheory.continuousAt_of_dominated (bound := fun u => ‖h0 u‖ * L) ?_ ?_
      (hh0_int.norm.mul_const L) ?_
    · refine Eventually.of_forall fun s => ?_
      have hg0_shift : AEStronglyMeasurable (fun u => g0 (u - s)) volume :=
        hg0_meas.comp_quasiMeasurePreserving (measurePreserving_sub_right volume s).quasiMeasurePreserving
      exact hh0_int.aestronglyMeasurable.mul hg0_shift
    · refine Eventually.of_forall fun s => Eventually.of_forall fun u => ?_
      rw [norm_mul, Real.norm_eq_abs (g0 (u - s))]
      exact mul_le_mul_of_nonneg_left (hg0_bound (u - s)) (norm_nonneg _)
    · have hne1 : ∀ᵐ u : ℝ ∂volume, u ≠ s0 := by
        rw [ae_iff]; simp
      have hne2 : ∀ᵐ u : ℝ ∂volume, u ≠ s0 + 1 := by
        rw [ae_iff]; simp
      filter_upwards [hne1, hne2] with u hu1 hu2
      have hcg : ContinuousAt (fun s => g0 (u - s)) s0 := by
        rcases lt_or_gt_of_ne hu1 with hlt1 | hgt1
        · have hlt : u - s0 < 0 := sub_neg.mpr hlt1
          have hev : (fun s => g0 (u - s)) =ᶠ[𝓝 s0] fun _ => 0 := by
            filter_upwards [isOpen_Ioi.mem_nhds (sub_neg.mp hlt)] with s hs
            have : u - s ∉ Set.Ioc (0 : ℝ) 1 := fun h => not_lt.mpr h.1.le (sub_neg.mpr hs)
            exact Set.indicator_of_notMem this _
          exact continuousAt_const.congr hev.symm
        · rcases lt_or_gt_of_ne hu2 with hlt2 | hgt2
          · have hmem : u - s0 ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hgt1, by linarith⟩
            have hev : (fun s => g0 (u - s)) =ᶠ[𝓝 s0] fun s => g (u - s) := by
              have hopen : IsOpen {s : ℝ | u - s ∈ Set.Ioo (0 : ℝ) 1} :=
                isOpen_Ioo.preimage (continuous_const.sub continuous_id)
              filter_upwards [hopen.mem_nhds hmem] with s hs
              exact Set.indicator_of_mem (Set.Ioo_subset_Ioc_self hs) _
            have hc : ContinuousAt (fun s => g (u - s)) s0 :=
              (hg.continuousAt (Icc_mem_nhds hmem.1 hmem.2)).comp
                (continuous_const.sub continuous_id).continuousAt
            exact hc.congr hev.symm
          · have hgt : 1 < u - s0 := by linarith
            have hev : (fun s => g0 (u - s)) =ᶠ[𝓝 s0] fun _ => 0 := by
              have hopen : IsOpen {s : ℝ | 1 < u - s} :=
                isOpen_Ioi.preimage (continuous_const.sub continuous_id)
              filter_upwards [hopen.mem_nhds hgt] with s hs
              have : u - s ∉ Set.Ioc (0 : ℝ) 1 := fun h => not_lt.mpr h.2 hs
              exact Set.indicator_of_notMem this _
            exact continuousAt_const.congr hev.symm
      exact continuousAt_const.mul hcg
  -- Step 2: For every k : ℕ, ∫ s in 0..1, s^k * F s = 0
  have hF_moments : ∀ k : ℕ, ∫ s in (0 : ℝ)..1, s ^ k * F s = 0 := by
    intro k
    have h1 : ∫ x in Set.Ioc (0 : ℝ) 1, (h : ℝ → ℝ) x *
        OMA.S_mo_306069.volterra^[k + 1] g x = 0 := by
      have heq_inner : ∫ x in Set.Ioc (0 : ℝ) 1, (h : ℝ → ℝ) x *
          OMA.S_mo_306069.volterra^[k + 1] g x =
          ⟪h, toL2 (volterraIter_continuousOn hg (k + 1))⟫ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_of_continuousOn (volterraIter_continuousOn hg (k + 1))).coeFn_toLp] with x hx
        simp only [toL2, RCLike.inner_apply, conj_trivial, hx, mul_comm]
      exact heq_inner.trans (hortho k)
    -- Substitute Cauchy's formula and multiply by k!
    have h2 : ∫ x in Set.Ioc (0 : ℝ) 1, (h : ℝ → ℝ) x *
        (∫ t in (0 : ℝ)..x, (x - t) ^ k * g t) = 0 := by
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have heq : (k.factorial : ℝ) * (∫ x in Set.Ioc (0 : ℝ) 1, (h : ℝ → ℝ) x *
          OMA.S_mo_306069.volterra^[k + 1] g x) =
          ∫ x in Set.Ioc (0 : ℝ) 1, (h : ℝ → ℝ) x *
            (∫ t in (0 : ℝ)..x, (x - t) ^ k * g t) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        rw [volterraIter_cauchy k g hg x (Set.Ioc_subset_Icc_self hx)]
        rw [← mul_assoc, mul_comm (k.factorial : ℝ), mul_assoc, ← intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_congr fun t _ => ?_
        field_simp
      rw [← heq, h1, mul_zero]
    -- Rewrite h2 as double integral on volume.prod μ01 via x - t = s
    have hinner : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        (h : ℝ → ℝ) x * (∫ t in (0 : ℝ)..x, (x - t) ^ k * g t) =
        ∫ s in Set.Ioc (0 : ℝ) 1, s ^ k * (h0 x * g0 (x - s)) := by
      intro x hx
      have hsub : ∫ t in (0 : ℝ)..x, (x - t) ^ k * g t =
          ∫ s in (0 : ℝ)..x, s ^ k * g (x - s) := by
        have := intervalIntegral.integral_comp_sub_left (fun s => s ^ k * g (x - s)) x
          (a := (0 : ℝ)) (b := x)
        simp only [sub_self, sub_zero, sub_sub_cancel] at this
        exact this
      rw [hsub, intervalIntegral.integral_of_le hx.1.le, ← integral_const_mul]
      have hEq : ∫ s in Set.Ioc (0 : ℝ) 1, Set.indicator (Set.Ioc 0 x) (fun s => (h : ℝ → ℝ) x * (s ^ k * g (x - s))) s =
          ∫ s in Set.Ioc (0 : ℝ) 1, s ^ k * (h0 x * g0 (x - s)) := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [ae_iff.mpr (by
          have : {s : ℝ | ¬ s ≠ x} = {x} := by ext s; simp
          rw [this]; exact Real.volume_singleton)] with s hsx hs
        simp only [h0, g0, Set.indicator_of_mem hx]
        rcases lt_or_gt_of_ne hsx with hlt | hgt
        · have h1 : s ∈ Set.Ioc 0 x := ⟨hs.1, hlt.le⟩
          have h2 : x - s ∈ Set.Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr hlt, by linarith [hs.1, hx.2]⟩
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          ring
        · have h1 : s ∉ Set.Ioc 0 x := fun h => not_lt.mpr h.2 hgt
          have h2 : x - s ∉ Set.Ioc (0 : ℝ) 1 := fun h => not_lt.mpr h.1.le (sub_neg.mpr hgt)
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
          ring
      rw [← hEq, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hx.2)]
    have hprod_int : Integrable (fun p : ℝ × ℝ => p.2 ^ k * (h0 p.1 * g0 (p.1 - p.2)))
        (volume.prod μ01) := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => p.2 ^ k * (h0 p.1 * g0 (p.1 - p.2)))
          (volume.prod μ01) := by
        have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => p.2 ^ k) (volume.prod μ01) :=
          (continuous_snd.pow k).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => h0 p.1) (volume.prod μ01) :=
          hh0_int.aestronglyMeasurable.comp_fst
        have hm3 : AEStronglyMeasurable (fun p : ℝ × ℝ => g0 (p.1 - p.2)) (volume.prod μ01) := by
          have hq : Measure.QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 - p.2)
              (volume.prod μ01) volume := by
            have hmf : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
            refine ⟨hmf, ?_⟩
            refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
            rw [Measure.map_apply hmf hs, Measure.prod_apply (hmf hs)]
            have hslice : ∀ y : ℝ, μ01 {s_val : ℝ | y - s_val ∈ s} = 0 := fun y => by
              have hle : μ01 {s_val : ℝ | y - s_val ∈ s} ≤ volume {s_val : ℝ | y - s_val ∈ s} :=
                Measure.restrict_le_self _
              have hvol : volume {s_val : ℝ | y - s_val ∈ s} = 0 := by
                have hpre : {s_val : ℝ | y - s_val ∈ s} = (fun z => y - z) ⁻¹' s := rfl
                rw [hpre, (volume.measurePreserving_sub_left y).measure_preimage hs.nullMeasurableSet, hs0]
              exact nonpos_iff_eq_zero.mp (hle.trans_eq hvol)
            have hslice' : ∀ y : ℝ, μ01 (Prod.mk y ⁻¹' ((fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' s)) = 0 :=
              fun y => hslice y
            simp [hslice']
          exact hg0_meas.comp_quasiMeasurePreserving hq
        exact hm1.mul (hm2.mul hm3)
      have hdom : Integrable (fun p : ℝ × ℝ => ‖h0 p.1‖ * L) (volume.prod μ01) :=
        Integrable.mul_prod hh0_int.norm (integrable_const L)
      refine hdom.mono' hmeas ?_
      have h2ae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μ01), p.2 ∈ Set.Ioc (0 : ℝ) 1 :=
        (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := μ01)).ae
          (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [h2ae] with p hp
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hp.1.le k)]
      have hpk : p.2 ^ k ≤ 1 := pow_le_one₀ hp.1.le hp.2
      calc p.2 ^ k * (‖h0 p.1‖ * |g0 (p.1 - p.2)|)
          ≤ 1 * (‖h0 p.1‖ * L) := by
            gcongr
            exact hg0_bound _
        _ = ‖h0 p.1‖ * L := one_mul _
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have hswap := MeasureTheory.integral_integral_swap (μ := volume) (ν := μ01)
      (f := fun u s => s ^ k * (h0 u * g0 (u - s))) hprod_int
    have hrhs : ∫ s, s ^ k * F s ∂μ01 =
        ∫ s, (∫ u, s ^ k * (h0 u * g0 (u - s)) ∂volume) ∂μ01 := by
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [F, integral_const_mul]
    rw [hrhs, ← hswap]
    have hlhs : ∫ u, (∫ s, s ^ k * (h0 u * g0 (u - s)) ∂μ01) ∂volume =
        ∫ x in Set.Ioc (0 : ℝ) 1, (h : ℝ → ℝ) x * (∫ t in (0 : ℝ)..x, (x - t) ^ k * g t) := by
      have hzero_out : ∀ u, u ∉ Set.Ioc (0 : ℝ) 1 →
          (∫ s, s ^ k * (h0 u * g0 (u - s)) ∂μ01) = 0 := fun u hu => by
        simp [h0, Set.indicator_of_notMem hu]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
      exact setIntegral_congr_fun measurableSet_Ioc (fun x hx => (hinner x hx).symm)
    rw [hlhs, h2]
  -- Step 3: By Weierstrass, F = 0 on I01
  have hF_zero : ∀ s ∈ I01, F s = 0 := by
    have hpoly : ∀ p : Polynomial ℝ, ∫ s in (0 : ℝ)..1, p.eval s * F s = 0 := by
      intro p
      simp_rw [Polynomial.eval_eq_sum_range]
      have hrew : (fun s => (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * s ^ i) * F s) =
          fun s => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (s ^ i * F s) := by
        ext s; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_eq_zero fun i _ => ?_
        rw [intervalIntegral.integral_const_mul, hF_moments i, mul_zero]
      · intro i _
        exact ((continuous_const.mul ((continuous_id.pow i).mul hF_cont)).intervalIntegrable 0 1)
    have hsq0 : ∫ s in (0 : ℝ)..1, (F s) ^ 2 = 0 := by
      have hge : 0 ≤ ∫ s in (0 : ℝ)..1, (F s) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) (fun s _ => sq_nonneg _)
      have hle : ∫ s in (0 : ℝ)..1, (F s) ^ 2 ≤ 0 := by
        let A : ℝ := ∫ s in (0 : ℝ)..1, |F s|
        have hA : 0 ≤ A := intervalIntegral.integral_nonneg (by norm_num) (fun s _ => abs_nonneg _)
        by_contra hpos
        push Not at hpos
        let δ : ℝ := (∫ s in (0 : ℝ)..1, (F s) ^ 2) / (2 * (A + 1))
        have hδ : 0 < δ := div_pos hpos (by positivity)
        obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 F hF_cont.continuousOn δ hδ
        have hdiff : ∫ s in (0 : ℝ)..1, (F s) ^ 2 =
            ∫ s in (0 : ℝ)..1, (F s - p.eval s) * F s := by
          have : (fun s => (F s - p.eval s) * F s) = fun s => (F s) ^ 2 - p.eval s * F s := by
            ext s; ring
          rw [this, intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun s => (F s) ^ 2).intervalIntegrable 0 1)
            ((by fun_prop : Continuous fun s => p.eval s * F s).intervalIntegrable 0 1),
            hpoly p, sub_zero]
        have hbound : ∫ s in (0 : ℝ)..1, (F s) ^ 2 ≤ δ * A := by
          rw [hdiff]
          calc ∫ s in (0 : ℝ)..1, (F s - p.eval s) * F s
              ≤ ∫ s in (0 : ℝ)..1, δ * |F s| := by
                refine intervalIntegral.integral_mono_on (by norm_num)
                  (((hF_cont.sub p.continuous).mul hF_cont).intervalIntegrable 0 1)
                  ((continuous_const.mul hF_cont.abs).intervalIntegrable 0 1)
                  fun s hs => ?_
                calc (F s - p.eval s) * F s
                    ≤ |(F s - p.eval s) * F s| := le_abs_self _
                  _ = |p.eval s - F s| * |F s| := by rw [abs_mul, abs_sub_comm]
                  _ ≤ δ * |F s| := mul_le_mul_of_nonneg_right (hp s hs).le (abs_nonneg _)
            _ = δ * A := intervalIntegral.integral_const_mul _ _
        have hstrict : δ * A < ∫ s in (0 : ℝ)..1, (F s) ^ 2 := by
          simp only [δ]
          have h2 : 0 < 2 * (A + 1) := by positivity
          rw [div_mul_eq_mul_div, div_lt_iff₀ h2]
          nlinarith
        linarith
      exact le_antisymm hle hge
    exact integral_sq_eq_zero_imp_eq_zero hF_cont.continuousOn hsq0
  -- Step 4: Laplace transform bound for htilde(u) = h(1 - u)
  let htilde : ℝ → ℝ := fun u => (h : ℝ → ℝ) (1 - u)
  have hhtilde_int : Integrable htilde μ01 :=
    integrable_comp_measurePreserving hh_int (measurePreserving_sub_Ioc 1)
  let I1 : ℝ := ∫ u in Set.Ioc (0 : ℝ) 1, |htilde u|
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ => abs_nonneg _
  -- Convolution of htilde and g vanishes on [0, 1]
  have hconv : ∀ r ∈ I01, ∫ t in Set.Ioc (0 : ℝ) r, htilde (r - t) * g t = 0 := by
    intro r hr
    have hFr : F (1 - r) = 0 := hF_zero (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hEq : F (1 - r) = ∫ t in Set.Ioc (0 : ℝ) r, htilde (r - t) * g t := by
      simp only [F]
      have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun u => h0 u * g0 (u - (1 - r))) (1 - r)
      rw [← hshift]
      simp only [add_sub_cancel_right]
      have hzero_out : ∀ t, t ∉ Set.Ioc (0 : ℝ) r → h0 (t + (1 - r)) * g0 t = 0 := fun t ht => by
        by_cases ht1 : t ∈ Set.Ioc (0 : ℝ) 1
        · have hnot : t + (1 - r) ∉ Set.Ioc (0 : ℝ) 1 := by
            intro hm
            exact ht ⟨ht1.1, by linarith [hm.2]⟩
          simp [h0, Set.indicator_of_notMem hnot]
        · simp [g0, Set.indicator_of_notMem ht1]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have ht1 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hr.2⟩
      have htr : t + (1 - r) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [ht.1, hr.2], by linarith [ht.2]⟩
      simp only [h0, g0, Set.indicator_of_mem htr, Set.indicator_of_mem ht1]
      have heq1 : 1 - (r - t) = t + (1 - r) := by ring
      simp [htilde, heq1]
    rw [← hEq, hFr]
  -- Laplace transform decay for s ≥ 1
  have hlaplace : ∀ s : ℝ, 1 ≤ s →
      |∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-s * u) * htilde u| ≤
        2 * Real.exp 1 * L * I1 * s ^ 2 * Real.exp (-s) := by
    intro s hs
    let Lh : ℝ := ∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-s * u) * htilde u
    let Lg : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-s * t) * g t
    have hLh_int : Integrable (fun u => Real.exp (-s * u) * htilde u) μ01 := by
      refine hhtilde_int.bdd_mul (c := 1) (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
    have hLg_int : Integrable (fun t => Real.exp (-s * t) * g t) μ01 :=
      (memLp_of_continuousOn ((by fun_prop : Continuous fun t => Real.exp (-s * t)).continuousOn.mul hg)).integrable one_le_two
    -- Product equals double integral over Ioc 0 1 × Ioc 0 1
    have hprod_eq : Lh * Lg =
        ∫ p : ℝ × ℝ, Real.exp (-s * (p.1 + p.2)) * (htilde p.1 * g p.2) ∂(μ01.prod μ01) := by
      rw [show Lh * Lg = (∫ u, Real.exp (-s * u) * htilde u ∂μ01) *
          (∫ t, Real.exp (-s * t) * g t ∂μ01) from rfl]
      rw [← MeasureTheory.integral_prod_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [show -s * (p.1 + p.2) = -s * p.1 + -s * p.2 by ring, Real.exp_add]
      ring
    -- Split into p.1 + p.2 ≤ 1 and 1 < p.1 + p.2
    let S_le : Set (ℝ × ℝ) := {p | p.1 + p.2 ≤ 1}
    let S_gt : Set (ℝ × ℝ) := {p | 1 < p.1 + p.2}
    have hS_le_meas : MeasurableSet S_le := measurableSet_le (measurable_fst.add measurable_snd) measurable_const
    have hS_gt_meas : MeasurableSet S_gt := measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
    have hf_prod_int : Integrable (fun p : ℝ × ℝ => Real.exp (-s * (p.1 + p.2)) * (htilde p.1 * g p.2))
        (μ01.prod μ01) := by
      have h1 := Integrable.mul_prod hLh_int hLg_int
      refine h1.congr (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [show -s * (p.1 + p.2) = -s * p.1 + -s * p.2 by ring, Real.exp_add]
      ring
    have hsplit : ∫ p, Real.exp (-s * (p.1 + p.2)) * (htilde p.1 * g p.2) ∂(μ01.prod μ01) =
        (∫ p in S_le, Real.exp (-s * (p.1 + p.2)) * (htilde p.1 * g p.2) ∂(μ01.prod μ01)) +
        (∫ p in S_gt, Real.exp (-s * (p.1 + p.2)) * (htilde p.1 * g p.2) ∂(μ01.prod μ01)) := by
      have hdisj : Disjoint S_le S_gt :=
        Set.disjoint_left.mpr fun p (h1 : p.1 + p.2 ≤ 1) (h2 : 1 < p.1 + p.2) => not_lt.mpr h1 h2
      rw [← setIntegral_union hdisj hS_gt_meas hf_prod_int.integrableOn hf_prod_int.integrableOn]
      have hunion : S_le ∪ S_gt = Set.univ := by
        ext p; simp [S_le, S_gt, le_or_gt]
      rw [hunion, setIntegral_univ]
    -- Show integral over S_le is 0
    have hSle_zero : ∫ p in S_le, Real.exp (-s * (p.1 + p.2)) * (htilde p.1 * g p.2) ∂(μ01.prod μ01) = 0 := by
      rw [← integral_indicator hS_le_meas]
      rw [MeasureTheory.integral_prod_symm _ (hf_prod_int.indicator hS_le_meas)]
      let htilde0 : ℝ → ℝ := Set.indicator (Set.Ioc (0 : ℝ) 1) htilde
      have hht0_int : Integrable htilde0 volume :=
        (integrable_indicator_iff measurableSet_Ioc).mpr hhtilde_int
      let Ψ : ℝ × ℝ → ℝ := fun p =>
        Set.indicator {q : ℝ × ℝ | q.1 < q.2}
          (fun q => Real.exp (-s * q.2) * (htilde0 (q.2 - q.1) * g q.1)) p
      have hinner_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          (∫ u, Set.indicator S_le
            (fun p : ℝ × ℝ => Real.exp (-s * (p.1 + p.2)) * (htilde p.1 * g p.2)) (u, t) ∂μ01) =
          ∫ r, Ψ (t, r) ∂μ01 := by
        intro t ht
        have h1 : ∫ u, Set.indicator S_le
            (fun p : ℝ × ℝ => Real.exp (-s * (p.1 + p.2)) * (htilde p.1 * g p.2)) (u, t) ∂μ01 =
            ∫ u in Set.Ioc 0 (1 - t), Real.exp (-s * (u + t)) * (htilde u * g t) := by
          have hcongr : ∫ u, Set.indicator S_le
              (fun p : ℝ × ℝ => Real.exp (-s * (p.1 + p.2)) * (htilde p.1 * g p.2)) (u, t) ∂μ01 =
              ∫ u in Set.Ioc (0 : ℝ) 1, Set.indicator (Set.Ioc 0 (1 - t))
                (fun u => Real.exp (-s * (u + t)) * (htilde u * g t)) u := by
            refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
            by_cases hle : u + t ≤ 1
            · have hm1 : (u, t) ∈ S_le := hle
              have hm2 : u ∈ Set.Ioc 0 (1 - t) := ⟨hu.1, by linarith⟩
              rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
            · have hm1 : (u, t) ∉ S_le := hle
              have hm2 : u ∉ Set.Ioc 0 (1 - t) := fun h => hle (by linarith [h.2])
              rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
          rw [hcongr, setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (by linarith [ht.1]))]
        have h2 : ∫ u in Set.Ioc 0 (1 - t), Real.exp (-s * (u + t)) * (htilde u * g t) =
            ∫ r in Set.Ioc t 1, Real.exp (-s * r) * (htilde (r - t) * g t) := by
          rw [← intervalIntegral.integral_of_le (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t),
            ← intervalIntegral.integral_of_le ht.2]
          have hcomp := intervalIntegral.integral_comp_add_right
            (fun r => Real.exp (-s * r) * (htilde (r - t) * g t)) t (a := (0 : ℝ)) (b := 1 - t)
          simp only [zero_add, sub_add_cancel, add_sub_cancel_right] at hcomp
          exact hcomp
        have h3 : ∫ r in Set.Ioc t 1, Real.exp (-s * r) * (htilde (r - t) * g t) =
            ∫ r, Ψ (t, r) ∂μ01 := by
          rw [← Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left ht.1.le),
            ← setIntegral_indicator measurableSet_Ioc]
          refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
          by_cases hlt : t < r
          · have hm1 : r ∈ Set.Ioc t 1 := ⟨hlt, hr.2⟩
            have hm2 : (t, r) ∈ {q : ℝ × ℝ | q.1 < q.2} := hlt
            have hm3 : r - t ∈ Set.Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr hlt, by linarith [ht.1, hr.2]⟩
            simp only [Ψ, Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, htilde0,
              Set.indicator_of_mem hm3]
          · have hm1 : r ∉ Set.Ioc t 1 := fun h => hlt h.1
            have hm2 : (t, r) ∉ {q : ℝ × ℝ | q.1 < q.2} := hlt
            simp only [Ψ, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
        rw [h1, h2, h3]
      have hPsi_int : Integrable Ψ (μ01.prod μ01) := by
        have hq : Measure.QuasiMeasurePreserving (fun p : ℝ × ℝ => p.2 - p.1)
            (μ01.prod μ01) volume := by
          have hmf : Measurable (fun p : ℝ × ℝ => p.2 - p.1) := measurable_snd.sub measurable_fst
          refine ⟨hmf, ?_⟩
          refine Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_
          rw [Measure.map_apply hmf hE, Measure.prod_apply (hmf hE)]
          have hslice : ∀ t : ℝ, μ01 {r : ℝ | r - t ∈ E} = 0 := fun t => by
            have hle : μ01 {r : ℝ | r - t ∈ E} ≤ volume {r : ℝ | r - t ∈ E} :=
              Measure.restrict_le_self _
            have hvol : volume {r : ℝ | r - t ∈ E} = 0 := by
              have hpre : {r : ℝ | r - t ∈ E} = (fun r => r - t) ⁻¹' E := rfl
              rw [hpre, (measurePreserving_sub_right volume t).measure_preimage hE.nullMeasurableSet, hE0]
            exact nonpos_iff_eq_zero.mp (hle.trans_eq hvol)
          have hslice' : ∀ t : ℝ, μ01 (Prod.mk t ⁻¹' ((fun p : ℝ × ℝ => p.2 - p.1) ⁻¹' E)) = 0 :=
            fun t => hslice t
          simp [hslice']
        have hmeas : AEStronglyMeasurable Ψ (μ01.prod μ01) := by
          refine AEStronglyMeasurable.indicator ?_ (measurableSet_lt measurable_fst measurable_snd)
          have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.exp (-s * p.2)) (μ01.prod μ01) :=
            (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-s * p.2)).aestronglyMeasurable
          have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => htilde0 (p.2 - p.1)) (μ01.prod μ01) :=
            hht0_int.aestronglyMeasurable.comp_quasiMeasurePreserving hq
          have hm3 : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1) (μ01.prod μ01) :=
            ((hg.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).comp_fst
          exact hm1.mul (hm2.mul hm3)
        refine ⟨hmeas, ?_⟩
        rw [HasFiniteIntegral, lintegral_prod _ hmeas.enorm]
        have hbound_inner : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
            ∫⁻ r, ‖Ψ (t, r)‖ₑ ∂μ01 ≤ ENNReal.ofReal L * ∫⁻ u, ‖htilde0 u‖ₑ ∂volume := by
          intro t ht
          calc ∫⁻ r, ‖Ψ (t, r)‖ₑ ∂μ01
              ≤ ∫⁻ r, ENNReal.ofReal L * ‖htilde0 (r - t)‖ₑ ∂μ01 := by
                refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun r hr => ?_)
                by_cases hlt : t < r
                · simp only [Ψ, Set.indicator_of_mem (show (t, r) ∈ {q : ℝ × ℝ | q.1 < q.2} from hlt)]
                  rw [enorm_mul, enorm_mul, Real.enorm_eq_ofReal_abs (Real.exp _),
                    Real.enorm_eq_ofReal_abs (g t)]
                  have hexp : ENNReal.ofReal |Real.exp (-s * r)| ≤ 1 := by
                    rw [abs_of_pos (Real.exp_pos _)]
                    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))
                  have hgbd : ENNReal.ofReal |g t| ≤ ENNReal.ofReal L := by
                    rw [abs_of_nonneg (hg_nonneg t (Set.Ioc_subset_Icc_self ht))]
                    exact ENNReal.ofReal_le_ofReal (hg_le t (Set.Ioc_subset_Icc_self ht))
                  calc ENNReal.ofReal |Real.exp (-s * r)| * (‖htilde0 (r - t)‖ₑ * ENNReal.ofReal |g t|)
                      ≤ 1 * (‖htilde0 (r - t)‖ₑ * ENNReal.ofReal L) := by gcongr
                    _ = ENNReal.ofReal L * ‖htilde0 (r - t)‖ₑ := by rw [one_mul, mul_comm]
                · simp [Ψ, Set.indicator_of_notMem (show (t, r) ∉ {q : ℝ × ℝ | q.1 < q.2} from hlt)]
            _ = ENNReal.ofReal L * ∫⁻ r, ‖htilde0 (r - t)‖ₑ ∂μ01 := lintegral_const_mul' _ _ (by simp)
            _ ≤ ENNReal.ofReal L * ∫⁻ r, ‖htilde0 (r - t)‖ₑ ∂volume := by
                gcongr
                exact Measure.restrict_le_self
            _ = ENNReal.ofReal L * ∫⁻ u, ‖htilde0 u‖ₑ ∂volume := by
                congr 1
                exact lintegral_sub_right_eq_self (fun u => ‖htilde0 u‖ₑ) t
        calc ∫⁻ t, (∫⁻ r, ‖Ψ (t, r)‖ₑ ∂μ01) ∂μ01
            ≤ ∫⁻ _t, (ENNReal.ofReal L * ∫⁻ u, ‖htilde0 u‖ₑ ∂volume) ∂μ01 :=
              setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hbound_inner)
          _ = (ENNReal.ofReal L * ∫⁻ u, ‖htilde0 u‖ₑ ∂volume) * μ01 Set.univ := lintegral_const _
          _ < ∞ := by
              refine ENNReal.mul_lt_top ?_ (measure_lt_top μ01 Set.univ)
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hht0_int.hasFiniteIntegral
      have hstep1 : ∫ t, (∫ u, Set.indicator S_le
            (fun p : ℝ × ℝ => Real.exp (-s * (p.1 + p.2)) * (htilde p.1 * g p.2)) (u, t) ∂μ01) ∂μ01 =
          ∫ t, (∫ r, Ψ (t, r) ∂μ01) ∂μ01 :=
        setIntegral_congr_fun measurableSet_Ioc hinner_eq
      rw [hstep1, MeasureTheory.integral_integral_swap hPsi_int]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have hinner_r : ∫ t, Ψ (t, r) ∂μ01 =
          Real.exp (-s * r) * ∫ t in Set.Ioc (0 : ℝ) r, htilde (r - t) * g t := by
        rw [← integral_const_mul]
        have hlt_eq : ∫ t in Set.Ioc (0 : ℝ) r, Real.exp (-s * r) * (htilde (r - t) * g t) =
            ∫ t in Set.Ioo (0 : ℝ) r, Real.exp (-s * r) * (htilde (r - t) * g t) :=
          (setIntegral_congr_set Ioo_ae_eq_Ioc).symm
        rw [hlt_eq, ← Set.inter_eq_right.mpr (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hr.2)),
          ← setIntegral_indicator measurableSet_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        by_cases hlt : t < r
        · have hm1 : t ∈ Set.Ioo (0 : ℝ) r := ⟨ht.1, hlt⟩
          have hm2 : (t, r) ∈ {q : ℝ × ℝ | q.1 < q.2} := hlt
          have hm3 : r - t ∈ Set.Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr hlt, by linarith [ht.1, hr.2]⟩
          simp only [Ψ, Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, htilde0,
            Set.indicator_of_mem hm3]
        · have hm1 : t ∉ Set.Ioo (0 : ℝ) r := fun h => hlt h.2
          have hm2 : (t, r) ∉ {q : ℝ × ℝ | q.1 < q.2} := hlt
          simp only [Ψ, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
      rw [hinner_r, hconv r (Set.Ioc_subset_Icc_self hr), mul_zero]
    -- Bound integral over S_gt
    have hSgt_bound : |∫ p in S_gt, Real.exp (-s * (p.1 + p.2)) * (htilde p.1 * g p.2) ∂(μ01.prod μ01)| ≤
        Real.exp (-s) * L * I1 := by
      rw [← integral_indicator hS_gt_meas]
      calc |∫ p, Set.indicator S_gt (fun p : ℝ × ℝ => Real.exp (-s * (p.1 + p.2)) * (htilde p.1 * g p.2)) p ∂(μ01.prod μ01)|
          = ‖∫ p, Set.indicator S_gt (fun p : ℝ × ℝ => Real.exp (-s * (p.1 + p.2)) * (htilde p.1 * g p.2)) p ∂(μ01.prod μ01)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ p, ‖Set.indicator S_gt (fun p : ℝ × ℝ => Real.exp (-s * (p.1 + p.2)) * (htilde p.1 * g p.2)) p‖ ∂(μ01.prod μ01) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ p, (Real.exp (-s) * L * |htilde p.1|) ∂(μ01.prod μ01) := by
            refine integral_mono_ae (hf_prod_int.indicator hS_gt_meas).norm
              ((hhtilde_int.abs.const_mul (Real.exp (-s) * L)).comp_fst μ01) ?_
            have hae : ∀ᵐ p ∂(μ01.prod μ01), p.2 ∈ Set.Ioc (0 : ℝ) 1 :=
              Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
            filter_upwards [hae] with p hp
            by_cases hmem : p ∈ S_gt
            · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_pos (Real.exp_pos _), abs_of_nonneg (hg_nonneg p.2 (Set.Ioc_subset_Icc_self hp))]
              have hexp : Real.exp (-s * (p.1 + p.2)) ≤ Real.exp (-s) :=
                Real.exp_le_exp.mpr (by nlinarith [show (1 : ℝ) < p.1 + p.2 from hmem])
              have hgl : g p.2 ≤ L := hg_le p.2 (Set.Ioc_subset_Icc_self hp)
              have hnn : 0 ≤ |htilde p.1| * g p.2 :=
                mul_nonneg (abs_nonneg _) (hg_nonneg p.2 (Set.Ioc_subset_Icc_self hp))
              calc Real.exp (-s * (p.1 + p.2)) * (|htilde p.1| * g p.2)
                  ≤ Real.exp (-s) * (|htilde p.1| * L) := by gcongr
                _ = Real.exp (-s) * L * |htilde p.1| := by ring
            · rw [Set.indicator_of_notMem hmem, norm_zero]
              positivity
        _ = Real.exp (-s) * L * I1 := by
            rw [MeasureTheory.integral_prod _ ((hhtilde_int.abs.const_mul (Real.exp (-s) * L)).comp_fst μ01)]
            simp only [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
              sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul, integral_const_mul, I1]
    -- Lower bound on Lg
    have hLg_lower : Real.exp (-1) / (2 * s ^ 2) ≤ Lg := by
      have hspos : 0 < s := by linarith
      have h1s_le : 1 / s ≤ 1 := (div_le_one hspos).mpr hs
      have h1s_nn : 0 ≤ 1 / s := by positivity
      have hsub_le : ∫ t in Set.Ioc 0 (1 / s), Real.exp (-s * t) * g t ≤ Lg := by
        refine setIntegral_mono_set hLg_int ?_ (Eventually.of_forall (Set.Ioc_subset_Ioc_right h1s_le))
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact mul_nonneg (Real.exp_pos _).le (hg_nonneg t (Set.Ioc_subset_Icc_self ht))
      have hmono : ∫ t in Set.Ioc 0 (1 / s), Real.exp (-1) * t ≤
          ∫ t in Set.Ioc 0 (1 / s), Real.exp (-s * t) * g t := by
        refine setIntegral_mono_on
          ((by fun_prop : Continuous fun t : ℝ => Real.exp (-1) * t).integrableOn_Ioc)
          (IntegrableOn.mono_set hLg_int (Set.Ioc_subset_Ioc_right h1s_le))
          measurableSet_Ioc fun t ht => ?_
        have ht1 : t ∈ I01 := ⟨ht.1.le, ht.2.trans h1s_le⟩
        have hexp : Real.exp (-1) ≤ Real.exp (-s * t) := by
          apply Real.exp_le_exp.mpr
          have hst : s * t ≤ 1 := by
            calc s * t ≤ s * (1 / s) := mul_le_mul_of_nonneg_left ht.2 hspos.le
              _ = 1 := mul_one_div_cancel hspos.ne'
          linarith
        have hgt : t ≤ g t := hg_ge t ht1
        exact mul_le_mul hexp hgt ht.1.le (Real.exp_pos _).le
      have heval : ∫ t in Set.Ioc 0 (1 / s), Real.exp (-1) * t = Real.exp (-1) / (2 * s ^ 2) := by
        rw [← intervalIntegral.integral_of_le h1s_nn, intervalIntegral.integral_const_mul,
          integral_id]
        field_simp
        ring
      linarith
    -- Combine product bound and lower bound on Lg
    have hprod_bound : |Lh| * Lg ≤ Real.exp (-s) * L * I1 := by
      have hLg_pos : 0 < Lg := lt_of_lt_of_le (by positivity) hLg_lower
      rw [← abs_of_pos hLg_pos, ← abs_mul, hprod_eq, hsplit, hSle_zero, zero_add]
      exact hSgt_bound
    have hLg_pos : 0 < Lg := lt_of_lt_of_le (by positivity) hLg_lower
    have h1 : |Lh| * (Real.exp (-1) / (2 * s ^ 2)) ≤ Real.exp (-s) * L * I1 :=
      le_trans (mul_le_mul_of_nonneg_left hLg_lower (abs_nonneg _)) hprod_bound
    have hpos_fac : 0 < Real.exp (-1) / (2 * s ^ 2) := by positivity
    calc |Lh|
        ≤ (Real.exp (-s) * L * I1) / (Real.exp (-1) / (2 * s ^ 2)) :=
          (le_div_iff₀ hpos_fac).mpr h1
      _ = 2 * Real.exp 1 * L * I1 * s ^ 2 * Real.exp (-s) := by
          rw [Real.exp_neg 1]
          field_simp
  -- Step 5: Apply Mikusiński's Lemma on every [0, a] with 0 < a < 1
  have hprim_Ioo : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∫ u in (0 : ℝ)..y, htilde u = 0 := by
    intro y hy
    let a : ℝ := (y + 1) / 2
    have ha_def : a = (y + 1) / 2 := rfl
    have ha0 : 0 < a := by linarith [hy.1, ha_def]
    have ha1 : a < 1 := by linarith [hy.2, ha_def]
    have hya : y < a := by linarith [hy.2, ha_def]
    let H : ℝ → ℝ := fun t => htilde (a - t)
    have hH_int : IntegrableOn H (Set.Ioc 0 a) volume :=
      integrable_comp_measurePreserving (f := htilde)
        (IntegrableOn.mono_set hhtilde_int (Set.Ioc_subset_Ioc_right ha1.le))
        (measurePreserving_sub_Ioc a)
    let M : ℝ := 2 * Real.exp 1 * L * I1 * (4 / (1 - a) ^ 2) + I1
    have hM_nn : 0 ≤ M := by positivity
    have hM_bound : ∀ n : ℕ, 1 ≤ n →
        |∫ t in (0 : ℝ)..a, Real.exp ((n : ℝ) * t) * H t| ≤ M := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have hcomp : ∫ t in (0 : ℝ)..a, Real.exp ((n : ℝ) * t) * H t =
          ∫ u in (0 : ℝ)..a, Real.exp ((n : ℝ) * (a - u)) * htilde u := by
        have := intervalIntegral.integral_comp_sub_left
          (fun u => Real.exp ((n : ℝ) * (a - u)) * htilde u) a (a := (0 : ℝ)) (b := a)
        simp only [sub_self, sub_zero, sub_sub_cancel] at this
        exact this
      rw [hcomp]
      have hsplit_int : (∫ u in Set.Ioc 0 a, Real.exp (-(n : ℝ) * u) * htilde u) =
          (∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-(n : ℝ) * u) * htilde u) -
          (∫ u in Set.Ioc a 1, Real.exp (-(n : ℝ) * u) * htilde u) := by
        have hint : Integrable (fun u => Real.exp (-(n : ℝ) * u) * htilde u) μ01 := by
          refine hhtilde_int.bdd_mul (c := 1) (by fun_prop) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
        have hunion := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (le_refl a)) measurableSet_Ioc
          (IntegrableOn.mono_set hint (Set.Ioc_subset_Ioc_right ha1.le))
          (IntegrableOn.mono_set hint (Set.Ioc_subset_Ioc_left ha0.le))
        rw [Set.Ioc_union_Ioc_eq_Ioc ha0.le ha1.le] at hunion
        linarith
      have hfactor : ∫ u in (0 : ℝ)..a, Real.exp ((n : ℝ) * (a - u)) * htilde u =
          Real.exp ((n : ℝ) * a) * (∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-(n : ℝ) * u) * htilde u) -
          (∫ u in Set.Ioc a 1, Real.exp ((n : ℝ) * (a - u)) * htilde u) := by
        rw [intervalIntegral.integral_of_le ha0.le]
        have hrew1 : ∫ u in Set.Ioc 0 a, Real.exp ((n : ℝ) * (a - u)) * htilde u =
            Real.exp ((n : ℝ) * a) * ∫ u in Set.Ioc 0 a, Real.exp (-(n : ℝ) * u) * htilde u := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
          rw [← mul_assoc, ← Real.exp_add]
          congr 2; ring
        have hrew2 : ∫ u in Set.Ioc a 1, Real.exp ((n : ℝ) * (a - u)) * htilde u =
            Real.exp ((n : ℝ) * a) * ∫ u in Set.Ioc a 1, Real.exp (-(n : ℝ) * u) * htilde u := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
          rw [← mul_assoc, ← Real.exp_add]
          congr 2; ring
        rw [hrew1, hsplit_int, mul_sub, hrew2]
      rw [hfactor]
      have hterm1 : |Real.exp ((n : ℝ) * a) *
            ∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-(n : ℝ) * u) * htilde u| ≤
          2 * Real.exp 1 * L * I1 * (4 / (1 - a) ^ 2) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hlap := hlaplace (n : ℝ) hn1
        have hexp_decay : (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * (1 - a)) ≤ 4 / (1 - a) ^ 2 := by
          have hc : 0 < 1 - a := sub_pos.mpr ha1
          have hy_nn : 0 ≤ (n : ℝ) * (1 - a) / 2 := by positivity
          have hle1 : (n : ℝ) * (1 - a) / 2 ≤ Real.exp ((n : ℝ) * (1 - a) / 2) := by
            linarith [Real.add_one_le_exp ((n : ℝ) * (1 - a) / 2)]
          have hsq : ((n : ℝ) * (1 - a) / 2) ^ 2 ≤ Real.exp ((n : ℝ) * (1 - a)) := by
            have := mul_self_le_mul_self hy_nn hle1
            rw [← Real.exp_add, add_halves] at this
            simpa [sq] using this
          rw [show -(n : ℝ) * (1 - a) = -((n : ℝ) * (1 - a)) by ring, Real.exp_neg]
          rw [mul_inv_le_iff₀ (Real.exp_pos _)]
          have h1 : (n : ℝ) ^ 2 ≤ 4 / (1 - a) ^ 2 * ((n : ℝ) * (1 - a) / 2) ^ 2 := by
            field_simp
            ring_nf
            rfl
          exact h1.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
        calc Real.exp ((n : ℝ) * a) * |∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-(n : ℝ) * u) * htilde u|
            ≤ Real.exp ((n : ℝ) * a) * (2 * Real.exp 1 * L * I1 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ))) :=
              mul_le_mul_of_nonneg_left hlap (Real.exp_pos _).le
          _ = 2 * Real.exp 1 * L * I1 * ((n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * (1 - a))) := by
              have : Real.exp ((n : ℝ) * a) * Real.exp (-(n : ℝ)) = Real.exp (-(n : ℝ) * (1 - a)) := by
                rw [← Real.exp_add]; congr 1; ring
              calc Real.exp ((n : ℝ) * a) * (2 * Real.exp 1 * L * I1 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ)))
                  = 2 * Real.exp 1 * L * I1 * ((n : ℝ) ^ 2 * (Real.exp ((n : ℝ) * a) * Real.exp (-(n : ℝ)))) := by ring
                _ = 2 * Real.exp 1 * L * I1 * ((n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * (1 - a))) := by rw [this]
          _ ≤ 2 * Real.exp 1 * L * I1 * (4 / (1 - a) ^ 2) :=
              mul_le_mul_of_nonneg_left hexp_decay (by positivity)
      have hterm2 : |∫ u in Set.Ioc a 1, Real.exp ((n : ℝ) * (a - u)) * htilde u| ≤ I1 := by
        calc |∫ u in Set.Ioc a 1, Real.exp ((n : ℝ) * (a - u)) * htilde u|
            = ‖∫ u in Set.Ioc a 1, Real.exp ((n : ℝ) * (a - u)) * htilde u‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ u in Set.Ioc a 1, ‖Real.exp ((n : ℝ) * (a - u)) * htilde u‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ u in Set.Ioc a 1, |htilde u| := by
              refine setIntegral_mono_on ?_
                (IntegrableOn.mono_set hhtilde_int.abs (Set.Ioc_subset_Ioc_left ha0.le))
                measurableSet_Ioc fun u hu => ?_
              · refine ((IntegrableOn.mono_set hhtilde_int (Set.Ioc_subset_Ioc_left ha0.le)).bdd_mul
                  (c := 1) (by fun_prop) ?_).norm
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                exact Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
              · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hu.1]))
          _ ≤ I1 := setIntegral_mono_set hhtilde_int.abs
              (Eventually.of_forall fun _ => abs_nonneg _)
              (Eventually.of_forall (Set.Ioc_subset_Ioc_left ha0.le))
      calc |Real.exp ((n : ℝ) * a) * (∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-(n : ℝ) * u) * htilde u) -
              ∫ u in Set.Ioc a 1, Real.exp ((n : ℝ) * (a - u)) * htilde u|
          ≤ |Real.exp ((n : ℝ) * a) * (∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-(n : ℝ) * u) * htilde u)| +
              |∫ u in Set.Ioc a 1, Real.exp ((n : ℝ) * (a - u)) * htilde u| := abs_sub _ _
        _ ≤ M := add_le_add hterm1 hterm2
    have hmik := mikusinski_lemma ha0 hH_int hM_nn hM_bound (x := a - y) ⟨by linarith [hya], by linarith [hy.1]⟩
    have hcomp_y := intervalIntegral.integral_comp_sub_left htilde a (a := a - y) (b := a)
    simp only [sub_self, sub_sub_cancel] at hcomp_y
    rw [← hcomp_y]
    exact hmik
  -- Extend from Ioo 0 1 to Icc 0 1 by continuity of primitive
  have hprim_Icc : ∀ y ∈ I01, ∫ u in (0 : ℝ)..y, htilde u = 0 := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · simp
    rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · have hint : IntegrableOn htilde (Set.uIcc 0 1) volume := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), integrableOn_Icc_iff_integrableOn_Ioc]
        exact hhtilde_int
      have hcont := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hint
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hcont
      have hlim : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) atTop (nhds 1) := by
        have h0 : Tendsto (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ)) atTop (nhds 0) :=
          tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
        simpa using tendsto_const_nhds.sub h0
      have hmem : ∀ n : ℕ, (1 : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun n => by
        have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
        have hlt1 : 1 / ((n + 2 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one hpos]
          have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
          linarith
        exact ⟨by linarith, by linarith [div_pos one_pos hpos]⟩
      have htend : Tendsto (fun n : ℕ => ∫ u in (0 : ℝ)..(1 - 1 / ((n + 2 : ℕ) : ℝ)), htilde u)
          atTop (nhds (∫ u in (0 : ℝ)..1, htilde u)) := by
        have hcw := hcont 1 ⟨by norm_num, le_rfl⟩
        exact hcw.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hmem n)))
      have hzero_seq : (fun n : ℕ => ∫ u in (0 : ℝ)..(1 - 1 / ((n + 2 : ℕ) : ℝ)), htilde u) =
          fun _ => 0 := funext fun n => hprim_Ioo _ (hmem n)
      rw [hzero_seq] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    · exact hprim_Ioo y ⟨hy0, hy1⟩
  have hhtilde_zero : htilde =ᵐ[μ01] 0 := ae_eq_zero_of_forall_integral_eq_zero hhtilde_int hprim_Icc
  have hh_zero : (h : ℝ → ℝ) =ᵐ[μ01] 0 := by
    have := (measurePreserving_sub_Ioc 1).quasiMeasurePreserving.ae_eq_comp hhtilde_zero
    filter_upwards [this] with x hx
    simpa [htilde] using hx
  exact Lp.ext (hh_zero.trans (Lp.coeFn_zero ℝ 2 μ01).symm)

private lemma exists_approx_of_mem_K {L : ℝ} (hL : 1 ≤ L) {g : I01 →ᵇ ℝ} (hg : g ∈ K L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (b : Fin (M + 1) → ℝ),
      Real.sqrt (∫ x in (0 : ℝ)..1,
        (1 - ∑ k : Fin (M + 1), b k * OMA.S_mo_306069.volterra^[k.val + 1] (extI01 g) x) ^ 2) < δ := by
  have hg_cont : ContinuousOn (extI01 g) I01 := extI01_continuousOn g
  have hg_ge : ∀ x ∈ I01, x ≤ extI01 g x := fun x hx => by
    simp only [extI01, dif_pos hx]
    have h := (hg.2 ⟨0, by norm_num⟩ ⟨x, hx⟩ hx.1).1
    rw [hg.1, sub_zero, sub_zero] at h
    exact h
  have hg_le : ∀ x ∈ I01, extI01 g x ≤ L := fun x hx => by
    simp only [extI01, dif_pos hx]
    have h := (hg.2 ⟨0, by norm_num⟩ ⟨x, hx⟩ hx.1).2
    rw [hg.1, sub_zero, sub_zero] at h
    nlinarith [hx.2]
  let S : Submodule ℝ (Lp ℝ 2 μ01) :=
    Submodule.span ℝ (Set.range fun k : ℕ => toL2 (volterraIter_continuousOn hg_cont (k + 1)))
  have hS_orth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro h hh
    refine cyclicity_ortho_eq_zero hL hg_cont hg_ge hg_le h fun k => ?_
    rw [real_inner_comm]
    exact hh _ (Submodule.subset_span ⟨k, rfl⟩)
  have hS_dense : S.topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr hS_orth
  let oneL2 : Lp ℝ 2 μ01 := toL2 (continuousOn_const (c := (1 : ℝ)))
  have hone_mem : oneL2 ∈ S.topologicalClosure := by
    rw [hS_dense]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hone_mem
  obtain ⟨w, hwS, hw_dist⟩ := hone_mem δ hδ
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hwS
  obtain ⟨c, rfl⟩ := hwS
  let M : ℕ := c.support.sup id
  let b : Fin (M + 1) → ℝ := fun k => c k.val
  refine ⟨M, b, ?_⟩
  let fsum : ℝ → ℝ := fun x =>
    1 - ∑ k : Fin (M + 1), b k * OMA.S_mo_306069.volterra^[k.val + 1] (extI01 g) x
  have hfsum_cont : ContinuousOn fsum I01 := by
    refine continuousOn_const.sub ?_
    refine continuousOn_finsetSum _ fun k _ => ?_
    exact continuousOn_const.mul (volterraIter_continuousOn hg_cont (k.val + 1))
  have hL2_eq : toL2 hfsum_cont = oneL2 - c.sum (fun k r => r • toL2 (volterraIter_continuousOn hg_cont (k + 1))) := by
    have hsum_eq : c.sum (fun k r => r • toL2 (volterraIter_continuousOn hg_cont (k + 1))) =
        ∑ k : Fin (M + 1), b k • toL2 (volterraIter_continuousOn hg_cont (k.val + 1)) := by
      rw [Finsupp.sum]
      have hsub : c.support ⊆ Finset.range (M + 1) := fun k hk => by
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
      rw [Finset.sum_subset hsub (fun k _ hk => by simp [Finsupp.notMem_support_iff.mp hk])]
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hsum_eq]
    refine Lp.ext ?_
    have h1 := (memLp_of_continuousOn hfsum_cont).coeFn_toLp
    have h2 := Lp.coeFn_sub oneL2 (∑ k : Fin (M + 1), b k • toL2 (volterraIter_continuousOn hg_cont (k.val + 1)))
    have h3 := (memLp_of_continuousOn (continuousOn_const (c := (1 : ℝ)))).coeFn_toLp
    have h4 : (↑(∑ k : Fin (M + 1), b k • toL2 (volterraIter_continuousOn hg_cont (k.val + 1))) : ℝ → ℝ) =ᵐ[μ01]
        fun x => ∑ k : Fin (M + 1), b k * OMA.S_mo_306069.volterra^[k.val + 1] (extI01 g) x := by
      have hfin := lp_coeFn_finsetSum (Finset.univ : Finset (Fin (M + 1)))
        (fun k => b k • toL2 (volterraIter_continuousOn hg_cont (k.val + 1)))
      have hterm : ∀ k : Fin (M + 1),
          (↑(b k • toL2 (volterraIter_continuousOn hg_cont (k.val + 1))) : ℝ → ℝ) =ᵐ[μ01]
          fun x => b k * OMA.S_mo_306069.volterra^[k.val + 1] (extI01 g) x := fun k => by
        filter_upwards [Lp.coeFn_smul (b k) (toL2 (volterraIter_continuousOn hg_cont (k.val + 1))),
          (memLp_of_continuousOn (volterraIter_continuousOn hg_cont (k.val + 1))).coeFn_toLp] with x hx1 hx2
        simp only [toL2] at hx1 ⊢
        rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
      have hall : ∀ᵐ x ∂μ01, ∀ k : Fin (M + 1),
          (↑(b k • toL2 (volterraIter_continuousOn hg_cont (k.val + 1))) : ℝ → ℝ) x =
          b k * OMA.S_mo_306069.volterra^[k.val + 1] (extI01 g) x :=
        ae_all_iff.mpr hterm
      filter_upwards [hfin, hall] with x hx1 hx2
      rw [hx1]
      exact Finset.sum_congr rfl fun k _ => hx2 k
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    simp only [toL2, oneL2] at hx2 hx4 ⊢
    rw [hx1, hx2, Pi.sub_apply, hx3, hx4]
  rw [← norm_toL2_eq_sqrt hfsum_cont, hL2_eq, ← dist_eq_norm]
  exact hw_dist

end OMA_mo_306069

open OMA_mo_306069

theorem OMA.solution : type_of% @OMA.S_mo_306069.main := by
  intro L hL ε hε
  -- For each g : K L, choose M_g, b_g giving L² error < ε / 2
  have hchoice : ∀ g : K L,
      ∃ (M : ℕ) (b : Fin (M + 1) → ℝ),
        Real.sqrt (∫ x in (0 : ℝ)..1,
          (1 - ∑ k : Fin (M + 1), b k * OMA.S_mo_306069.volterra^[k.val + 1] (extI01 g.1) x) ^ 2) <
          ε / 2 :=
    fun g => exists_approx_of_mem_K hL g.2 (half_pos hε)
  classical
  let Mof : K L → ℕ := fun g => (hchoice g).choose
  let bof : ∀ g : K L, Fin (Mof g + 1) → ℝ := fun g => (hchoice g).choose_spec.choose
  have hspec : ∀ g : K L,
      Real.sqrt (∫ x in (0 : ℝ)..1,
        (1 - ∑ k : Fin (Mof g + 1), bof g k * OMA.S_mo_306069.volterra^[k.val + 1] (extI01 g.1) x) ^ 2) <
        ε / 2 :=
    fun g => (hchoice g).choose_spec.choose_spec
  let Sof : K L → ℝ := fun g =>
    ∑ k : Fin (Mof g + 1), |bof g k| / ((k.val + 1).factorial : ℝ)
  have hSof_nn : ∀ g : K L, 0 ≤ Sof g := fun g =>
    Finset.sum_nonneg fun k _ => by positivity
  let rof : K L → ℝ := fun g => ε / (2 * (Sof g + 1))
  have hrof_pos : ∀ g : K L, 0 < rof g := fun g => div_pos hε (by linarith [hSof_nn g])
  -- Extract a finite subcover of compact K L by balls Metric.ball g.1 (rof g)
  obtain ⟨Tf, hT_cov⟩ := (isCompact_K hL).elim_finite_subcover
    (fun g : K L => Metric.ball g.1 (rof g))
    (fun g => Metric.isOpen_ball)
    (fun g hg => Set.mem_iUnion.mpr ⟨⟨g, hg⟩, Metric.mem_ball_self (hrof_pos ⟨g, hg⟩)⟩)
  let C : ℝ := 1 + ∑ g ∈ Tf, ∑ k : Fin (Mof g + 1), |bof g k| / ((k.val + 2).factorial : ℝ)
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ g ∈ Tf, ∑ k : Fin (Mof g + 1), |bof g k| / ((k.val + 2).factorial : ℝ) :=
      Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun k _ => by positivity
    linarith
  refine ⟨C, hC_pos, fun f hf hfb => ?_⟩
  let gtilde : I01 →ᵇ ℝ := restrictI01 (volterra_continuousOn hf)
  have hgtilde_mem : gtilde ∈ K L := volterra_mem_K hf hfb
  obtain ⟨g, hgTf, hdist⟩ := Set.mem_iUnion₂.mp (hT_cov hgtilde_mem)
  rw [Metric.mem_ball] at hdist
  -- Build shifted coefficients a : Fin (Mof g + 3) → ℝ
  let M : ℕ := Mof g + 2
  let a : Fin (M + 1) → ℝ := fun j =>
    if hj : 2 ≤ j.val then bof g ⟨j.val - 2, by omega⟩ else 0
  have ha0 : a 0 = 0 := by
    change (if hj : 2 ≤ (0 : Fin (M + 1)).val then _ else 0) = 0
    exact dif_neg (by simp)
  have ha1 : a (Fin.succ (0 : Fin (Mof g + 2))) = 0 := by
    change (if hj : 2 ≤ (Fin.succ (0 : Fin (Mof g + 2))).val then _ else 0) = 0
    exact dif_neg (by simp)
  have ha2 : ∀ k : Fin (Mof g + 1), a k.succ.succ = bof g k := fun k => by
    change (if hj : 2 ≤ k.succ.succ.val then bof g ⟨k.succ.succ.val - 2, _⟩ else 0) = bof g k
    rw [dif_pos (by simp)]
    congr 1
  refine ⟨M, a, ?_, ?_⟩
  · -- Condition (1): ∑ |a j| / j! ≤ C
    have hsum_a : ∑ j : Fin (M + 1), |a j| / (j.val.factorial : ℝ) =
        ∑ k : Fin (Mof g + 1), |bof g k| / ((k.val + 2).factorial : ℝ) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ha0, ha1]
      simp only [abs_zero, zero_div, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ha2 k]
      simp [Nat.add_assoc]
    rw [hsum_a]
    have hle_T : ∑ k : Fin (Mof g + 1), |bof g k| / ((k.val + 2).factorial : ℝ) ≤
        ∑ g' ∈ Tf, ∑ k : Fin (Mof g' + 1), |bof g' k| / ((k.val + 2).factorial : ℝ) :=
      Finset.single_le_sum
        (f := fun g' : K L => ∑ k : Fin (Mof g' + 1), |bof g' k| / ((k.val + 2).factorial : ℝ))
        (fun g' _ => Finset.sum_nonneg fun k _ => by positivity) hgTf
    linarith
  · -- Condition (2): L² error ≤ ε
    have hsum_val : ∀ x ∈ I01,
        ∑ j : Fin (M + 1), a j * OMA.S_mo_306069.volterra^[j.val] f x =
        ∑ k : Fin (Mof g + 1), bof g k * OMA.S_mo_306069.volterra^[k.val + 1] (extI01 gtilde) x := by
      intro x hx
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ha0, ha1]
      simp only [zero_mul, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ha2 k]
      congr 1
      simp only [Fin.val_succ]
      rw [Function.iterate_succ_apply OMA.S_mo_306069.volterra (k.val + 1) f]
      refine volterraIter_congrOn (fun y hy => ?_) (k.val + 1) hx
      simp only [extI01, dif_pos hy]
      rfl
    have hint_eq : ∫ x in (0 : ℝ)..1,
        (1 - ∑ j : Fin (M + 1), a j * OMA.S_mo_306069.volterra^[j.val] f x) ^ 2 =
        ∫ x in (0 : ℝ)..1,
          (1 - ∑ k : Fin (Mof g + 1), bof g k * OMA.S_mo_306069.volterra^[k.val + 1] (extI01 gtilde) x) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      rw [hsum_val x hx]
    rw [hint_eq]
    -- Use triangle inequality in Lp ℝ 2 μ01
    let φ1 : ℝ → ℝ := fun x =>
      1 - ∑ k : Fin (Mof g + 1), bof g k * OMA.S_mo_306069.volterra^[k.val + 1] (extI01 g.1) x
    let φ2 : ℝ → ℝ := fun x =>
      ∑ k : Fin (Mof g + 1), bof g k *
        (OMA.S_mo_306069.volterra^[k.val + 1] (extI01 g.1) x -
          OMA.S_mo_306069.volterra^[k.val + 1] (extI01 gtilde) x)
    let φ : ℝ → ℝ := fun x =>
      1 - ∑ k : Fin (Mof g + 1), bof g k * OMA.S_mo_306069.volterra^[k.val + 1] (extI01 gtilde) x
    have hφ1_cont : ContinuousOn φ1 I01 := by
      refine continuousOn_const.sub (continuousOn_finsetSum _ fun k _ => ?_)
      exact continuousOn_const.mul (volterraIter_continuousOn (extI01_continuousOn g.1) (k.val + 1))
    have hφ2_cont : ContinuousOn φ2 I01 := by
      refine continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ?_
      exact (volterraIter_continuousOn (extI01_continuousOn g.1) (k.val + 1)).sub
        (volterraIter_continuousOn (extI01_continuousOn gtilde) (k.val + 1))
    have hφ_cont : ContinuousOn φ I01 := by
      refine continuousOn_const.sub (continuousOn_finsetSum _ fun k _ => ?_)
      exact continuousOn_const.mul (volterraIter_continuousOn (extI01_continuousOn gtilde) (k.val + 1))
    have hφ_eq : φ = fun x => φ1 x + φ2 x := by
      ext x
      simp only [φ, φ1, φ2, mul_sub, Finset.sum_sub_distrib]
      ring
    have htoL2_add : toL2 hφ_cont = toL2 hφ1_cont + toL2 hφ2_cont := by
      refine Lp.ext ?_
      filter_upwards [(memLp_of_continuousOn hφ_cont).coeFn_toLp,
        Lp.coeFn_add (toL2 hφ1_cont) (toL2 hφ2_cont),
        (memLp_of_continuousOn hφ1_cont).coeFn_toLp,
        (memLp_of_continuousOn hφ2_cont).coeFn_toLp] with x hx hxadd hx1 hx2
      simp only [toL2] at hxadd ⊢
      rw [hx, hxadd, Pi.add_apply, hx1, hx2, hφ_eq]
    have hφ2_pt : ∀ x ∈ I01, |φ2 x| ≤ ε / 2 := by
      intro x hx
      have hdiff_bd : ∀ y ∈ I01, |(extI01 g.1 - extI01 gtilde) y| ≤ dist gtilde g.1 := fun y hy => by
        simp only [Pi.sub_apply, extI01, dif_pos hy]
        rw [abs_sub_comm, ← Real.dist_eq]
        exact BoundedContinuousFunction.dist_coe_le_dist (⟨y, hy⟩ : I01)
      calc |φ2 x|
          ≤ ∑ k : Fin (Mof g + 1), |bof g k *
              (OMA.S_mo_306069.volterra^[k.val + 1] (extI01 g.1) x -
                OMA.S_mo_306069.volterra^[k.val + 1] (extI01 gtilde) x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (Mof g + 1), |bof g k| * (dist gtilde g.1 / ((k.val + 1).factorial : ℝ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hsub := volterraIter_sub (extI01_continuousOn g.1) (extI01_continuousOn gtilde) (k.val + 1) hx
            rw [Pi.sub_apply] at hsub
            rw [← hsub]
            exact volterraIter_abs_le_div_factorial
              ((extI01_continuousOn g.1).sub (extI01_continuousOn gtilde))
              dist_nonneg hdiff_bd (k.val + 1) hx
        _ = dist gtilde g.1 * Sof g := by
            simp only [Sof, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ rof g * Sof g := mul_le_mul_of_nonneg_right hdist.le (hSof_nn g)
        _ ≤ rof g * (Sof g + 1) := mul_le_mul_of_nonneg_left (by linarith) (hrof_pos g).le
        _ = ε / 2 := by
            simp only [rof]
            have hpos : 0 < Sof g + 1 := by linarith [hSof_nn g]
            field_simp
    have hφ2_norm : ‖toL2 hφ2_cont‖ ≤ ε / 2 := by
      rw [norm_toL2_eq_sqrt hφ2_cont]
      have hsq : ∫ x in (0 : ℝ)..1, (φ2 x) ^ 2 ≤ (ε / 2) ^ 2 := by
        calc ∫ x in (0 : ℝ)..1, (φ2 x) ^ 2
            ≤ ∫ _x in (0 : ℝ)..1, (ε / 2) ^ 2 := by
              refine intervalIntegral.integral_mono_on (by norm_num)
                ((hφ2_cont.pow 2).intervalIntegrable_of_Icc (by norm_num))
                intervalIntegrable_const fun x hx => ?_
              have h1 := hφ2_pt x hx
              nlinarith [sq_abs (φ2 x), abs_nonneg (φ2 x)]
          _ = (ε / 2) ^ 2 := by simp
      calc Real.sqrt (∫ x in (0 : ℝ)..1, (φ2 x) ^ 2)
          ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ε / 2 := Real.sqrt_sq (half_pos hε).le
    rw [← norm_toL2_eq_sqrt hφ_cont, htoL2_add]
    have hφ1_norm : ‖toL2 hφ1_cont‖ < ε / 2 := by
      rw [norm_toL2_eq_sqrt hφ1_cont]
      exact hspec g
    calc ‖toL2 hφ1_cont + toL2 hφ2_cont‖
        ≤ ‖toL2 hφ1_cont‖ + ‖toL2 hφ2_cont‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hφ1_norm.le hφ2_norm
      _ = ε := add_halves ε

