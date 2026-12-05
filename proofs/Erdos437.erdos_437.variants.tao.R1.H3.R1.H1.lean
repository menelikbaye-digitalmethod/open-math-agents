import OMAReductions.R_Erdos437_erdos_437_variants_tao_R1_H3_R1

-- Step H1 of reduction Erdos437.erdos_437.variants.tao.R1.H3.R1 (reductions/Erdos437.erdos_437.variants.tao.R1.H3.R1.lean)
-- Credit: @julianibarz

namespace DickmanFn

open Filter Real MeasureTheory Set intervalIntegral
open scoped Topology

noncomputable def dickmanAux : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, u =>
      if u ≤ (n + 1 : ℝ) then dickmanAux n u
      else dickmanAux n (n + 1 : ℝ) -
        ∫ z in ((n + 1 : ℝ))..u, dickmanAux n (z - 1) / max z 1

lemma dickmanAux_eq_of_le {n m : ℕ} (hnm : n ≤ m) {u : ℝ} (hu : u ≤ (n + 1 : ℝ)) :
    dickmanAux m u = dickmanAux n u := by
  induction hnm with
  | refl => rfl
  | @step k hnk ih =>
    have hk : u ≤ (k + 1 : ℝ) := hu.trans (by exact_mod_cast Nat.succ_le_succ hnk)
    simp only [dickmanAux, hk, ↓reduceIte]
    exact ih

lemma dickmanAux_eq_one {n : ℕ} {u : ℝ} (hu : u ≤ 1) : dickmanAux n u = 1 := by
  have := dickmanAux_eq_of_le (Nat.zero_le n) (by simpa using hu)
  simpa [dickmanAux] using this

lemma continuous_dickmanAux (n : ℕ) : Continuous (dickmanAux n) := by
  induction n with
  | zero => exact continuous_const
  | succ k ih =>
    have hcont_g : Continuous (fun z : ℝ => dickmanAux k (z - 1) / max z 1) := by
      refine Continuous.div (ih.comp (continuous_id.sub continuous_const))
        (continuous_id.max continuous_const)
        (fun z => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right z 1)))
    have hprim : Continuous (fun u : ℝ =>
        ∫ z in ((k + 1 : ℝ))..u, dickmanAux k (z - 1) / max z 1) :=
      intervalIntegral.continuous_primitive (fun a b => hcont_g.intervalIntegrable a b) (k + 1 : ℝ)
    have hright : Continuous (fun u : ℝ => dickmanAux k (k + 1 : ℝ) -
        ∫ z in ((k + 1 : ℝ))..u, dickmanAux k (z - 1) / max z 1) :=
      continuous_const.sub hprim
    refine Continuous.if_le ih hright continuous_id continuous_const (fun u hu => ?_)
    rw [hu, intervalIntegral.integral_same, sub_zero]

noncomputable def rho (u : ℝ) : ℝ := dickmanAux ⌊max u 0⌋₊ u

lemma rho_eq_dickmanAux {n : ℕ} {u : ℝ} (hu : u ≤ (n + 1 : ℝ)) : rho u = dickmanAux n u := by
  unfold rho
  set m := ⌊max u 0⌋₊
  rcases le_total m n with hmn | hnm
  · exact (dickmanAux_eq_of_le hmn (by
      have hm : max u 0 < (m + 1 : ℝ) := Nat.lt_floor_add_one _
      linarith [le_max_left u 0])).symm
  · exact dickmanAux_eq_of_le hnm hu

lemma rho_eq_one {u : ℝ} (hu : u ≤ 1) : rho u = 1 := by
  rw [rho_eq_dickmanAux (n := 0) (by simpa using hu)]
  rfl

lemma continuous_rho : Continuous rho := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨n, hn⟩ := exists_nat_gt u
  have heq : rho =ᶠ[𝓝 u] dickmanAux n := by
    filter_upwards [eventually_lt_nhds hn] with v hv
    exact rho_eq_dickmanAux (by linarith)
  exact (continuous_dickmanAux n).continuousAt.congr heq.symm

lemma rho_integral_formula {u : ℝ} (hu : 1 ≤ u) :
    rho u = 1 - ∫ z in (1 : ℝ)..u, rho (z - 1) / z := by
  have haux : ∀ n : ℕ, ∀ v : ℝ, 1 ≤ v → v ≤ (n + 1 : ℝ) →
      rho v = 1 - ∫ z in (1 : ℝ)..v, rho (z - 1) / z := by
    intro n
    induction n with
    | zero =>
      intro v hv1 hv2
      have hv : v = 1 := le_antisymm (by simpa using hv2) hv1
      subst hv
      simp [rho_eq_one le_rfl]
    | succ k ih =>
      intro v hv1 hv2
      rcases le_or_gt v (k + 1 : ℝ) with hle | hgt
      · exact ih v hv1 hle
      · have h1k : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hbase := ih (k + 1 : ℝ) h1k le_rfl
        have hrv : rho v = dickmanAux (k + 1) v :=
          rho_eq_dickmanAux (n := k + 1) (by push_cast at hv2 ⊢; exact hv2)
        rw [hrv, dickmanAux, if_neg (not_le.mpr hgt)]
        have hrk : dickmanAux k (k + 1 : ℝ) = rho (k + 1 : ℝ) := (rho_eq_dickmanAux le_rfl).symm
        rw [hrk, hbase]
        have hcongr : ∫ z in ((k + 1 : ℝ))..v, dickmanAux k (z - 1) / max z 1 =
            ∫ z in ((k + 1 : ℝ))..v, rho (z - 1) / z := by
          apply intervalIntegral.integral_congr
          intro z hz
          rw [Set.uIcc_of_le hgt.le] at hz
          have hz1 : 1 ≤ z := h1k.trans hz.1
          have hz_sub : z - 1 ≤ (k + 1 : ℝ) := by push_cast at hv2; linarith [hz.2]
          dsimp only
          rw [max_eq_left hz1, rho_eq_dickmanAux hz_sub]
        rw [hcongr]
        have hcont : ContinuousOn (fun z : ℝ => rho (z - 1) / z) (Ici 1) := by
          refine ContinuousOn.div
            ((continuous_rho.comp (continuous_id.sub continuous_const)).continuousOn)
            continuousOn_id (fun z hz => by linarith [hz.out])
        have hi1 : IntervalIntegrable (fun z : ℝ => rho (z - 1) / z) volume 1 (k + 1 : ℝ) :=
          (hcont.mono (fun z hz => mem_Ici.mpr hz.1)).intervalIntegrable_of_Icc h1k
        have hi2 : IntervalIntegrable (fun z : ℝ => rho (z - 1) / z) volume (k + 1 : ℝ) v :=
          (hcont.mono (fun z hz => mem_Ici.mpr (h1k.trans hz.1))).intervalIntegrable_of_Icc hgt.le
        rw [sub_sub, intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  obtain ⟨n, hn⟩ := exists_nat_gt u
  exact haux n u hu (by linarith)

lemma hasDerivAt_rho {u : ℝ} (hu : 1 < u) :
    HasDerivAt rho (-rho (u - 1) / u) u := by
  have hcontOn : ContinuousOn (fun z : ℝ => rho (z - 1) / z) (Ioi 0) :=
    ContinuousOn.div ((continuous_rho.comp (continuous_id.sub continuous_const)).continuousOn)
      continuousOn_id (fun z hz => ne_of_gt hz.out)
  have hcont : ContinuousAt (fun z : ℝ => rho (z - 1) / z) u :=
    hcontOn.continuousAt (Ioi_mem_nhds (by linarith))
  have hint : IntervalIntegrable (fun z : ℝ => rho (z - 1) / z) volume 1 u :=
    (hcontOn.mono (fun z hz => mem_Ioi.mpr (by linarith [hz.1]))).intervalIntegrable_of_Icc hu.le
  have hmeas : StronglyMeasurableAtFilter (fun z : ℝ => rho (z - 1) / z) (𝓝 u) volume :=
    hcontOn.stronglyMeasurableAtFilter isOpen_Ioi u (mem_Ioi.mpr (by linarith))
  have hderiv_int : HasDerivAt (fun v : ℝ => ∫ z in (1 : ℝ)..v, rho (z - 1) / z)
      (rho (u - 1) / u) u :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  have hderiv_sub : HasDerivAt (fun v : ℝ => 1 - ∫ z in (1 : ℝ)..v, rho (z - 1) / z)
      (-rho (u - 1) / u) u := by
    have h := hderiv_int.const_sub (1 : ℝ)
    rwa [neg_div]
  have heq : rho =ᶠ[𝓝 u] fun v : ℝ => 1 - ∫ z in (1 : ℝ)..v, rho (z - 1) / z := by
    filter_upwards [eventually_gt_nhds hu] with v hv
    exact rho_integral_formula hv.le
  exact hderiv_sub.congr_of_eventuallyEq heq

lemma rho_integral_eq {u : ℝ} (hu : 1 ≤ u) :
    u * rho u = ∫ z in (u - 1)..u, rho z := by
  let g (v : ℝ) : ℝ := v * rho v - ∫ z in (v - 1)..v, rho z
  have hg1 : g 1 = 0 := by
    dsimp [g]
    rw [one_mul, rho_eq_one le_rfl, sub_self]
    have hcongr : ∫ z in (0 : ℝ)..1, rho z = ∫ z in (0 : ℝ)..1, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [Set.uIcc_of_le zero_le_one] at hz
      exact rho_eq_one hz.2
    rw [hcongr]
    simp
  have hg_cont : ContinuousOn g (Icc 1 u) := by
    have h1 : Continuous (fun v : ℝ => v * rho v) := continuous_id.mul continuous_rho
    have h2 : Continuous (fun v : ℝ => ∫ z in (v - 1)..v, rho z) := by
      have hprim : Continuous (fun v : ℝ => ∫ z in (0 : ℝ)..v, rho z) :=
        intervalIntegral.continuous_primitive (fun a b => continuous_rho.intervalIntegrable a b) 0
      have heq : (fun v : ℝ => ∫ z in (v - 1)..v, rho z) =
          fun v : ℝ => (∫ z in (0 : ℝ)..v, rho z) - (∫ z in (0 : ℝ)..(v - 1), rho z) := by
        ext v
        have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (continuous_rho.intervalIntegrable 0 (v - 1))
          (continuous_rho.intervalIntegrable (v - 1) v)
        linarith
      rw [heq]
      exact hprim.sub (hprim.comp (continuous_id.sub continuous_const))
    exact (h1.sub h2).continuousOn
  have hg_deriv : ∀ v ∈ Ioo 1 u, HasDerivAt g 0 v := by
    intro v hv
    have hd1 : HasDerivAt (fun w : ℝ => w * rho w) (1 * rho v + v * (-rho (v - 1) / v)) v :=
      (hasDerivAt_id v).mul (hasDerivAt_rho hv.1)
    have hd2_a : HasDerivAt (fun w : ℝ => ∫ z in (0 : ℝ)..w, rho z) (rho v) v :=
      intervalIntegral.integral_hasDerivAt_right (continuous_rho.intervalIntegrable 0 v)
        (continuous_rho.stronglyMeasurableAtFilter volume (𝓝 v))
        continuous_rho.continuousAt
    have hd2_b : HasDerivAt (fun w : ℝ => ∫ z in (0 : ℝ)..(w - 1), rho z) (rho (v - 1)) v := by
      have h := intervalIntegral.integral_hasDerivAt_right (continuous_rho.intervalIntegrable 0 (v - 1))
        (continuous_rho.stronglyMeasurableAtFilter volume (𝓝 (v - 1)))
        continuous_rho.continuousAt
      have hc := h.comp v ((hasDerivAt_id v).sub_const 1)
      simpa [Function.comp_def] using hc
    have hd2 : HasDerivAt (fun w : ℝ => ∫ z in (w - 1)..w, rho z) (rho v - rho (v - 1)) v := by
      have heq : (fun w : ℝ => ∫ z in (w - 1)..w, rho z) =
          fun w : ℝ => (∫ z in (0 : ℝ)..w, rho z) - (∫ z in (0 : ℝ)..(w - 1), rho z) := by
        ext w
        have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (continuous_rho.intervalIntegrable 0 (w - 1))
          (continuous_rho.intervalIntegrable (w - 1) w)
        linarith
      rw [heq]
      exact hd2_a.sub hd2_b
    have hv0 : v ≠ 0 := by linarith [hv.1]
    have hval : 1 * rho v + v * (-rho (v - 1) / v) - (rho v - rho (v - 1)) = 0 := by
      field_simp [hv0]; ring
    rw [← hval]
    exact hd1.sub hd2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hg_cont hg_deriv
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc
  have hgu : g u = 0 := by linarith [hg1]
  dsimp [g] at hgu
  linarith

lemma rho_pos {u : ℝ} (hu : 0 ≤ u) : 0 < rho u := by
  by_contra! hle
  let S : Set ℝ := {v : ℝ | 0 ≤ v ∧ rho v ≤ 0}
  have hSne : S.Nonempty := ⟨u, hu, hle⟩
  have hSbdd : BddBelow S := ⟨0, fun v hv => hv.1⟩
  set u0 := sInf S
  have hu0_nonneg : 0 ≤ u0 := le_csInf hSne (fun v hv => hv.1)
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (isClosed_le continuous_rho continuous_const)
  have hu0_mem : u0 ∈ S := hS_closed.csInf_mem hSne hSbdd
  have hu0_gt1 : 1 < u0 := by
    by_contra! h1
    have h := rho_eq_one h1
    linarith [hu0_mem.2]
  have hpos_lt : ∀ z ∈ Ico (u0 - 1) u0, 0 < rho z := by
    intro z hz
    by_contra! hz_le
    have hz_mem : z ∈ S := ⟨by linarith [hz.1], hz_le⟩
    have := csInf_le hSbdd hz_mem
    linarith [hz.2]
  have hrho0 : rho u0 = 0 := by
    apply le_antisymm hu0_mem.2
    have h1 : ∀ᶠ z in 𝓝[<] u0, 0 ≤ rho z := by
      filter_upwards [Ioo_mem_nhdsLT (show u0 - 1 < u0 by linarith)] with z hz
      exact (hpos_lt z ⟨hz.1.le, hz.2⟩).le
    have htend : Tendsto rho (𝓝[<] u0) (𝓝 (rho u0)) :=
      continuous_rho.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend h1
  have hint_eq := rho_integral_eq hu0_gt1.le
  rw [hrho0, mul_zero] at hint_eq
  have hint_pos : 0 < ∫ z in (u0 - 1)..u0, rho z := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hnonneg : ∀ z ∈ Icc (u0 - 1) u0, 0 ≤ rho z := by
      intro z hz
      rcases eq_or_lt_of_le hz.2 with rfl | hlt
      · exact hrho0.ge
      · exact (hpos_lt z ⟨hz.1, hlt⟩).le
    have hmid_pos : 0 < rho (u0 - 1 / 2) := hpos_lt (u0 - 1 / 2) ⟨by linarith, by linarith⟩
    exact (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun z hz => hnonneg z ⟨hz.1.le, hz.2⟩))
      (continuous_rho.integrableOn_Ioc)).mpr (by
        have hopen : IsOpen (Ioo (u0 - 1) u0 ∩ {z | 0 < rho z}) :=
          isOpen_Ioo.inter (isOpen_lt continuous_const continuous_rho)
        have hne : (Ioo (u0 - 1) u0 ∩ {z | 0 < rho z}).Nonempty :=
          ⟨u0 - 1 / 2, ⟨by linarith, by linarith⟩, hmid_pos⟩
        refine lt_of_lt_of_le (hopen.measure_pos volume hne) ?_
        rw [MeasureTheory.Measure.restrict_apply' measurableSet_Ioc]
        apply MeasureTheory.measure_mono
        intro z hz
        exact ⟨ne_of_gt hz.2, ⟨hz.1.1, hz.1.2.le⟩⟩)
  linarith

lemma rho_antitone : AntitoneOn rho (Ici 0) := by
  intro a ha b hb hab
  rcases le_or_gt b 1 with hb1 | hb1
  · rw [rho_eq_one (hab.trans hb1), rho_eq_one hb1]
  · rcases le_or_gt a 1 with ha1 | ha1
    · rw [rho_eq_one ha1, rho_integral_formula hb1.le]
      have hnn : 0 ≤ ∫ z in (1 : ℝ)..b, rho (z - 1) / z := by
        apply intervalIntegral.integral_nonneg hb1.le
        intro z hz
        exact div_nonneg (rho_pos (by linarith [hz.1])).le (by linarith [hz.1])
      linarith
    · rw [rho_integral_formula ha1.le, rho_integral_formula hb1.le]
      have hcont : ContinuousOn (fun z : ℝ => rho (z - 1) / z) (Ici 1) :=
        ContinuousOn.div ((continuous_rho.comp (continuous_id.sub continuous_const)).continuousOn)
          continuousOn_id (fun z hz => by linarith [hz.out])
      have h1 : IntervalIntegrable (fun z : ℝ => rho (z - 1) / z) volume 1 a :=
        (hcont.mono (fun z hz => mem_Ici.mpr hz.1)).intervalIntegrable_of_Icc ha1.le
      have h2 : IntervalIntegrable (fun z : ℝ => rho (z - 1) / z) volume a b :=
        (hcont.mono (fun z hz => mem_Ici.mpr (ha1.le.trans hz.1))).intervalIntegrable_of_Icc hab
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hnn : 0 ≤ ∫ z in a..b, rho (z - 1) / z := by
        apply intervalIntegral.integral_nonneg hab
        intro z hz
        exact div_nonneg (rho_pos (by linarith [hz.1, ha1])).le (by linarith [hz.1, ha1])
      linarith

lemma rho_le_one {u : ℝ} (hu : 0 ≤ u) : rho u ≤ 1 := by
  rw [← rho_eq_one (u := 0) (by norm_num)]
  exact rho_antitone (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu

lemma rho_on_Icc_one_two {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    rho u = 1 - log u := by
  rw [rho_integral_formula hu1]
  have hcongr : ∫ z in (1 : ℝ)..u, rho (z - 1) / z = ∫ z in (1 : ℝ)..u, (1 : ℝ) / z := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le hu1] at hz
    dsimp only
    rw [rho_eq_one (by linarith [hz.2])]
  rw [hcongr]
  simp_rw [one_div]
  rw [integral_inv_of_pos zero_lt_one (by linarith), div_one]

/-- The logarithmic derivative `f(u) = -rho'(u)/rho(u) = rho(u-1)/(u * rho(u))`. -/
noncomputable def rhoRatio (u : ℝ) : ℝ := rho (u - 1) / (u * rho u)

lemma rhoRatio_pos {u : ℝ} (hu : 1 ≤ u) : 0 < rhoRatio u := by
  unfold rhoRatio
  exact div_pos (rho_pos (by linarith)) (mul_pos (by linarith) (rho_pos (by linarith)))

lemma continuousOn_rhoRatio : ContinuousOn rhoRatio (Ici 1) := by
  refine ContinuousOn.div ((continuous_rho.comp (continuous_id.sub continuous_const)).continuousOn)
    (continuous_id.mul continuous_rho).continuousOn (fun u hu => ?_)
  exact ne_of_gt (mul_pos (by linarith [hu.out]) (rho_pos (by linarith [hu.out])))

lemma hasDerivAt_log_rho {u : ℝ} (hu : 1 < u) :
    HasDerivAt (fun v => log (rho v)) (-rhoRatio u) u := by
  have h1 := (hasDerivAt_rho hu).log (ne_of_gt (rho_pos (by linarith)))
  convert h1 using 1
  unfold rhoRatio
  have hu0 : u ≠ 0 := by linarith
  have hr0 : rho u ≠ 0 := ne_of_gt (rho_pos (by linarith))
  field_simp [hu0, hr0]

lemma log_rho_sub_log_rho {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    log (rho a) - log (rho b) = ∫ t in a..b, rhoRatio t := by
  have hcont : ContinuousOn (fun v => log (rho v)) (Icc a b) :=
    ContinuousOn.log continuous_rho.continuousOn (fun v hv => ne_of_gt (rho_pos (by linarith [hv.1])))
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (fun v => log (rho v)) (-rhoRatio t) t :=
    fun t ht => hasDerivAt_log_rho (lt_of_le_of_lt ha ht.1)
  have hint : IntervalIntegrable (fun t => -rhoRatio t) volume a b :=
    (continuousOn_rhoRatio.neg.mono (fun t ht => mem_Ici.mpr (ha.trans ht.1))).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint
  rw [intervalIntegral.integral_neg] at hftc
  linarith

lemma hasDerivAt_rhoRatio {u : ℝ} (hu : 2 < u) :
    HasDerivAt rhoRatio (rhoRatio u * (rhoRatio u - rhoRatio (u - 1) - 1 / u)) u := by
  have hu1 : 1 < u := by linarith
  have hum1 : 1 < u - 1 := by linarith
  have hnum : HasDerivAt (fun v => rho (v - 1)) (-rho (u - 2) / (u - 1)) u := by
    have h := (hasDerivAt_rho hum1).comp u ((hasDerivAt_id u).sub_const 1)
    simpa [Function.comp_def, show u - 1 - 1 = u - 2 by ring] using h
  have hden : HasDerivAt (fun v => v * rho v) (1 * rho u + u * (-rho (u - 1) / u)) u :=
    (hasDerivAt_id u).mul (hasDerivAt_rho hu1)
  have hden_ne : u * rho u ≠ 0 := ne_of_gt (mul_pos (by linarith) (rho_pos (by linarith)))
  have hq : HasDerivAt (fun v => rho (v - 1) / (v * rho v)) _ u := hnum.div hden hden_ne
  have hval : ((-rho (u - 2) / (u - 1)) * (u * rho u) -
      rho (u - 1) * (1 * rho u + u * (-rho (u - 1) / u))) / (u * rho u) ^ 2 =
      rhoRatio u * (rhoRatio u - rhoRatio (u - 1) - 1 / u) := by
    unfold rhoRatio
    have hu0 : u ≠ 0 := by linarith
    have hum10 : u - 1 ≠ 0 := by linarith
    have hr0 : rho u ≠ 0 := ne_of_gt (rho_pos (by linarith))
    have hrm10 : rho (u - 1) ≠ 0 := ne_of_gt (rho_pos (by linarith))
    have hsub : u - 1 - 1 = u - 2 := by ring
    rw [hsub]
    field_simp [hu0, hum10, hr0, hrm10]
    ring
  rw [← hval]
  exact hq

lemma strictMonoOn_rhoRatio_Icc_one_two : StrictMonoOn rhoRatio (Icc 1 2) := by
  intro a ha b hb hab
  have hfa : rhoRatio a = (a * (1 - log a))⁻¹ := by
    unfold rhoRatio
    rw [rho_eq_one (by linarith [ha.2]), rho_on_Icc_one_two ha.1 ha.2, one_div]
  have hfb : rhoRatio b = (b * (1 - log b))⁻¹ := by
    unfold rhoRatio
    rw [rho_eq_one (by linarith [hb.2]), rho_on_Icc_one_two hb.1 hb.2, one_div]
  rw [hfa, hfb]
  have hpos_b : 0 < b * (1 - log b) := by
    have := rho_pos (u := b) (by linarith [hb.1])
    rw [rho_on_Icc_one_two hb.1 hb.2] at this
    exact mul_pos (by linarith [hb.1]) this
  apply inv_strictAnti₀ hpos_b
  let q (t : ℝ) : ℝ := t * (1 - log t)
  have hq_cont : ContinuousOn q (Icc a b) := by
    refine continuousOn_id.mul (continuousOn_const.sub (ContinuousOn.log continuousOn_id ?_))
    intro t ht; linarith [ht.1, ha.1]
  have hq_deriv : ∀ t ∈ Ioo a b, HasDerivAt q (-log t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1, ha.1]
    have h1 := (hasDerivAt_id t).mul ((hasDerivAt_log ht0).const_sub (1 : ℝ))
    have hval : 1 * (1 - log t) + t * (-t⁻¹) = -log t := by
      field_simp [ht0]; ring
    rw [← hval]
    exact h1
  have hq_anti : StrictAntiOn q (Icc a b) :=
    strictAntiOn_of_deriv_neg (convex_Icc a b) hq_cont (fun t ht => by
      have ht' : t ∈ Ioo a b := by simpa [interior_Icc] using ht
      rw [(hq_deriv t ht').deriv]
      exact neg_lt_zero.mpr (log_pos (lt_of_le_of_lt ha.1 ht'.1)))
  exact hq_anti ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

lemma rhoRatio_two_gt : (3 / 2 : ℝ) < rhoRatio 2 := by
  unfold rhoRatio
  rw [show (2 : ℝ) - 1 = 1 by norm_num, rho_eq_one le_rfl, rho_on_Icc_one_two (by norm_num) le_rfl]
  have hlog2_gt : (0.693 : ℝ) < log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : log 2 < (0.7 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  rw [lt_div_iff₀ (by linarith)]
  linarith

lemma strictMonoOn_rhoRatio : StrictMonoOn rhoRatio (Ici 1) := by
  let D (u : ℝ) : ℝ := rhoRatio u - rhoRatio (u - 1) - 1 / u
  have hD_cont : ContinuousOn D (Ici 2) := by
    refine (continuousOn_rhoRatio.mono (fun u hu => mem_Ici.mpr (by linarith [hu.out]))).sub ?_ |>.sub ?_
    · exact continuousOn_rhoRatio.comp (continuousOn_id.sub continuousOn_const)
        (fun u hu => mem_Ici.mpr (by linarith [hu.out]))
    · exact continuousOn_const.div continuousOn_id (fun u hu => by linarith [hu.out])
  have hD2 : 0 < D 2 := by
    dsimp [D]
    have h1 : rhoRatio 1 = 1 := by
      unfold rhoRatio
      rw [sub_self, rho_eq_one (by norm_num), rho_eq_one le_rfl]; norm_num
    rw [show (2 : ℝ) - 1 = 1 by norm_num, h1]
    linarith [rhoRatio_two_gt]
  have hD_pos : ∀ u : ℝ, 2 < u → 0 < D u := by
    by_contra! hbad
    let S : Set ℝ := {u : ℝ | 2 ≤ u ∧ D u ≤ 0}
    obtain ⟨u_bad, hu_bad, hDu_bad⟩ := hbad
    have hSne : S.Nonempty := ⟨u_bad, hu_bad.le, hDu_bad⟩
    have hSbdd : BddBelow S := ⟨2, fun u hu => hu.1⟩
    set u0 := sInf S
    have hu0_ge2 : 2 ≤ u0 := le_csInf hSne (fun u hu => hu.1)
    have hS_closed : IsClosed S := by
      have h1 : S = Ici 2 ∩ {u : ℝ | D u ≤ 0} := rfl
      rw [h1]
      exact hD_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
    have hu0_mem : u0 ∈ S := hS_closed.csInf_mem hSne hSbdd
    have hu0_gt2 : 2 < u0 := by
      rcases eq_or_lt_of_le hu0_ge2 with h2 | hgt
      · exfalso; rw [← h2] at hu0_mem; linarith [hu0_mem.2, hD2]
      · exact hgt
    have hD_on_Ioo : ∀ u ∈ Ioo 2 u0, 0 < D u := by
      intro u hu
      by_contra! hle
      have : u0 ≤ u := csInf_le hSbdd ⟨hu.1.le, hle⟩
      linarith [hu.2]
    have hDu0_eq : D u0 = 0 := by
      apply le_antisymm hu0_mem.2
      have htend : Tendsto D (𝓝[<] u0) (𝓝 (D u0)) := by
        have hcontAt : ContinuousAt D u0 :=
          hD_cont.continuousAt (Ici_mem_nhds hu0_gt2)
        exact hcontAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ u in 𝓝[<] u0, 0 ≤ D u := by
        filter_upwards [Ioo_mem_nhdsLT hu0_gt2] with u hu
        exact (hD_on_Ioo u hu).le
      exact ge_of_tendsto htend hev
    have hstrict_2_u0 : StrictMonoOn rhoRatio (Icc 2 u0) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 2 u0)
      · exact continuousOn_rhoRatio.mono (fun u hu => mem_Ici.mpr (by linarith [hu.1]))
      · intro u hu
        have hu' : u ∈ Ioo 2 u0 := by simpa [interior_Icc] using hu
        rw [(hasDerivAt_rhoRatio hu'.1).deriv]
        exact mul_pos (rhoRatio_pos (by linarith [hu'.1])) (hD_on_Ioo u hu')
    have hstrict_1_u0 : StrictMonoOn rhoRatio (Icc 1 u0) := by
      intro x hx y hy hxy
      rcases le_or_gt y 2 with hy2 | hy2
      · exact strictMonoOn_rhoRatio_Icc_one_two ⟨hx.1, hxy.le.trans hy2⟩ ⟨hy.1, hy2⟩ hxy
      · rcases le_or_gt x 2 with hx2 | hx2
        · rcases eq_or_lt_of_le hx2 with rfl | hx2_lt
          · exact hstrict_2_u0 ⟨le_rfl, hu0_ge2⟩ ⟨hy2.le, hy.2⟩ hxy
          · exact lt_trans
              (strictMonoOn_rhoRatio_Icc_one_two ⟨hx.1, hx2⟩ ⟨by norm_num, le_rfl⟩ hx2_lt)
              (hstrict_2_u0 ⟨le_rfl, hu0_ge2⟩ ⟨hy2.le, hy.2⟩ hy2)
        · exact hstrict_2_u0 ⟨hx2.le, hx.2⟩ ⟨hy2.le, hy.2⟩ hxy
    set a := rhoRatio (u0 - 1)
    have ha_pos : 0 < a := rhoRatio_pos (by linarith)
    have hratio_gt : ∀ s ∈ Ioc (0 : ℝ) 1, exp (s * a) < rho (u0 - s) / rho u0 := by
      intro s hs
      have hlog : log (rho (u0 - s) / rho u0) = ∫ t in (u0 - s)..u0, rhoRatio t := by
        rw [log_div (ne_of_gt (rho_pos (by linarith [hs.2]))) (ne_of_gt (rho_pos (by linarith)))]
        exact log_rho_sub_log_rho (by linarith [hs.2]) (by linarith [hs.1])
      have hint_gt : s * a < ∫ t in (u0 - s)..u0, rhoRatio t := by
        have hconst : ∫ t in (u0 - s)..u0, a = s * a := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hconst]
        apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
          (by linarith [hs.1]) continuousOn_const
          (continuousOn_rhoRatio.mono (fun t ht => mem_Ici.mpr (by linarith [ht.1, hs.2])))
          (fun t ht => hstrict_1_u0.monotoneOn ⟨by linarith, by linarith⟩
            ⟨by linarith [ht.1, hs.2], ht.2⟩ (by linarith [ht.1, hs.2]))
        refine ⟨u0 - s / 2, ⟨by linarith [hs.1], by linarith [hs.1]⟩, ?_⟩
        exact hstrict_1_u0 ⟨by linarith, by linarith⟩
          ⟨by linarith [hs.2, hs.1], by linarith [hs.1]⟩ (by linarith [hs.2, hs.1])
      have h := exp_lt_exp.mpr (hlog ▸ hint_gt)
      rwa [exp_log (div_pos (rho_pos (by linarith [hs.2])) (rho_pos (by linarith)))] at h
    have hu0_gt : (exp a - 1) / a < u0 := by
      have hlhs : ∫ s in (0 : ℝ)..1, exp (s * a) = (exp a - 1) / a := by
        have h := intervalIntegral.integral_comp_mul_right exp (a := 0) (b := 1) ha_pos.ne'
        simpa [integral_exp, div_eq_inv_mul] using h
      have hrhs : ∫ s in (0 : ℝ)..1, rho (u0 - s) / rho u0 = u0 := by
        rw [intervalIntegral.integral_div,
          intervalIntegral.integral_comp_sub_left rho u0, sub_zero,
          ← rho_integral_eq (by linarith)]
        have hr0 : rho u0 ≠ 0 := ne_of_gt (rho_pos (by linarith))
        field_simp [hr0]
      rw [← hlhs, ← hrhs]
      apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        zero_lt_one (by fun_prop)
        ((continuous_rho.comp (continuous_const.sub continuous_id)).div_const _).continuousOn
      · intro s hs
        exact (hratio_gt s hs).le
      · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hratio_gt (1 / 2) ⟨by norm_num, by norm_num⟩⟩
    have hratio_lt : ∀ s ∈ Ioc (0 : ℝ) 1, rho (u0 - 1 + s) / rho (u0 - 1) < exp (-s * a) := by
      intro s hs
      have hlog : log (rho (u0 - 1) / rho (u0 - 1 + s)) = ∫ t in (u0 - 1)..(u0 - 1 + s), rhoRatio t := by
        rw [log_div (ne_of_gt (rho_pos (by linarith))) (ne_of_gt (rho_pos (by linarith [hs.1])))]
        exact log_rho_sub_log_rho (by linarith) (by linarith [hs.1])
      have hint_gt : s * a < ∫ t in (u0 - 1)..(u0 - 1 + s), rhoRatio t := by
        have hconst : ∫ t in (u0 - 1)..(u0 - 1 + s), a = s * a := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hconst]
        apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
          (by linarith [hs.1]) continuousOn_const
          (continuousOn_rhoRatio.mono (fun t ht => mem_Ici.mpr (by linarith [ht.1])))
          (fun t ht => hstrict_1_u0.monotoneOn ⟨by linarith, by linarith⟩
            ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩ ht.1.le)
        refine ⟨u0 - 1 + s / 2, ⟨by linarith [hs.1], by linarith [hs.1]⟩, ?_⟩
        exact hstrict_1_u0 ⟨by linarith, by linarith⟩
          ⟨by linarith [hs.1], by linarith [hs.2, hs.1]⟩ (by linarith [hs.1])
      have hpos1 : 0 < rho (u0 - 1 + s) := rho_pos (by linarith [hs.1])
      have hpos2 : 0 < rho (u0 - 1) := rho_pos (by linarith)
      have h1 : exp (s * a) < rho (u0 - 1) / rho (u0 - 1 + s) := by
        have := exp_lt_exp.mpr (hlog ▸ hint_gt)
        rwa [exp_log (div_pos hpos2 hpos1)] at this
      rw [neg_mul, exp_neg, div_lt_iff₀ hpos2]
      rw [lt_div_iff₀ hpos1] at h1
      have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr (exp_pos (s * a)))
      rwa [← mul_assoc, inv_mul_cancel₀ (exp_pos _).ne', one_mul] at h2
    have hinv_lt : (rhoRatio u0)⁻¹ < (1 - exp (-a)) / a := by
      have hrhs : ∫ s in (0 : ℝ)..1, exp (-s * a) = (1 - exp (-a)) / a := by
        have h : ∫ s in (0 : ℝ)..1, exp (s * (-a)) = (exp (-a) - 1) / (-a) := by
          have := intervalIntegral.integral_comp_mul_right exp (a := 0) (b := 1) (neg_ne_zero.mpr ha_pos.ne')
          simpa [integral_exp, div_eq_inv_mul] using this
        have hcongr : (fun s : ℝ => exp (-s * a)) = fun s : ℝ => exp (s * (-a)) := by
          ext s; ring_nf
        rw [hcongr, h]
        field_simp [ha_pos.ne']; ring
      have hlhs : ∫ s in (0 : ℝ)..1, rho (u0 - 1 + s) / rho (u0 - 1) = (rhoRatio u0)⁻¹ := by
        rw [intervalIntegral.integral_div]
        have hshift : ∫ s in (0 : ℝ)..1, rho (u0 - 1 + s) = ∫ z in (u0 - 1)..u0, rho z := by
          have := intervalIntegral.integral_comp_add_left rho (u0 - 1) (a := 0) (b := 1)
          simp only [add_zero, show u0 - 1 + 1 = u0 by ring] at this
          exact this
        rw [hshift, ← rho_integral_eq (by linarith)]
        unfold rhoRatio
        rw [inv_div]
      rw [← hlhs, ← hrhs]
      apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        zero_lt_one
        ((continuous_rho.comp (continuous_const.add continuous_id)).div_const _).continuousOn
        (by fun_prop)
      · intro s hs
        exact (hratio_lt s hs).le
      · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hratio_lt (1 / 2) ⟨by norm_num, by norm_num⟩⟩
    have h1m_pos : 0 < 1 - exp (-a) := by
      have : exp (-a) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr ha_pos)
      linarith
    have hfa_gt : a / (1 - exp (-a)) < rhoRatio u0 := by
      have := inv_strictAnti₀ (inv_pos.mpr (rhoRatio_pos (by linarith))) hinv_lt
      simpa [inv_div] using this
    have hexp_sub_pos : 0 < exp a - 1 := by
      have : 1 < exp a := one_lt_exp_iff.mpr ha_pos
      linarith
    have hfrac_gt : 1 / u0 < a / (exp a - 1) := by
      have hu0_pos : 0 < u0 := by linarith
      rw [div_lt_div_iff₀ hu0_pos hexp_sub_pos, one_mul]
      rw [div_lt_iff₀ ha_pos] at hu0_gt
      linarith
    have halg : a / (1 - exp (-a)) = a + a / (exp a - 1) := by
      rw [exp_neg]
      have he0 : exp a ≠ 0 := (exp_pos a).ne'
      have h1 : 1 - (exp a)⁻¹ ≠ 0 := by
        rw [← exp_neg]; exact h1m_pos.ne'
      field_simp [he0, h1, hexp_sub_pos.ne']
      ring
    dsimp [D] at hDu0_eq
    linarith
  have hstrict_2 : StrictMonoOn rhoRatio (Ici 2) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 2)
    · exact continuousOn_rhoRatio.mono (fun u hu => mem_Ici.mpr (by linarith [hu.out]))
    · intro u hu
      have hu2 : 2 < u := by simpa [interior_Ici] using hu
      rw [(hasDerivAt_rhoRatio hu2).deriv]
      exact mul_pos (rhoRatio_pos (by linarith)) (hD_pos u hu2)
  intro x hx y hy hxy
  rcases le_or_gt y 2 with hy2 | hy2
  · exact strictMonoOn_rhoRatio_Icc_one_two ⟨hx, hxy.le.trans hy2⟩ ⟨hy, hy2⟩ hxy
  · rcases le_or_gt x 2 with hx2 | hx2
    · rcases eq_or_lt_of_le hx2 with rfl | hx2_lt
      · exact hstrict_2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy2.le) hxy
      · exact lt_trans
          (strictMonoOn_rhoRatio_Icc_one_two ⟨hx, hx2⟩ ⟨by norm_num, le_rfl⟩ hx2_lt)
          (hstrict_2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy2.le) hy2)
    · exact hstrict_2 (mem_Ici.mpr hx2.le) (mem_Ici.mpr hy2.le) hxy

lemma rhoRatio_ge_one {u : ℝ} (hu : 1 ≤ u) : 1 ≤ rhoRatio u := by
  have h1 : rhoRatio 1 = 1 := by
    unfold rhoRatio
    rw [sub_self, rho_eq_one (by norm_num), rho_eq_one le_rfl]; norm_num
  rw [← h1]
  exact strictMonoOn_rhoRatio.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu

lemma exp_rhoRatio_le {u : ℝ} (hu : 1 ≤ u) :
    exp (rhoRatio u) ≤ 1 + (u + 1) * rhoRatio u := by
  set a := rhoRatio u
  have ha_pos : 0 < a := rhoRatio_pos hu
  have hle : (exp a - 1) / a ≤ u + 1 := by
    have hlhs : ∫ s in (0 : ℝ)..1, exp (s * a) = (exp a - 1) / a := by
      have h := intervalIntegral.integral_comp_mul_right exp (a := 0) (b := 1) ha_pos.ne'
      simpa [integral_exp, div_eq_inv_mul] using h
    have hrhs : ∫ s in (0 : ℝ)..1, rho (u + 1 - s) / rho (u + 1) = u + 1 := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_left rho (u + 1), sub_zero,
        ← rho_integral_eq (by linarith)]
      have hr0 : rho (u + 1) ≠ 0 := ne_of_gt (rho_pos (by linarith))
      field_simp [hr0]
    rw [← hlhs, ← hrhs]
    apply intervalIntegral.integral_mono_on zero_le_one
      ((continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)
      (((continuous_rho.comp (continuous_const.sub continuous_id)).div_const _).intervalIntegrable 0 1)
    intro s hs
    have hlog : log (rho (u + 1 - s) / rho (u + 1)) = ∫ t in (u + 1 - s)..(u + 1), rhoRatio t := by
      rw [log_div (ne_of_gt (rho_pos (by linarith [hs.2]))) (ne_of_gt (rho_pos (by linarith)))]
      exact log_rho_sub_log_rho (by linarith [hs.2]) (by linarith [hs.1])
    have hint : s * a ≤ ∫ t in (u + 1 - s)..(u + 1), rhoRatio t := by
      have hc : ∫ t in (u + 1 - s)..(u + 1), a = s * a := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hc]
      apply intervalIntegral.integral_mono_on (by linarith [hs.1]) intervalIntegrable_const
        ((continuousOn_rhoRatio.mono (fun t ht => mem_Ici.mpr (by linarith [ht.1, hs.2]))).intervalIntegrable_of_Icc (by linarith [hs.1]))
      intro t ht
      exact strictMonoOn_rhoRatio.monotoneOn (mem_Ici.mpr hu)
        (mem_Ici.mpr (by linarith [ht.1, hs.2])) (by linarith [ht.1, hs.2])
    have := exp_le_exp.mpr (hlog ▸ hint)
    rwa [exp_log (div_pos (rho_pos (by linarith [hs.2])) (rho_pos (by linarith)))] at this
  rw [div_le_iff₀ ha_pos] at hle
  linarith

lemma rhoRatio_le_two_log {u : ℝ} (hu : 1 ≤ u) :
    rhoRatio u ≤ 2 * log (u + 2) := by
  set a := rhoRatio u
  have ha1 : 1 ≤ a := rhoRatio_ge_one hu
  have h1 : exp a ≤ (u + 2) * a := by
    have := exp_rhoRatio_le hu
    nlinarith
  have h2 : a ≤ log (u + 2) + log a := by
    have := log_le_log (exp_pos a) h1
    rw [log_exp, log_mul (by linarith) (by linarith)] at this
    exact this
  have h3 : log a ≤ a / 2 := by
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < a / 2 by linarith)
    rw [log_div (by linarith) two_ne_zero] at h
    have hlog2 : log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    linarith
  linarith

lemma rho_le_rho_mul_exp {u v : ℝ} (hu : 1 ≤ u) (hvu : v ≤ u) :
    rho v ≤ rho u * exp ((u - v) * rhoRatio u) := by
  set w := max v 1
  have hrv : rho v = rho w := by
    dsimp only [w]
    rcases le_or_gt v 1 with hv1 | hv1
    · rw [max_eq_right hv1, rho_eq_one hv1, rho_eq_one le_rfl]
    · rw [max_eq_left hv1.le]
  rw [hrv]
  have hw1 : 1 ≤ w := le_max_right v 1
  have hwu : w ≤ u := max_le hvu hu
  have hlog : log (rho w / rho u) = ∫ t in w..u, rhoRatio t := by
    rw [log_div (ne_of_gt (rho_pos (by linarith))) (ne_of_gt (rho_pos (by linarith)))]
    exact log_rho_sub_log_rho hw1 hwu
  have hint : ∫ t in w..u, rhoRatio t ≤ (u - w) * rhoRatio u := by
    have hc : ∫ t in w..u, rhoRatio u = (u - w) * rhoRatio u := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc]
    apply intervalIntegral.integral_mono_on hwu
      ((continuousOn_rhoRatio.mono (fun t ht => mem_Ici.mpr (hw1.trans ht.1))).intervalIntegrable_of_Icc hwu)
      intervalIntegrable_const
    intro t ht
    exact strictMonoOn_rhoRatio.monotoneOn (mem_Ici.mpr (hw1.trans ht.1)) (mem_Ici.mpr hu) ht.2
  have hsub : (u - w) * rhoRatio u ≤ (u - v) * rhoRatio u := by
    have : v ≤ w := le_max_left v 1
    exact mul_le_mul_of_nonneg_right (by linarith) (rhoRatio_pos hu).le
  have hdiv : rho w / rho u ≤ exp ((u - v) * rhoRatio u) := by
    have := exp_le_exp.mpr (by linarith : log (rho w / rho u) ≤ (u - v) * rhoRatio u)
    rwa [exp_log (div_pos (rho_pos (by linarith)) (rho_pos (by linarith)))] at this
  exact (div_le_iff₀ (rho_pos (by linarith))).mp hdiv |>.trans_eq (mul_comm _ _)

lemma rho_sub_half_le {u : ℝ} (hu : 1 ≤ u) :
    rho (u - 1 / 2) ≤ rho u * √(2 * (u + 2) * log (u + 2)) := by
  have h1 := rho_le_rho_mul_exp hu (by linarith : u - 1 / 2 ≤ u)
  rw [show u - (u - 1 / 2) = 1 / 2 by ring] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (rho_pos (by linarith)).le)
  have hexp : exp (1 / 2 * rhoRatio u) = √(exp (rhoRatio u)) := by
    rw [← exp_half]; congr 1; ring
  rw [hexp]
  apply Real.sqrt_le_sqrt
  have h2 := exp_rhoRatio_le hu
  have h3 := rhoRatio_ge_one hu
  have h4 := rhoRatio_le_two_log hu
  nlinarith

lemma integral_rho_half_le {u : ℝ} (hu : 1 ≤ u) :
    ∫ s in (0 : ℝ)..(1 / 2 : ℝ), rho (u - s) ≤ (1 / 2 : ℝ) * (u * rho u) := by
  have hfull : ∫ s in (0 : ℝ)..1, rho (u - s) = u * rho u := by
    rw [intervalIntegral.integral_comp_sub_left rho u, sub_zero, ← rho_integral_eq hu]
  have hcont1 : Continuous (fun s : ℝ => rho (u - s)) :=
    continuous_rho.comp (continuous_const.sub continuous_id)
  have hcont2 : Continuous (fun s : ℝ => rho (u - (s + 1 / 2))) :=
    continuous_rho.comp (continuous_const.sub (continuous_id.add continuous_const))
  have hsplit : (∫ s in (0 : ℝ)..(1 / 2 : ℝ), rho (u - s)) +
      (∫ s in (1 / 2 : ℝ)..1, rho (u - s)) = u * rho u := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont1.intervalIntegrable _ _) (hcont1.intervalIntegrable _ _), hfull]
  have hcomp : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), rho (u - s) ≤
      ∫ s in (1 / 2 : ℝ)..1, rho (u - s) := by
    have hshift : ∫ s in (1 / 2 : ℝ)..1, rho (u - s) =
        ∫ s in (0 : ℝ)..(1 / 2 : ℝ), rho (u - (s + 1 / 2)) := by
      have h := intervalIntegral.integral_comp_add_right (fun s => rho (u - s)) (1 / 2 : ℝ)
        (a := 0) (b := 1 / 2)
      rw [zero_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h
      exact h.symm
    rw [hshift]
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)
    intro s hs
    exact rho_antitone (mem_Ici.mpr (by linarith [hs.2])) (mem_Ici.mpr (by linarith [hs.2])) (by linarith)
  linarith

end DickmanFn


namespace HildebrandId

open Filter Real MeasureTheory Set intervalIntegral Finset
open scoped BigOperators

noncomputable def smoothSet (x y : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y)

noncomputable def smoothCount (x y : ℝ) : ℕ := (smoothSet x y).card

lemma mem_smoothSet {x y : ℝ} {n : ℕ} :
    n ∈ smoothSet x y ↔ (1 ≤ n ∧ n ≤ ⌊x⌋₊) ∧ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y := by
  simp [smoothSet]

lemma smoothCount_le_floor (x y : ℝ) : smoothCount x y ≤ ⌊x⌋₊ := by
  unfold smoothCount smoothSet
  calc
    ((Finset.Icc 1 ⌊x⌋₊).filter _).card ≤ (Finset.Icc 1 ⌊x⌋₊).card := Finset.card_filter_le _ _
    _ = ⌊x⌋₊ := by simp

lemma smoothCount_le_self {x y : ℝ} (hx : 0 ≤ x) : (smoothCount x y : ℝ) ≤ x := by
  exact le_trans (by exact_mod_cast smoothCount_le_floor x y) (Nat.floor_le hx)

lemma smoothCount_eq_floor {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    smoothCount x y = ⌊x⌋₊ := by
  unfold smoothCount smoothSet
  have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y) =
      Finset.Icc 1 ⌊x⌋₊ := by
    rw [Finset.filter_eq_self]
    intro n hn p hp
    have hpn : p ≤ n := Nat.le_of_mem_primeFactors hp
    have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le hx)
    exact le_trans (by exact_mod_cast hpn) (hnx.trans hxy)
  rw [hfilt]
  simp

lemma smoothCount_mono {x₁ x₂ y : ℝ} (h : x₁ ≤ x₂) :
    smoothCount x₁ y ≤ smoothCount x₂ y := by
  apply Finset.card_le_card
  intro n hn
  rw [mem_smoothSet] at hn ⊢
  exact ⟨⟨hn.1.1, hn.1.2.trans (Nat.floor_mono h)⟩, hn.2⟩

lemma smoothCount_strict_eq (x : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    ((Finset.Icc 1 x).filter (fun n => ∀ p : ℕ, p ∈ n.primeFactors → (p : ℝ) < Y)).card =
      smoothCount (x : ℝ) ((⌈Y⌉₊ - 1 : ℕ) : ℝ) := by
  unfold smoothCount smoothSet
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.floor_natCast]
  have hceil_pos : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
    rw [h0, Nat.cast_zero] at this
    linarith)
  constructor
  · rintro ⟨hx, hp⟩
    refine ⟨hx, fun p hpm => ?_⟩
    have hlt : p < ⌈Y⌉₊ := Nat.lt_ceil.mpr (hp p hpm)
    exact_mod_cast (Nat.le_sub_one_of_lt hlt)
  · rintro ⟨hx, hp⟩
    refine ⟨hx, fun p hpm => ?_⟩
    have hle : p ≤ ⌈Y⌉₊ - 1 := by exact_mod_cast hp p hpm
    have hlt : p < ⌈Y⌉₊ := by omega
    exact Nat.lt_ceil.mp hlt

lemma smoothCount_eq_sum_ite {t x y : ℝ} (htx : t ≤ x) (ht0 : 0 ≤ t) :
    (smoothCount t y : ℝ) = ∑ n ∈ smoothSet x y, if (n : ℝ) ≤ t then (1 : ℝ) else 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  unfold smoothCount
  congr 1
  ext n
  simp only [mem_smoothSet, Finset.mem_filter]
  constructor
  · intro hn
    have hnt : (n : ℝ) ≤ t := le_trans (by exact_mod_cast hn.1.2) (Nat.floor_le ht0)
    exact ⟨⟨⟨hn.1.1, hn.1.2.trans (Nat.floor_mono htx)⟩, hn.2⟩, hnt⟩
  · rintro ⟨⟨⟨h1, _⟩, hp⟩, hnt⟩
    exact ⟨⟨h1, Nat.le_floor hnt⟩, hp⟩

lemma integral_ite_div_id {n : ℕ} {x : ℝ} (hn1 : 1 ≤ n) (hnx : (n : ℝ) ≤ x) :
    ∫ t in (1 : ℝ)..x, (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t = log x - log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hn1)
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hint1 : IntervalIntegrable (fun t : ℝ => (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t)
      volume 1 (n : ℝ) := by
    refine IntervalIntegrable.congr_ae (f := fun _ : ℝ => (0 : ℝ)) intervalIntegrable_const ?_
    change ∀ᵐ t ∂volume.restrict (uIoc 1 (n : ℝ)), (0 : ℝ) = (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t
    rw [ae_restrict_iff' measurableSet_uIoc]
    have hne : ∀ᵐ t ∂volume, t ≠ (n : ℝ) := by
      simp [ae_iff]
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le h1n] at hmem
    have hlt : t < (n : ℝ) := lt_of_le_of_ne hmem.2 ht
    simp [not_le.mpr hlt]
  have hint2 : IntervalIntegrable (fun t : ℝ => (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t)
      volume (n : ℝ) x := by
    have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume (n : ℝ) x := by
      refine ContinuousOn.intervalIntegrable_of_Icc hnx ?_
      intro t ht
      exact continuousAt_inv₀ (by linarith [ht.1, hn_pos]) |>.continuousWithinAt
    refine hinv.congr ?_
    intro t ht
    rw [Set.uIoc_of_le hnx] at ht
    simp [ht.1.le, one_div]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpart1 : ∫ t in (1 : ℝ)..(n : ℝ), (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ : ℝ => (0 : ℝ))]
    · simp
    · have hne : ∀ᵐ t ∂volume, t ≠ (n : ℝ) := by
        simpa [ae_iff] using (measure_singleton (n : ℝ))
      filter_upwards [hne] with t ht hmem
      rw [Set.uIoc_of_le h1n] at hmem
      have hlt : t < (n : ℝ) := lt_of_le_of_ne hmem.2 ht
      simp [not_le.mpr hlt]
  have hpart2 : ∫ t in (n : ℝ)..x, (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t = log x - log (n : ℝ) := by
    have hcongr : ∫ t in (n : ℝ)..x, (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t =
        ∫ t in (n : ℝ)..x, t⁻¹ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hnx] at ht
      simp [ht.1, one_div]
    rw [hcongr, integral_inv_of_pos hn_pos (lt_of_lt_of_le hn_pos hnx), log_div (by linarith) hn_pos.ne']
  rw [hpart1, hpart2, zero_add]

lemma integral_smoothCount_div {x y : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, (smoothCount t y : ℝ) / t =
      (smoothCount x y : ℝ) * log x - ∑ n ∈ smoothSet x y, log (n : ℝ) := by
  have hcongr : ∫ t in (1 : ℝ)..x, (smoothCount t y : ℝ) / t =
      ∫ t in (1 : ℝ)..x, ∑ n ∈ smoothSet x y, (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    dsimp only
    rw [smoothCount_eq_sum_ite ht.2 (by linarith [ht.1]), Finset.sum_div]
  rw [hcongr, intervalIntegral.integral_finsetSum]
  · have hterm : ∀ n ∈ smoothSet x y,
        ∫ t in (1 : ℝ)..x, (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t = log x - log (n : ℝ) := by
      intro n hn
      rw [mem_smoothSet] at hn
      exact integral_ite_div_id hn.1.1 (le_trans (by exact_mod_cast hn.1.2) (Nat.floor_le (by linarith)))
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rfl
  · intro n hn
    rw [mem_smoothSet] at hn
    have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.1.2) (Nat.floor_le (by linarith))
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hint1 : IntervalIntegrable (fun t : ℝ => (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t)
        volume 1 (n : ℝ) := by
      refine IntervalIntegrable.congr_ae (f := fun _ : ℝ => (0 : ℝ)) intervalIntegrable_const ?_
      change ∀ᵐ t ∂volume.restrict (uIoc 1 (n : ℝ)), (0 : ℝ) = (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t
      rw [ae_restrict_iff' measurableSet_uIoc]
      have hne : ∀ᵐ t ∂volume, t ≠ (n : ℝ) := by
        simp [ae_iff]
      filter_upwards [hne] with t ht hmem
      rw [Set.uIoc_of_le h1n] at hmem
      have hlt : t < (n : ℝ) := lt_of_le_of_ne hmem.2 ht
      simp [not_le.mpr hlt]
    have hint2 : IntervalIntegrable (fun t : ℝ => (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t)
        volume (n : ℝ) x := by
      have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume (n : ℝ) x := by
        refine ContinuousOn.intervalIntegrable_of_Icc hnx ?_
        intro t ht
        exact continuousAt_inv₀ (by linarith [ht.1, hn_pos]) |>.continuousWithinAt
      refine hinv.congr ?_
      intro t ht
      rw [Set.uIoc_of_le hnx] at ht
      simp [ht.1.le, one_div]
    exact hint1.trans hint2

lemma log_eq_sum_prime_pow_ite {x y : ℝ} {n : ℕ} (hn : n ∈ smoothSet x y) :
    log (n : ℝ) =
      ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
        ∑ m ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊),
          if p ^ m ∣ n then log (p : ℝ) else 0 := by
  rw [mem_smoothSet] at hn
  have hn0 : n ≠ 0 := by omega
  have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod] at h
    have hsupp : n.factorization.support = n.primeFactors := Nat.support_factorization n
    rw [hsupp] at h
    exact_mod_cast h.symm
  have hlog : log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log (p : ℝ) := by
    rw [hprod, Real.log_prod]
    · apply Finset.sum_congr rfl
      intro p _
      rw [Real.log_pow]
    · intro p hp
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [hlog]
  have hsub : n.primeFactors ⊆ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact ⟨⟨hpr.two_le, Nat.le_floor (hn.2 p hp)⟩, hpr⟩
  rw [Finset.sum_subset hsub (fun p _ hp => by
    have h0 : n.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    rw [h0, Nat.cast_zero, zero_mul])]
  apply Finset.sum_congr rfl
  intro p hp
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  have hle_log : n.factorization p ≤ Nat.log p ⌊x⌋₊ := by
    rcases eq_or_ne (n.factorization p) 0 with h0 | hne
    · simp [h0]
    · apply Nat.le_log_of_pow_le hpr.one_lt
      exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p)) hn.1.2
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : (Finset.Icc 1 (Nat.log p ⌊x⌋₊)).filter (fun m => p ^ m ∣ n) =
      Finset.Icc 1 (n.factorization p) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hm1, _⟩, hdvd⟩
      exact ⟨hm1, (hpr.pow_dvd_iff_le_factorization hn0).mp hdvd⟩
    · rintro ⟨hm1, hm2⟩
      exact ⟨⟨hm1, hm2.trans hle_log⟩, (hpr.pow_dvd_iff_le_factorization hn0).mpr hm2⟩
  rw [hfilt]
  simp

lemma card_smoothSet_filter_dvd {x y : ℝ} {p m : ℕ} (hx : 0 ≤ x)
    (hp : p.Prime) (hpy : (p : ℝ) ≤ y) (hm : 1 ≤ m) :
    ((smoothSet x y).filter (fun n => p ^ m ∣ n)).card =
      smoothCount (x / (p : ℝ) ^ m) y := by
  unfold smoothCount
  symm
  refine Finset.card_bij (fun k _ => p ^ m * k) ?_ ?_ ?_
  · intro k hk
    rw [mem_smoothSet] at hk
    rw [Finset.mem_filter, mem_smoothSet]
    have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
    have hpm_rpos : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hpm_pos
    have hk_le : (k : ℝ) ≤ x / (p : ℝ) ^ m :=
      le_trans (by exact_mod_cast hk.1.2) (Nat.floor_le (div_nonneg hx hpm_rpos.le))
    have hprod_le : ((p ^ m * k : ℕ) : ℝ) ≤ x := by
      push_cast
      exact (le_div_iff₀' hpm_rpos).mp hk_le
    refine ⟨⟨⟨by nlinarith [hk.1.1], Nat.le_floor hprod_le⟩, ?_⟩, dvd_mul_right _ _⟩
    intro q hq
    rw [Nat.primeFactors_mul (ne_of_gt hpm_pos) (by omega), Finset.mem_union] at hq
    rcases hq with hq1 | hq2
    · have hqp : q = p := by
        rw [Nat.primeFactors_pow _ (by omega), hp.primeFactors] at hq1
        exact Finset.mem_singleton.mp hq1
      exact hqp ▸ hpy
    · exact hk.2 q hq2
  · intro k₁ _ k₂ _ heq
    exact mul_left_cancel₀ (pow_ne_zero m hp.ne_zero) heq
  · intro n hn
    rw [Finset.mem_filter, mem_smoothSet] at hn
    obtain ⟨k, rfl⟩ := hn.2
    have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
    have hpm_rpos : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hpm_pos
    have hk1 : 1 ≤ k := by
      by_contra! h0
      have : k = 0 := by omega
      subst this
      simp at hn
    have hprod_le : ((p ^ m * k : ℕ) : ℝ) ≤ x :=
      le_trans (by exact_mod_cast hn.1.1.2) (Nat.floor_le hx)
    have hk_le : (k : ℝ) ≤ x / (p : ℝ) ^ m := by
      rw [le_div_iff₀' hpm_rpos]
      exact_mod_cast hprod_le
    refine ⟨k, ?_, rfl⟩
    rw [mem_smoothSet]
    refine ⟨⟨hk1, Nat.le_floor hk_le⟩, fun q hq => hn.1.2 q ?_⟩
    rw [Nat.primeFactors_mul (ne_of_gt hpm_pos) (by omega), Finset.mem_union]
    exact Or.inr hq

theorem hildebrand_identity {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (smoothCount x y : ℝ) * log x =
      (∫ t in (1 : ℝ)..x, (smoothCount t y : ℝ) / t) +
      ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
        ∑ m ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊),
          (smoothCount (x / (p : ℝ) ^ m) y : ℝ) * log (p : ℝ) := by
  have hint := integral_smoothCount_div (y := y) hx
  have hsum : ∑ n ∈ smoothSet x y, log (n : ℝ) =
      ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
        ∑ m ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊),
          (smoothCount (x / (p : ℝ) ^ m) y : ℝ) * log (p : ℝ) := by
    calc
      ∑ n ∈ smoothSet x y, log (n : ℝ)
        = ∑ n ∈ smoothSet x y,
            ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
              ∑ m ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊),
                if p ^ m ∣ n then log (p : ℝ) else 0 :=
          Finset.sum_congr rfl (fun n hn => log_eq_sum_prime_pow_ite hn)
      _ = ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
            ∑ n ∈ smoothSet x y,
              ∑ m ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊),
                if p ^ m ∣ n then log (p : ℝ) else 0 := Finset.sum_comm
      _ = ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
            ∑ m ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊),
              ∑ n ∈ smoothSet x y,
                if p ^ m ∣ n then log (p : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro p _
          exact Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro m hm
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hpr : p.Prime := (Finset.mem_filter.mp hp).2
          have hpy : (p : ℝ) ≤ y :=
            le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
              (Nat.floor_le (by linarith))
          rw [card_smoothSet_filter_dvd (by linarith) hpr hpy (Finset.mem_Icc.mp hm).1]
  linarith

theorem hildebrand_split {x y : ℝ} (hy : 1 ≤ y) (hxy : y ≤ x) :
    (smoothCount x y : ℝ) * log x =
      (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
        (smoothCount (x / (p : ℝ)) y : ℝ) * log (p : ℝ)) +
      (∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
        ∑ m ∈ Finset.Icc 2 (Nat.log p ⌊x⌋₊),
          (smoothCount (x / (p : ℝ) ^ m) y : ℝ) * log (p : ℝ)) +
      (∫ t in (1 : ℝ)..x, (smoothCount t y : ℝ) / t) := by
  rw [hildebrand_identity (hy.trans hxy) hy]
  have hsplit_inner : ∀ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
      ∑ m ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊),
        (smoothCount (x / (p : ℝ) ^ m) y : ℝ) * log (p : ℝ) =
      (smoothCount (x / (p : ℝ)) y : ℝ) * log (p : ℝ) +
      ∑ m ∈ Finset.Icc 2 (Nat.log p ⌊x⌋₊),
        (smoothCount (x / (p : ℝ) ^ m) y : ℝ) * log (p : ℝ) := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hpy : p ≤ ⌊y⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hpx : p ≤ ⌊x⌋₊ := hpy.trans (Nat.floor_mono hxy)
    have hlog_ge1 : 1 ≤ Nat.log p ⌊x⌋₊ :=
      Nat.le_log_of_pow_le hpr.one_lt (by simpa using hpx)
    have hIcc : Finset.Icc 1 (Nat.log p ⌊x⌋₊) = insert 1 (Finset.Icc 2 (Nat.log p ⌊x⌋₊)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), pow_one]
  rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib]
  ring

lemma log_le_four_rpow_quarter {p : ℝ} (hp : 1 ≤ p) :
    log p ≤ 4 * p ^ (1 / 4 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have h1 : log (p ^ (1 / 4 : ℝ)) ≤ p ^ (1 / 4 : ℝ) - 1 :=
    log_le_sub_one_of_pos (rpow_pos_of_pos hp0 _)
  rw [log_rpow hp0] at h1
  linarith

lemma prime_pow_tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N M : ℕ,
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
        ∑ m ∈ Finset.Icc 2 M,
          log (p : ℝ) / (p : ℝ) ^ m * exp ((m : ℝ) * log (p : ℝ) / 4) ≤ C := by
  have hsumm : Summable (fun n : ℕ => ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  refine ⟨20 * (∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) + 1, ?_, ?_⟩
  · have hnn : 0 ≤ ∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ :=
      tsum_nonneg (fun n => inv_nonneg.mpr (rpow_nonneg (Nat.cast_nonneg n) _))
    linarith
  · intro N M
    have hterm : ∀ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
        ∑ m ∈ Finset.Icc 2 M,
          log (p : ℝ) / (p : ℝ) ^ m * exp ((m : ℝ) * log (p : ℝ) / 4) ≤
        20 * ((p : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
      intro p hp
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have hsq_pos : 0 < √(p : ℝ) := sqrt_pos.mpr hp0
      have hsq_ge : (4 / 3 : ℝ) ≤ √(p : ℝ) := by
        apply Real.le_sqrt_of_sq_le
        norm_num
        linarith
      have hlog_nn : 0 ≤ log (p : ℝ) := log_nonneg (by linarith)
      have hratio : log (p : ℝ) / ((p : ℝ) * √(p : ℝ)) ≤ 4 * ((p : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
        have h1 : log (p : ℝ) ≤ 4 * (p : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter (by linarith)
        have h2 : (p : ℝ) * √(p : ℝ) = (p : ℝ) ^ (3 / 2 : ℝ) := by
          rw [sqrt_eq_rpow, ← rpow_one_add' hp0.le (by norm_num)]
          norm_num
        rw [h2, div_le_iff₀ (rpow_pos_of_pos hp0 _)]
        calc
          log (p : ℝ) ≤ 4 * (p : ℝ) ^ (1 / 4 : ℝ) := h1
          _ = 4 * ((p : ℝ) ^ (5 / 4 : ℝ))⁻¹ * (p : ℝ) ^ (3 / 2 : ℝ) := by
            rw [mul_assoc, ← rpow_neg hp0.le, ← rpow_add hp0]
            norm_num
      rcases lt_or_ge M 2 with hM | hM
      · have hemp : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        positivity
      · have hIcc : Finset.Icc 2 M = insert 2 (Finset.Icc 3 M) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hm2 : log (p : ℝ) / (p : ℝ) ^ 2 * exp ((2 : ℝ) * log (p : ℝ) / 4) =
            log (p : ℝ) / ((p : ℝ) * √(p : ℝ)) := by
          have hexp : exp ((2 : ℝ) * log (p : ℝ) / 4) = √(p : ℝ) := by
            rw [show (2 : ℝ) * log (p : ℝ) / 4 = log (p : ℝ) / 2 by ring,
              ← log_sqrt hp0.le, exp_log hsq_pos]
          rw [hexp, pow_two]
          have hsq2 : √(p : ℝ) * √(p : ℝ) = (p : ℝ) := mul_self_sqrt hp0.le
          field_simp [hp0.ne', hsq_pos.ne']
          nlinarith
        have hge3 : ∑ m ∈ Finset.Icc 3 M,
            log (p : ℝ) / (p : ℝ) ^ m * exp ((m : ℝ) * log (p : ℝ) / 4) ≤
            4 * (log (p : ℝ) / ((p : ℝ) * √(p : ℝ))) := by
          have hstep : ∀ m ∈ Finset.Icc 3 M,
              log (p : ℝ) / (p : ℝ) ^ m * exp ((m : ℝ) * log (p : ℝ) / 4) ≤
              log (p : ℝ) * ((√(p : ℝ))⁻¹) ^ m := by
            intro m _
            have hexp : exp ((m : ℝ) * log (p : ℝ) / 4) ≤ (√(p : ℝ)) ^ m := by
              have h1 : exp ((m : ℝ) * log (p : ℝ) / 4) ≤ exp ((m : ℝ) * log (p : ℝ) / 2) := by
                apply exp_le_exp.mpr
                have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                nlinarith
              have h2 : exp ((m : ℝ) * log (p : ℝ) / 2) = (√(p : ℝ)) ^ m := by
                rw [show (m : ℝ) * log (p : ℝ) / 2 = (m : ℝ) * (log (p : ℝ) / 2) by ring,
                  ← log_sqrt hp0.le, exp_nat_mul, exp_log hsq_pos]
              exact h1.trans_eq h2
            have hp_sq : (p : ℝ) ^ m = (√(p : ℝ)) ^ m * (√(p : ℝ)) ^ m := by
              rw [← mul_pow, mul_self_sqrt hp0.le]
            calc
              log (p : ℝ) / (p : ℝ) ^ m * exp ((m : ℝ) * log (p : ℝ) / 4)
                ≤ log (p : ℝ) / (p : ℝ) ^ m * (√(p : ℝ)) ^ m := by
                  gcongr
              _ = log (p : ℝ) * ((√(p : ℝ))⁻¹) ^ m := by
                  rw [hp_sq, inv_pow]
                  have hpow0 : (√(p : ℝ)) ^ m ≠ 0 := pow_ne_zero m hsq_pos.ne'
                  field_simp [hpow0]
          refine (Finset.sum_le_sum hstep).trans ?_
          rw [← Finset.mul_sum]
          have hr_lt1 : (√(p : ℝ))⁻¹ < 1 := by
            rw [inv_lt_one_iff₀]
            exact Or.inr (by linarith)
          have hr_nn : 0 ≤ (√(p : ℝ))⁻¹ := inv_nonneg.mpr hsq_pos.le
          have hgeom : ∑ m ∈ Finset.Icc 3 M, ((√(p : ℝ))⁻¹) ^ m ≤
              ((√(p : ℝ))⁻¹) ^ 3 / (1 - (√(p : ℝ))⁻¹) := by
            rcases lt_or_ge M 3 with hM3 | hM3
            · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
              exact div_nonneg (pow_nonneg hr_nn 3) (by linarith)
            · have hshift : ∑ m ∈ Finset.Icc 3 M, ((√(p : ℝ))⁻¹) ^ m =
                  ((√(p : ℝ))⁻¹) ^ 3 * ∑ k ∈ Finset.range (M - 3 + 1), ((√(p : ℝ))⁻¹) ^ k := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun m _ => m - 3) ?_ ?_ ?_ ?_
                · intro m hm; rw [Finset.mem_range]; rw [Finset.mem_Icc] at hm; omega
                · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂; omega
                · intro k hk; rw [Finset.mem_range] at hk
                  exact ⟨k + 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro m hm; rw [Finset.mem_Icc] at hm
                  rw [← pow_add, show 3 + (m - 3) = m by omega]
              rw [hshift, geom_sum_eq hr_lt1.ne]
              have hnum : ((√(p : ℝ))⁻¹) ^ (M - 3 + 1) - 1 ≥ -1 := by
                have := pow_nonneg hr_nn (M - 3 + 1)
                linarith
              have hdiv : (((√(p : ℝ))⁻¹) ^ (M - 3 + 1) - 1) / ((√(p : ℝ))⁻¹ - 1) ≤
                  1 / (1 - (√(p : ℝ))⁻¹) := by
                have heq : (((√(p : ℝ))⁻¹) ^ (M - 3 + 1) - 1) / ((√(p : ℝ))⁻¹ - 1) =
                    (1 - ((√(p : ℝ))⁻¹) ^ (M - 3 + 1)) / (1 - (√(p : ℝ))⁻¹) := by
                  rw [div_eq_div_iff (by linarith) (by linarith)]
                  ring
                rw [heq]
                exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn (M - 3 + 1)]) (by linarith)
              calc
                ((√(p : ℝ))⁻¹) ^ 3 * ((((√(p : ℝ))⁻¹) ^ (M - 3 + 1) - 1) / ((√(p : ℝ))⁻¹ - 1))
                  ≤ ((√(p : ℝ))⁻¹) ^ 3 * (1 / (1 - (√(p : ℝ))⁻¹)) :=
                    mul_le_mul_of_nonneg_left hdiv (pow_nonneg hr_nn 3)
                _ = ((√(p : ℝ))⁻¹) ^ 3 / (1 - (√(p : ℝ))⁻¹) := by ring
          have h1m : (1 / 4 : ℝ) ≤ 1 - (√(p : ℝ))⁻¹ := by
            have hinv : (√(p : ℝ))⁻¹ ≤ 3 / 4 := by
              rw [inv_le_comm₀ hsq_pos (by norm_num)]
              norm_num
              exact hsq_ge
            linarith
          have hcube : ((√(p : ℝ))⁻¹) ^ 3 = ((p : ℝ) * √(p : ℝ))⁻¹ := by
            rw [pow_succ, pow_two, ← mul_inv, ← mul_inv, mul_self_sqrt hp0.le]
          have hbound : ((√(p : ℝ))⁻¹) ^ 3 / (1 - (√(p : ℝ))⁻¹) ≤ 4 * ((p : ℝ) * √(p : ℝ))⁻¹ := by
            rw [hcube, div_le_iff₀ (by linarith)]
            have : 0 ≤ ((p : ℝ) * √(p : ℝ))⁻¹ := inv_nonneg.mpr (mul_nonneg hp0.le hsq_pos.le)
            nlinarith
          calc
            log (p : ℝ) * ∑ m ∈ Finset.Icc 3 M, ((√(p : ℝ))⁻¹) ^ m
              ≤ log (p : ℝ) * (4 * ((p : ℝ) * √(p : ℝ))⁻¹) :=
                mul_le_mul_of_nonneg_left (hgeom.trans hbound) hlog_nn
            _ = 4 * (log (p : ℝ) / ((p : ℝ) * √(p : ℝ))) := by ring
        push_cast
        rw [hm2]
        linarith
    calc
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          ∑ m ∈ Finset.Icc 2 M,
            log (p : ℝ) / (p : ℝ) ^ m * exp ((m : ℝ) * log (p : ℝ) / 4)
        ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, 20 * ((p : ℝ) ^ (5 / 4 : ℝ))⁻¹ :=
          Finset.sum_le_sum hterm
      _ = 20 * ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ((p : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ 20 * (∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) := by
          gcongr
          exact hsumm.sum_le_tsum _ (fun n _ => inv_nonneg.mpr (rpow_nonneg (Nat.cast_nonneg n) _))
      _ ≤ _ := by linarith

lemma integral_sqrt_div_le {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, √(x / t) ≤ 2 * x := by
  have hx0 : 0 < x := by linarith
  have hcongr : ∫ t in (1 : ℝ)..x, √(x / t) = √x * ∫ t in (1 : ℝ)..x, (√t)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    dsimp only
    rw [Real.sqrt_div hx0.le, div_eq_mul_inv]
  rw [hcongr]
  have hftc : ∫ t in (1 : ℝ)..x, (√t)⁻¹ = 2 * √x - 2 := by
    have hcont : ContinuousOn (fun t : ℝ => 2 * √t) (Icc 1 x) :=
      (continuous_const.mul continuous_sqrt).continuousOn
    have hderiv : ∀ t ∈ Ioo 1 x, HasDerivAt (fun s : ℝ => 2 * √s) (√t)⁻¹ t := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hst : √t ≠ 0 := (sqrt_pos.mpr (by linarith [ht.1])).ne'
      have h := (Real.hasDerivAt_sqrt ht0).const_mul (2 : ℝ)
      have hval : 2 * (1 / (2 * √t)) = (√t)⁻¹ := by
        field_simp [hst]
      rwa [hval] at h
    have hint : IntervalIntegrable (fun t : ℝ => (√t)⁻¹) volume 1 x := by
      refine ContinuousOn.intervalIntegrable_of_Icc hx ?_
      intro t ht
      exact (continuous_sqrt.continuousAt.inv₀ (sqrt_pos.mpr (by linarith [ht.1])).ne').continuousWithinAt
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hcont hderiv hint
    simpa [Real.sqrt_one] using h
  rw [hftc]
  have hsq : √x * √x = x := mul_self_sqrt hx0.le
  nlinarith [sqrt_nonneg x]

end HildebrandId


namespace AbelSum

open Filter Real MeasureTheory Set intervalIntegral Finset
open scoped BigOperators Chebyshev

lemma abs_theta_sub_le_self {t : ℝ} (ht : 0 ≤ t) :
    |θ t - t| ≤ t := by
  have h1 : 0 ≤ θ t := Chebyshev.theta_nonneg t
  have h2 : θ t ≤ log 4 * t := Chebyshev.theta_le_log4_mul_x ht
  have hlog4 : log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have : log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    push_cast
    linarith
  rw [abs_le]
  constructor <;> nlinarith

lemma theta_eq_sum_ite {t z : ℝ} (ht0 : 0 ≤ t) (htz : t ≤ z) :
    θ t = ∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime,
      if (p : ℝ) ≤ t then log (p : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_primesLE]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1
  ext p
  simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hple, hpr⟩
    have hpt : (p : ℝ) ≤ t := le_trans (by exact_mod_cast hple) (Nat.floor_le ht0)
    exact ⟨⟨⟨hpr.two_le, hple.trans (Nat.floor_mono htz)⟩, hpr⟩, hpt⟩
  · rintro ⟨⟨⟨_, _⟩, hpr⟩, hpt⟩
    exact ⟨Nat.le_floor hpt, hpr⟩

lemma piecewise_ftc {a b c : ℝ} {f f' : ℝ → ℝ}
    (hab : a ≤ b) (hf_cont : ContinuousOn f (Icc a b))
    (hf'_int : IntervalIntegrable f' volume a b)
    (hd1 : ∀ t ∈ Ioo a b, t ≠ c → HasDerivAt f (f' t) t) :
    ∫ t in a..b, f' t = f b - f a := by
  rcases le_or_gt c a with hca | hca
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf_cont
      (fun t ht => hd1 t ht (by linarith [ht.1])) hf'_int
  · rcases le_or_gt b c with hbc | hbc
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf_cont
        (fun t ht => hd1 t ht (by linarith [ht.2])) hf'_int
    · have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hca.le
        (hf_cont.mono (Set.Icc_subset_Icc_right hbc.le))
        (fun t ht => hd1 t ⟨ht.1, ht.2.trans hbc⟩ (ne_of_lt ht.2))
        (hf'_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hca.le hbc.le)))
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbc.le
        (hf_cont.mono (Set.Icc_subset_Icc_left hca.le))
        (fun t ht => hd1 t ⟨hca.trans ht.1, ht.2⟩ (ne_of_gt ht.1))
        (hf'_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hca.le hbc.le)))
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hf'_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hca.le hbc.le)))
        (hf'_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hca.le hbc.le)))
      linarith

lemma intervalIntegrable_ite_mul {a b p : ℝ} {F : ℝ → ℝ}
    (hap : a ≤ p) (hpb : p ≤ b) (hF : IntervalIntegrable F volume a b) :
    IntervalIntegrable (fun t : ℝ => if p ≤ t then F t else 0) volume a b := by
  have h1 : IntervalIntegrable (fun t : ℝ => if p ≤ t then F t else 0) volume a p := by
    refine IntervalIntegrable.congr_ae (f := fun _ : ℝ => (0 : ℝ)) intervalIntegrable_const ?_
    change ∀ᵐ t ∂volume.restrict (uIoc a p), (0 : ℝ) = if p ≤ t then F t else 0
    rw [ae_restrict_iff' measurableSet_uIoc]
    have hne : ∀ᵐ t ∂volume, t ≠ p := by simp [ae_iff]
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le hap] at hmem
    simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
  have h2 : IntervalIntegrable (fun t : ℝ => if p ≤ t then F t else 0) volume p b := by
    refine (hF.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hap hpb))).congr ?_
    intro t ht
    rw [Set.uIoc_of_le hpb] at ht
    simp [ht.1.le]
  exact h1.trans h2

lemma integral_ite_mul {a b p : ℝ} {F : ℝ → ℝ}
    (hap : a ≤ p) (hpb : p ≤ b) (hF : IntervalIntegrable F volume a b) :
    ∫ t in a..b, (if p ≤ t then F t else 0) = ∫ t in p..b, F t := by
  have h1 : IntervalIntegrable (fun t : ℝ => if p ≤ t then F t else 0) volume a p := by
    refine IntervalIntegrable.congr_ae (f := fun _ : ℝ => (0 : ℝ)) intervalIntegrable_const ?_
    change ∀ᵐ t ∂volume.restrict (uIoc a p), (0 : ℝ) = if p ≤ t then F t else 0
    rw [ae_restrict_iff' measurableSet_uIoc]
    have hne : ∀ᵐ t ∂volume, t ≠ p := by simp [ae_iff]
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le hap] at hmem
    simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
  have h2 : IntervalIntegrable (fun t : ℝ => if p ≤ t then F t else 0) volume p b := by
    refine (hF.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hap hpb))).congr ?_
    intro t ht
    rw [Set.uIoc_of_le hpb] at ht
    simp [ht.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hp1 : ∫ t in a..p, (if p ≤ t then F t else 0) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ : ℝ => (0 : ℝ))]
    · simp
    · have hne : ∀ᵐ t ∂volume, t ≠ p := by simp [ae_iff]
      filter_upwards [hne] with t ht hmem
      rw [Set.uIoc_of_le hap] at hmem
      simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
  have hp2 : ∫ t in p..b, (if p ≤ t then F t else 0) = ∫ t in p..b, F t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hpb] at ht
    simp [ht.1]
  rw [hp1, hp2, zero_add]

lemma abel_theta_identity {z c : ℝ} {g g' : ℝ → ℝ}
    (hz : 1 ≤ z)
    (hg_cont : ContinuousOn g (Icc 1 z))
    (hg'_int : IntervalIntegrable g' volume 1 z)
    (hg_deriv : ∀ t ∈ Ioo 1 z, t ≠ c → HasDerivAt g (g' t) t) :
    (∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, (log (p : ℝ) / (p : ℝ)) * g (p : ℝ)) -
      (∫ t in (1 : ℝ)..z, g t / t) =
      (θ z - z) * (g z / z) + g 1 -
        ∫ t in (1 : ℝ)..z, (θ t - t) * (g' t / t - g t / t ^ 2) := by
  let h (t : ℝ) : ℝ := g t / t
  let h' (t : ℝ) : ℝ := g' t / t - g t / t ^ 2
  have hh_cont : ContinuousOn h (Icc 1 z) :=
    hg_cont.div continuousOn_id (fun t ht => by dsimp; linarith [ht.1])
  have hinv_cont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc 1 z) := by
    rw [Set.uIcc_of_le hz]
    exact continuousOn_id.inv₀ (fun t ht => by dsimp; linarith [ht.1])
  have hg'_div_int : IntervalIntegrable (fun t : ℝ => g' t / t) volume 1 z := by
    have h1 := hg'_int.mul_continuousOn hinv_cont
    simpa [div_eq_mul_inv] using h1
  have hg_div2_int : IntervalIntegrable (fun t : ℝ => g t / t ^ 2) volume 1 z := by
    refine ContinuousOn.intervalIntegrable_of_Icc hz ?_
    exact hg_cont.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (by dsimp; linarith [ht.1]))
  have hh'_int : IntervalIntegrable h' volume 1 z := hg'_div_int.sub hg_div2_int
  have hh_deriv : ∀ t ∈ Ioo 1 z, t ≠ c → HasDerivAt h (h' t) t := by
    intro t ht htc
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hd := (hg_deriv t ht htc).div (hasDerivAt_id' t) ht0
    have hval : (g' t * t - g t * 1) / t ^ 2 = h' t := by
      dsimp [h']
      field_simp [ht0]
    rwa [hval] at hd
  have hftc_h : ∀ p : ℝ, 1 ≤ p → p ≤ z → ∫ t in p..z, h' t = h z - h p := by
    intro p hp1 hpz
    exact piecewise_ftc (c := c) hpz
      (hh_cont.mono (Set.Icc_subset_Icc_left hp1))
      (hh'_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hp1 hpz)))
      (fun t ht htc => hh_deriv t ⟨lt_of_le_of_lt hp1 ht.1, ht.2⟩ htc)
  have hftc_g : ∫ t in (1 : ℝ)..z, g' t = g z - g 1 :=
    piecewise_ftc (c := c) hz hg_cont hg'_int hg_deriv
  have htheta_int : IntervalIntegrable (fun t : ℝ => θ t * h' t) volume 1 z := by
    have hcongr : ∀ t ∈ Set.uIoc 1 z,
        θ t * h' t = ∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime,
          if (p : ℝ) ≤ t then log (p : ℝ) * h' t else 0 := by
      intro t ht
      rw [Set.uIoc_of_le hz] at ht
      rw [theta_eq_sum_ite (by linarith [ht.1]) ht.2, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> ring
    have hsum_int : IntervalIntegrable
        (fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime,
          if (p : ℝ) ≤ t then log (p : ℝ) * h' t else 0) volume 1 z := by
      have h1 := IntervalIntegrable.sum ((Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime) (fun p hp => by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
          have : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          exact_mod_cast (by omega : 1 ≤ p)
        have hpz : (p : ℝ) ≤ z :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
            (Nat.floor_le (by linarith))
        exact intervalIntegrable_ite_mul hp1 hpz (hh'_int.const_mul (log (p : ℝ))))
      exact h1.congr (fun t _ => Finset.sum_apply t _ _)
    exact hsum_int.congr (fun t ht => (hcongr t ht).symm)
  have htheta_eval : ∫ t in (1 : ℝ)..z, θ t * h' t =
      θ z * h z - ∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, log (p : ℝ) * h (p : ℝ) := by
    have hcongr : ∫ t in (1 : ℝ)..z, θ t * h' t =
        ∫ t in (1 : ℝ)..z, ∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime,
          if (p : ℝ) ≤ t then log (p : ℝ) * h' t else 0 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hz] at ht
      dsimp only
      rw [theta_eq_sum_ite (by linarith [ht.1]) ht.2, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> ring
    rw [hcongr, intervalIntegral.integral_finsetSum]
    · have hterm : ∀ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime,
          ∫ t in (1 : ℝ)..z, (if (p : ℝ) ≤ t then log (p : ℝ) * h' t else 0) =
            log (p : ℝ) * h z - log (p : ℝ) * h (p : ℝ) := by
        intro p hp
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
          have : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          exact_mod_cast (by omega : 1 ≤ p)
        have hpz : (p : ℝ) ≤ z :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
            (Nat.floor_le (by linarith))
        rw [integral_ite_mul hp1 hpz (hh'_int.const_mul (log (p : ℝ))),
          intervalIntegral.integral_const_mul, hftc_h (p : ℝ) hp1 hpz]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have htz : ∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, log (p : ℝ) = θ z := by
        rw [theta_eq_sum_ite (by linarith) le_rfl]
        apply Finset.sum_congr rfl
        intro p hp
        have hpz : (p : ℝ) ≤ z :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
            (Nat.floor_le (by linarith))
        simp [hpz]
      rw [htz]
    · intro p hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        have : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        exact_mod_cast (by omega : 1 ≤ p)
      have hpz : (p : ℝ) ≤ z :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
          (Nat.floor_le (by linarith))
      exact intervalIntegrable_ite_mul hp1 hpz (hh'_int.const_mul (log (p : ℝ)))
  have hid_int : IntervalIntegrable (fun t : ℝ => t * h' t) volume 1 z := by
    have h1 := hh'_int.mul_continuousOn (continuousOn_id : ContinuousOn (fun t : ℝ => t) (Set.uIcc 1 z))
    simpa [mul_comm] using h1
  have hid_eval : ∫ t in (1 : ℝ)..z, t * h' t = g z - g 1 - ∫ t in (1 : ℝ)..z, g t / t := by
    have hcongr : ∫ t in (1 : ℝ)..z, t * h' t = ∫ t in (1 : ℝ)..z, (g' t - g t / t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hz] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      dsimp [h']
      field_simp [ht0]
    rw [hcongr, intervalIntegral.integral_sub hg'_int (hh_cont.intervalIntegrable_of_Icc hz), hftc_g]
  have hsub : ∫ t in (1 : ℝ)..z, (θ t - t) * h' t =
      (∫ t in (1 : ℝ)..z, θ t * h' t) - (∫ t in (1 : ℝ)..z, t * h' t) := by
    have hcongr : (fun t : ℝ => (θ t - t) * h' t) = fun t : ℝ => θ t * h' t - t * h' t := by
      ext t; ring
    rw [hcongr, intervalIntegral.integral_sub htheta_int hid_int]
  have hsum_eq : ∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, (log (p : ℝ) / (p : ℝ)) * g (p : ℝ) =
      ∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, log (p : ℝ) * h (p : ℝ) := by
    apply Finset.sum_congr rfl
    intro p _
    dsimp [h]
    ring
  have hzhz : z * (g z / z) = g z := mul_div_cancel₀ _ (by linarith)
  change (∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, (log (p : ℝ) / (p : ℝ)) * g (p : ℝ)) -
      (∫ t in (1 : ℝ)..z, g t / t) =
      (θ z - z) * h z + g 1 - ∫ t in (1 : ℝ)..z, (θ t - t) * h' t
  rw [hsum_eq, hsub, htheta_eval, hid_eval]
  have : (θ z - z) * h z = θ z * h z - g z := by
    dsimp [h]
    rw [sub_mul, hzhz]
  linarith

lemma integral_inv_mul_log_sq_le {b : ℝ} (hb : exp 1 ≤ b) :
    ∫ t in (exp 1)..b, (t * (log t) ^ 2)⁻¹ ≤ 1 := by
  have he_pos : (0 : ℝ) < exp 1 := exp_pos 1
  have hftc : ∫ t in (exp 1)..b, (t * (log t) ^ 2)⁻¹ = 1 - (log b)⁻¹ := by
    have hcont : ContinuousOn (fun t : ℝ => -(log t)⁻¹) (Icc (exp 1) b) := by
      refine ContinuousOn.neg (ContinuousOn.inv₀ (ContinuousOn.log continuousOn_id ?_) ?_)
      · intro t ht; linarith [ht.1, he_pos]
      · intro t ht
        have h1 : 1 ≤ log t := by
          have := log_le_log he_pos ht.1
          rwa [log_exp] at this
        linarith
    have hderiv : ∀ t ∈ Ioo (exp 1) b,
        HasDerivAt (fun s : ℝ => -(log s)⁻¹) (t * (log t) ^ 2)⁻¹ t := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1, he_pos]
      have hlog1 : 1 < log t := by
        have := log_lt_log he_pos ht.1
        rwa [log_exp] at this
      have hlog0 : log t ≠ 0 := by linarith
      have hd := ((hasDerivAt_log ht0).inv hlog0).neg
      have hval : -(-t⁻¹ / (log t) ^ 2) = (t * (log t) ^ 2)⁻¹ := by
        field_simp [ht0, hlog0]
      rwa [hval] at hd
    have hint : IntervalIntegrable (fun t : ℝ => (t * (log t) ^ 2)⁻¹) volume (exp 1) b := by
      refine ContinuousOn.intervalIntegrable_of_Icc hb ?_
      refine ContinuousOn.inv₀ (continuousOn_id.mul ((ContinuousOn.log continuousOn_id ?_).pow 2)) ?_
      · intro t ht; dsimp; linarith [ht.1, he_pos]
      · intro t ht
        have h1 : 1 ≤ log t := by
          have := log_le_log he_pos ht.1
          rwa [log_exp] at this
        exact mul_ne_zero (by dsimp; linarith [ht.1, he_pos]) (pow_ne_zero 2 (by linarith))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hcont hderiv hint
    rw [log_exp, inv_one] at h
    linarith
  rw [hftc]
  have hlogb : 0 < log b := by
    have := log_le_log he_pos hb
    rw [log_exp] at this
    linarith
  have : 0 ≤ (log b)⁻¹ := inv_nonneg.mpr hlogb.le
  linarith

lemma abel_theta_abs_le {y z c C₀ : ℝ} {g g' : ℝ → ℝ}
    (hC₀ : 1 ≤ C₀)
    (hθ : ∀ t : ℝ, 2 ≤ t → |θ t - t| ≤ C₀ * t / (log t) ^ 2)
    (hy : exp 2 ≤ y)
    (hz_lo : √y ≤ z)
    (hz_hi : z ≤ y)
    (hg_cont : ContinuousOn g (Icc 1 z))
    (hg_nn : ∀ t ∈ Icc 1 z, 0 ≤ g t)
    (hg_mono : MonotoneOn g (Icc 1 z))
    (hg'_nn : ∀ t ∈ Icc 1 z, 0 ≤ g' t)
    (hg'_int : IntervalIntegrable g' volume 1 z)
    (hg_deriv : ∀ t ∈ Ioo 1 z, t ≠ c → HasDerivAt g (g' t) t) :
    |(∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, (log (p : ℝ) / (p : ℝ)) * g (p : ℝ)) -
      (∫ t in (1 : ℝ)..z, g t / t)| ≤
      (8 * C₀ / (log y) ^ 2) * g z + g 1 + 2 * g (exp 1) +
        2 * C₀ * g (√y) + (4 * C₀ / (log y) ^ 2) * ∫ t in (1 : ℝ)..z, g t / t := by
  have he1_ge2 : (2 : ℝ) ≤ exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h1_le_e : (1 : ℝ) ≤ exp 1 := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le (exp_pos 2) hy
  have hlogy_ge2 : 2 ≤ log y := by
    have := log_le_log (exp_pos 2) hy
    rwa [log_exp] at this
  have hlogy_pos : 0 < log y := by linarith
  have he_le_sq : exp 1 ≤ √y := by
    apply Real.le_sqrt_of_sq_le
    rw [← exp_nat_mul]
    simpa using hy
  have h1_le_sq : 1 ≤ √y := h1_le_e.trans he_le_sq
  have hz1 : 1 ≤ z := h1_le_sq.trans hz_lo
  have hlog_sq : log (√y) = log y / 2 := log_sqrt hy_pos.le
  rw [abel_theta_identity hz1 hg_cont hg'_int hg_deriv]
  have hbd_z : |(θ z - z) * (g z / z)| ≤ (4 * C₀ / (log y) ^ 2) * g z := by
    have hz2 : 2 ≤ z := he1_ge2.trans (he_le_sq.trans hz_lo)
    have hlogz_ge : log y / 2 ≤ log z := by
      rw [← hlog_sq]
      exact log_le_log (by linarith) hz_lo
    have hlogz_sq : (log y) ^ 2 / 4 ≤ (log z) ^ 2 := by nlinarith
    have h1 := hθ z hz2
    have hgz_nn : 0 ≤ g z := hg_nn z ⟨hz1, le_rfl⟩
    rw [abs_mul, abs_of_nonneg (div_nonneg hgz_nn (by linarith))]
    calc
      |θ z - z| * (g z / z) ≤ (C₀ * z / (log z) ^ 2) * (g z / z) :=
        mul_le_mul_of_nonneg_right h1 (div_nonneg hgz_nn (by linarith))
      _ = (C₀ / (log z) ^ 2) * g z := by field_simp [show z ≠ 0 by linarith]
      _ ≤ (C₀ / ((log y) ^ 2 / 4)) * g z := by
        gcongr
      _ = (4 * C₀ / (log y) ^ 2) * g z := by ring
  -- Bound the integral term by splitting [1, z] into [1, e], [e, √y], [√y, z]
  let F (t : ℝ) : ℝ := |θ t - t| * (g' t / t + g t / t ^ 2)
  have hinv_cont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc 1 z) := by
    rw [Set.uIcc_of_le hz1]
    exact continuousOn_id.inv₀ (fun t ht => by dsimp; linarith [ht.1])
  have hg'_div_int : IntervalIntegrable (fun t : ℝ => g' t / t) volume 1 z := by
    simpa [div_eq_mul_inv] using hg'_int.mul_continuousOn hinv_cont
  have hg_div2_int : IntervalIntegrable (fun t : ℝ => g t / t ^ 2) volume 1 z :=
    (hg_cont.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (by dsimp; linarith [ht.1]))).intervalIntegrable_of_Icc hz1
  have hsum_int : IntervalIntegrable (fun t : ℝ => g' t / t + g t / t ^ 2) volume 1 z :=
    hg'_div_int.add hg_div2_int
  have hmeas_err : AEStronglyMeasurable (fun t : ℝ => |θ t - t|) (volume.restrict (uIoc 1 z)) := by
    have hm : Measurable (fun t : ℝ => |θ t - t|) :=
      ((Chebyshev.theta_mono.measurable).sub measurable_id).abs
    exact hm.aestronglyMeasurable
  have hF_int : IntervalIntegrable F volume 1 z := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz1]
    have hsum_ioc : IntegrableOn (fun t : ℝ => g' t / t + g t / t ^ 2) (Ioc 1 z) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hz1).mp hsum_int
    have hmeas_ioc : AEStronglyMeasurable (fun t : ℝ => |θ t - t|) (volume.restrict (Ioc 1 z)) :=
      (((Chebyshev.theta_mono.measurable).sub measurable_id).abs).aestronglyMeasurable
    have hbdd : ∀ᵐ t ∂volume.restrict (Ioc 1 z), ‖|θ t - t|‖ ≤ z := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall (fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_theta_sub_le_self (by linarith [ht.1])).trans ht.2
    exact hsum_ioc.bdd_mul hmeas_ioc hbdd
  have h_abs_int : |∫ t in (1 : ℝ)..z, (θ t - t) * (g' t / t - g t / t ^ 2)| ≤
      ∫ t in (1 : ℝ)..z, F t := by
    calc
      |∫ t in (1 : ℝ)..z, (θ t - t) * (g' t / t - g t / t ^ 2)|
        ≤ ∫ t in (1 : ℝ)..z, |(θ t - t) * (g' t / t - g t / t ^ 2)| :=
          intervalIntegral.abs_integral_le_integral_abs hz1
      _ ≤ ∫ t in (1 : ℝ)..z, F t := by
          have hsub_int : IntervalIntegrable (fun t : ℝ => (θ t - t) * (g' t / t - g t / t ^ 2)) volume 1 z := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz1]
            have hsub_ioc : IntegrableOn (fun t : ℝ => g' t / t - g t / t ^ 2) (Ioc 1 z) volume :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le hz1).mp (hg'_div_int.sub hg_div2_int)
            have hm : AEStronglyMeasurable (fun t : ℝ => θ t - t) (volume.restrict (Ioc 1 z)) :=
              ((Chebyshev.theta_mono.measurable).sub measurable_id).aestronglyMeasurable
            have hbdd : ∀ᵐ t ∂volume.restrict (Ioc 1 z), ‖θ t - t‖ ≤ z := by
              rw [ae_restrict_iff' measurableSet_Ioc]
              refine Filter.Eventually.of_forall (fun t ht => ?_)
              rw [Real.norm_eq_abs]
              exact (abs_theta_sub_le_self (by linarith [ht.1])).trans ht.2
            exact hsub_ioc.bdd_mul hm hbdd
          apply intervalIntegral.integral_mono_on hz1 hsub_int.abs hF_int
          intro t ht
          dsimp [F]
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have h1 : 0 ≤ g' t / t := div_nonneg (hg'_nn t ht) (by linarith [ht.1])
          have h2 : 0 ≤ g t / t ^ 2 := div_nonneg (hg_nn t ht) (sq_nonneg t)
          rw [abs_le]
          constructor <;> linarith
  -- Split ∫ 1..z F = ∫ 1..e F + ∫ e..√y F + ∫ √y..z F
  have hF_1e : IntervalIntegrable F volume 1 (exp 1) :=
    hF_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le h1_le_e (he_le_sq.trans hz_lo)))
  have hF_esq : IntervalIntegrable F volume (exp 1) (√y) :=
    hF_int.mono_set (by
      rw [Set.uIcc_of_le he_le_sq, Set.uIcc_of_le hz1]
      exact Set.Icc_subset_Icc h1_le_e hz_lo)
  have hF_sqz : IntervalIntegrable F volume (√y) z :=
    hF_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le h1_le_sq hz_lo))
  have hF_1sq : IntervalIntegrable F volume 1 (√y) := hF_1e.trans hF_esq
  have hF_split : ∫ t in (1 : ℝ)..z, F t =
      (∫ t in (1 : ℝ)..(exp 1), F t) + (∫ t in (exp 1)..(√y), F t) + (∫ t in (√y)..z, F t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hF_1e hF_esq,
      intervalIntegral.integral_add_adjacent_intervals hF_1sq hF_sqz]
  -- Helper: ∫ a..b g' = g b - g a
  have hftc_g : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ z → ∫ t in a..b, g' t = g b - g a := by
    intro a b ha1 hab hbz
    exact piecewise_ftc (c := c) hab
      (hg_cont.mono (Set.Icc_subset_Icc ha1 hbz))
      (hg'_int.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le hz1]; exact Set.Icc_subset_Icc ha1 hbz))
      (fun t ht htc => hg_deriv t ⟨lt_of_le_of_lt ha1 ht.1, lt_of_lt_of_le ht.2 hbz⟩ htc)
  -- Piece 1: [1, e]
  have hP1 : ∫ t in (1 : ℝ)..(exp 1), F t ≤ 2 * g (exp 1) := by
    have hg'_1e : IntervalIntegrable g' volume 1 (exp 1) :=
      hg'_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le h1_le_e (he_le_sq.trans hz_lo)))
    have hinv_1e : IntervalIntegrable (fun t : ℝ => g (exp 1) / t) volume 1 (exp 1) :=
      (continuousOn_const.div continuousOn_id (fun t ht => by dsimp; linarith [ht.1])).intervalIntegrable_of_Icc h1_le_e
    calc
      ∫ t in (1 : ℝ)..(exp 1), F t
        ≤ ∫ t in (1 : ℝ)..(exp 1), (g' t + g (exp 1) / t) := by
          apply intervalIntegral.integral_mono_on h1_le_e hF_1e (hg'_1e.add hinv_1e)
          intro t ht
          have ht_z : t ∈ Icc 1 z := ⟨ht.1, ht.2.trans (he_le_sq.trans hz_lo)⟩
          have ht0 : 0 < t := by linarith [ht.1]
          have h1 : |θ t - t| ≤ t := abs_theta_sub_le_self ht0.le
          have h2 : g t ≤ g (exp 1) :=
            hg_mono ht_z ⟨h1_le_e, he_le_sq.trans hz_lo⟩ ht.2
          dsimp [F]
          calc
            |θ t - t| * (g' t / t + g t / t ^ 2)
              ≤ t * (g' t / t + g t / t ^ 2) :=
                mul_le_mul_of_nonneg_right h1 (add_nonneg (div_nonneg (hg'_nn t ht_z) ht0.le)
                  (div_nonneg (hg_nn t ht_z) (sq_nonneg t)))
            _ = g' t + g t / t := by field_simp [ht0.ne']
            _ ≤ g' t + g (exp 1) / t := by gcongr
      _ = (∫ t in (1 : ℝ)..(exp 1), g' t) + (∫ t in (1 : ℝ)..(exp 1), g (exp 1) / t) :=
          intervalIntegral.integral_add hg'_1e hinv_1e
      _ = (g (exp 1) - g 1) + g (exp 1) := by
          rw [hftc_g 1 (exp 1) le_rfl h1_le_e (he_le_sq.trans hz_lo)]
          congr 1
          simp_rw [div_eq_mul_inv]
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (exp_pos 1),
            div_one, log_exp, mul_one]
      _ ≤ 2 * g (exp 1) := by linarith [hg_nn 1 ⟨le_rfl, hz1⟩]
  -- Piece 2: [e, √y]
  have hP2 : ∫ t in (exp 1)..(√y), F t ≤ 2 * C₀ * g (√y) := by
    have hg'_esq : IntervalIntegrable g' volume (exp 1) (√y) :=
      hg'_int.mono_set (by
        rw [Set.uIcc_of_le he_le_sq, Set.uIcc_of_le hz1]
        exact Set.Icc_subset_Icc h1_le_e hz_lo)
    have hlog2_int : IntervalIntegrable (fun t : ℝ => (t * (log t) ^ 2)⁻¹) volume (exp 1) (√y) := by
      refine ContinuousOn.intervalIntegrable_of_Icc he_le_sq ?_
      refine ContinuousOn.inv₀ (continuousOn_id.mul ((ContinuousOn.log continuousOn_id ?_).pow 2)) ?_
      · intro t ht; dsimp; linarith [ht.1, exp_pos 1]
      · intro t ht
        have h1 : 1 ≤ log t := by
          have := log_le_log (exp_pos 1) ht.1; rwa [log_exp] at this
        exact mul_ne_zero (by dsimp; linarith [ht.1, exp_pos 1]) (pow_ne_zero 2 (by linarith))
    have hdom_int : IntervalIntegrable
        (fun t : ℝ => C₀ * g' t + (C₀ * g (√y)) * (t * (log t) ^ 2)⁻¹) volume (exp 1) (√y) :=
      (hg'_esq.const_mul C₀).add (hlog2_int.const_mul (C₀ * g (√y)))
    calc
      ∫ t in (exp 1)..(√y), F t
        ≤ ∫ t in (exp 1)..(√y), (C₀ * g' t + (C₀ * g (√y)) * (t * (log t) ^ 2)⁻¹) := by
          apply intervalIntegral.integral_mono_on he_le_sq hF_esq hdom_int
          intro t ht
          have ht_z : t ∈ Icc 1 z := ⟨h1_le_e.trans ht.1, ht.2.trans hz_lo⟩
          have ht2 : 2 ≤ t := he1_ge2.trans ht.1
          have ht0 : 0 < t := by linarith
          have hlog1 : 1 ≤ log t := by
            have := log_le_log (exp_pos 1) ht.1; rwa [log_exp] at this
          have hlog_sq1 : 1 ≤ (log t) ^ 2 := by nlinarith
          have h1 := hθ t ht2
          have h2 : g t ≤ g (√y) := hg_mono ht_z ⟨h1_le_sq, hz_lo⟩ ht.2
          dsimp [F]
          calc
            |θ t - t| * (g' t / t + g t / t ^ 2)
              ≤ (C₀ * t / (log t) ^ 2) * (g' t / t + g t / t ^ 2) :=
                mul_le_mul_of_nonneg_right h1 (add_nonneg (div_nonneg (hg'_nn t ht_z) ht0.le)
                  (div_nonneg (hg_nn t ht_z) (sq_nonneg t)))
            _ = C₀ * g' t / (log t) ^ 2 + C₀ * g t * (t * (log t) ^ 2)⁻¹ := by
                field_simp [ht0.ne', show log t ≠ 0 by linarith]
            _ ≤ C₀ * g' t + (C₀ * g (√y)) * (t * (log t) ^ 2)⁻¹ := by
                have ha : C₀ * g' t / (log t) ^ 2 ≤ C₀ * g' t :=
                  div_le_self (mul_nonneg (by linarith) (hg'_nn t ht_z)) hlog_sq1
                have hb : C₀ * g t * (t * (log t) ^ 2)⁻¹ ≤ (C₀ * g (√y)) * (t * (log t) ^ 2)⁻¹ := by
                  gcongr
                linarith
      _ = C₀ * (∫ t in (exp 1)..(√y), g' t) +
            (C₀ * g (√y)) * (∫ t in (exp 1)..(√y), (t * (log t) ^ 2)⁻¹) := by
          rw [intervalIntegral.integral_add (hg'_esq.const_mul C₀) (hlog2_int.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ C₀ * g (√y) + (C₀ * g (√y)) * 1 := by
          rw [hftc_g (exp 1) (√y) h1_le_e he_le_sq hz_lo]
          have hge_nn : 0 ≤ g (exp 1) := hg_nn (exp 1) ⟨h1_le_e, he_le_sq.trans hz_lo⟩
          have hgsq_nn : 0 ≤ g (√y) := hg_nn (√y) ⟨h1_le_sq, hz_lo⟩
          have hint1 := integral_inv_mul_log_sq_le he_le_sq
          have hmul1 : C₀ * (g (√y) - g (exp 1)) ≤ C₀ * g (√y) := by nlinarith
          have hmul2 : (C₀ * g (√y)) * (∫ t in (exp 1)..(√y), (t * (log t) ^ 2)⁻¹) ≤
              (C₀ * g (√y)) * 1 := mul_le_mul_of_nonneg_left hint1 (mul_nonneg (by linarith) hgsq_nn)
          linarith
      _ = 2 * C₀ * g (√y) := by ring
  -- Piece 3: [√y, z]
  have hP3 : ∫ t in (√y)..z, F t ≤
      (4 * C₀ / (log y) ^ 2) * g z + (4 * C₀ / (log y) ^ 2) * ∫ t in (1 : ℝ)..z, g t / t := by
    have hg'_sqz : IntervalIntegrable g' volume (√y) z :=
      hg'_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le h1_le_sq hz_lo))
    have hgdiv_1z : IntervalIntegrable (fun t : ℝ => g t / t) volume 1 z :=
      (hg_cont.div continuousOn_id (fun t ht => by dsimp; linarith [ht.1])).intervalIntegrable_of_Icc hz1
    have hgdiv_sqz : IntervalIntegrable (fun t : ℝ => g t / t) volume (√y) z :=
      hgdiv_1z.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le h1_le_sq hz_lo))
    have hcoeff_nn : 0 ≤ 4 * C₀ / (log y) ^ 2 := by positivity
    calc
      ∫ t in (√y)..z, F t
        ≤ ∫ t in (√y)..z, (4 * C₀ / (log y) ^ 2) * (g' t + g t / t) := by
          apply intervalIntegral.integral_mono_on hz_lo hF_sqz ((hg'_sqz.add hgdiv_sqz).const_mul _)
          intro t ht
          have ht_z : t ∈ Icc 1 z := ⟨h1_le_sq.trans ht.1, ht.2⟩
          have ht2 : 2 ≤ t := he1_ge2.trans (he_le_sq.trans ht.1)
          have ht0 : 0 < t := by linarith
          have hlogt : log y / 2 ≤ log t := by
            rw [← hlog_sq]
            exact log_le_log (by linarith) ht.1
          have hlogt_sq : (log y) ^ 2 / 4 ≤ (log t) ^ 2 := by nlinarith
          have h1 := hθ t ht2
          dsimp [F]
          calc
            |θ t - t| * (g' t / t + g t / t ^ 2)
              ≤ (C₀ * t / (log t) ^ 2) * (g' t / t + g t / t ^ 2) :=
                mul_le_mul_of_nonneg_right h1 (add_nonneg (div_nonneg (hg'_nn t ht_z) ht0.le)
                  (div_nonneg (hg_nn t ht_z) (sq_nonneg t)))
            _ = (C₀ / (log t) ^ 2) * (g' t + g t / t) := by
                field_simp [ht0.ne', show log t ≠ 0 by linarith]
            _ ≤ (C₀ / ((log y) ^ 2 / 4)) * (g' t + g t / t) := by
                gcongr
                exact add_nonneg (hg'_nn t ht_z) (div_nonneg (hg_nn t ht_z) ht0.le)
            _ = (4 * C₀ / (log y) ^ 2) * (g' t + g t / t) := by ring
      _ = (4 * C₀ / (log y) ^ 2) * ((∫ t in (√y)..z, g' t) + (∫ t in (√y)..z, g t / t)) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hg'_sqz hgdiv_sqz]
      _ ≤ (4 * C₀ / (log y) ^ 2) * (g z + ∫ t in (1 : ℝ)..z, g t / t) := by
          apply mul_le_mul_of_nonneg_left _ hcoeff_nn
          rw [hftc_g (√y) z h1_le_sq hz_lo le_rfl]
          have hgsq_nn : 0 ≤ g (√y) := hg_nn (√y) ⟨h1_le_sq, hz_lo⟩
          have hgdiv_1sq : IntervalIntegrable (fun t : ℝ => g t / t) volume 1 (√y) :=
            hgdiv_1z.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le h1_le_sq hz_lo))
          have hnn_1sq : 0 ≤ ∫ t in (1 : ℝ)..(√y), g t / t := by
            apply intervalIntegral.integral_nonneg h1_le_sq
            intro t ht
            exact div_nonneg (hg_nn t ⟨ht.1, ht.2.trans hz_lo⟩) (by linarith [ht.1])
          have hadd := intervalIntegral.integral_add_adjacent_intervals hgdiv_1sq hgdiv_sqz
          linarith
      _ = (4 * C₀ / (log y) ^ 2) * g z + (4 * C₀ / (log y) ^ 2) * ∫ t in (1 : ℝ)..z, g t / t := by ring
  have hg1_nn : 0 ≤ g 1 := hg_nn 1 ⟨le_rfl, hz1⟩
  have htri : |(θ z - z) * (g z / z) + g 1 - ∫ t in (1 : ℝ)..z, (θ t - t) * (g' t / t - g t / t ^ 2)| ≤
      |(θ z - z) * (g z / z)| + |g 1| + |∫ t in (1 : ℝ)..z, (θ t - t) * (g' t / t - g t / t ^ 2)| := by
    calc
      |(θ z - z) * (g z / z) + g 1 - ∫ t in (1 : ℝ)..z, (θ t - t) * (g' t / t - g t / t ^ 2)|
        ≤ |(θ z - z) * (g z / z) + g 1| + |∫ t in (1 : ℝ)..z, (θ t - t) * (g' t / t - g t / t ^ 2)| :=
          abs_sub _ _
      _ ≤ |(θ z - z) * (g z / z)| + |g 1| + |∫ t in (1 : ℝ)..z, (θ t - t) * (g' t / t - g t / t ^ 2)| := by
          gcongr
          exact abs_add_le _ _
  rw [abs_of_nonneg hg1_nn] at htri
  have h8 : 4 * C₀ / (log y) ^ 2 * g z + 4 * C₀ / (log y) ^ 2 * g z = 8 * C₀ / (log y) ^ 2 * g z := by
    ring
  linarith

end AbelSum

namespace HildebrandBootstrap

open Filter Real MeasureTheory Set intervalIntegral Finset
open scoped BigOperators Chebyshev Topology
open DickmanFn HildebrandId AbelSum

lemma integral_rho_div_id {u y a : ℝ} (hy : exp 2 ≤ y) (ha0 : 0 ≤ a) :
    ∫ t in (1 : ℝ)..(exp (a * log y)), rho (u - log t / log y) / t =
      log y * ∫ s in (0 : ℝ)..a, rho (u - s) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (exp_pos 2) hy
  have hlogy_pos : 0 < log y := by
    have := log_le_log (exp_pos 2) hy
    rw [log_exp] at this; linarith
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun r : ℝ => exp (r * log y)) (log y * exp (s * log y)) s := by
    intro s _
    have h1 := ((hasDerivAt_id s).mul_const (log y)).exp
    simpa only [id_eq, one_mul, mul_comm] using h1
  have hcont_d : ContinuousOn (fun s : ℝ => log y * exp (s * log y)) (Set.uIcc 0 a) :=
    (continuous_const.mul (continuous_exp.comp (continuous_id.mul continuous_const))).continuousOn
  have hcont_f : ContinuousOn (fun t : ℝ => rho (u - log t / log y) / t)
      ((fun r : ℝ => exp (r * log y)) '' Set.uIcc 0 a) := by
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · refine continuous_rho.comp_continuousOn ?_
      refine continuousOn_const.sub ((ContinuousOn.log continuousOn_id ?_).div_const _)
      intro t ht
      rcases ht with ⟨s, _, rfl⟩
      exact (exp_pos _).ne'
    · intro t ht
      rcases ht with ⟨s, _, rfl⟩
      exact (exp_pos _).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := a)
    hderiv hcont_d hcont_f
  simp only [zero_mul, exp_zero] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [Function.comp_apply]
  rw [log_exp, mul_div_cancel_right₀ s hlogy_pos.ne']
  have hexp0 : exp (s * log y) ≠ 0 := (exp_pos _).ne'
  field_simp [hexp0]

noncomputable def W (u y : ℝ) : ℝ :=
  (1 / (u * rho u * log y)) *
    ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
      (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)

noncomputable def W1 (u y : ℝ) : ℝ :=
  (1 / (u * rho u * log y)) *
    ∑ p ∈ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime,
      (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)

noncomputable def eta0 (C₀ u y : ℝ) : ℝ :=
  10 * C₀ * (√(log (u + 2)) / (√u * log y) + 1 / (log y) ^ 2)

lemma dickman_abel_bound_general {C₀ u y z : ℝ}
    (hC₀ : 1 ≤ C₀)
    (hθ : ∀ t : ℝ, 2 ≤ t → |θ t - t| ≤ C₀ * t / (log t) ^ 2)
    (hy : exp 2 ≤ y)
    (hz_lo : √y ≤ z)
    (hz_hi : z ≤ y)
    (hu : 1 ≤ u)
    (hfrac : rhoRatio u ≤ log y / 4) :
    |(∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime,
        (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) -
      (∫ t in (1 : ℝ)..z, rho (u - log t / log y) / t)| ≤
      u * rho u * log y * eta0 C₀ u y := by
  have hy_pos : 0 < y := lt_of_lt_of_le (exp_pos 2) hy
  have hlogy_ge2 : 2 ≤ log y := by
    have := log_le_log (exp_pos 2) hy
    rw [log_exp] at this
    linarith
  have hlogy_pos : 0 < log y := by linarith
  have he_le_sq : exp 1 ≤ √y := by
    apply Real.le_sqrt_of_sq_le
    rw [← exp_nat_mul]
    simpa using hy
  have h1_le_sq : 1 ≤ √y := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) he_le_sq
  have hz1 : 1 ≤ z := h1_le_sq.trans hz_lo
  let g (t : ℝ) : ℝ := rho (u - log t / log y)
  let gL (t : ℝ) : ℝ := rho (u - log t / log y - 1) / ((u - log t / log y) * t * log y)
  let g' (t : ℝ) : ℝ := if 1 < u - log t / log y then gL t else 0
  let c : ℝ := exp ((u - 1) * log y)
  have hc1 : 1 ≤ c := Real.one_le_exp (mul_nonneg (by linarith) hlogy_pos.le)
  have hv_ge : ∀ t ∈ Icc 1 z, u - 1 ≤ u - log t / log y := by
    intro t ht
    have hlogt : log t ≤ log y := log_le_log (by linarith [ht.1]) (ht.2.trans hz_hi)
    have hdiv : log t / log y ≤ 1 := (div_le_one hlogy_pos).mpr hlogt
    linarith
  have hg_cont : ContinuousOn g (Icc 1 z) := by
    refine continuous_rho.comp_continuousOn ?_
    exact continuousOn_const.sub ((ContinuousOn.log continuousOn_id (fun t ht => by dsimp; linarith [ht.1])).div_const _)
  have hg_nn : ∀ t ∈ Icc 1 z, 0 ≤ g t := fun t ht =>
    (rho_pos (by linarith [hv_ge t ht])).le
  have hg_mono : MonotoneOn g (Icc 1 z) := by
    intro a ha b hb hab
    have hlog : log a ≤ log b := log_le_log (by linarith [ha.1]) hab
    have hdiv : log a / log y ≤ log b / log y := div_le_div_of_nonneg_right hlog hlogy_pos.le
    exact rho_antitone (mem_Ici.mpr (by linarith [hv_ge b hb]))
      (mem_Ici.mpr (by linarith [hv_ge a ha])) (by linarith)
  have hg'_nn : ∀ t ∈ Icc 1 z, 0 ≤ g' t := by
    intro t ht
    dsimp [g', gL]
    split_ifs with hlt
    · exact div_nonneg (rho_pos (by linarith)).le (mul_nonneg (mul_nonneg (by linarith) (by linarith [ht.1])) hlogy_pos.le)
    · exact le_rfl
  have hg'_int : IntervalIntegrable g' volume 1 z := by
    set c0 := min z c
    have hc0_lo : 1 ≤ c0 := le_min hz1 hc1
    have hc0_hi : c0 ≤ z := min_le_left z c
    have hc0_c : c0 ≤ c := min_le_right z c
    have hleft : IntervalIntegrable g' volume 1 c0 := by
      have hgL_cont : ContinuousOn gL (Icc 1 c0) := by
        refine ContinuousOn.div ?_ ?_ ?_
        · refine continuous_rho.comp_continuousOn ?_
          exact (continuousOn_const.sub ((ContinuousOn.log continuousOn_id (fun t ht => by dsimp; linarith [ht.1])).div_const _)).sub continuousOn_const
        · exact ((continuousOn_const.sub ((ContinuousOn.log continuousOn_id (fun t ht => by dsimp; linarith [ht.1])).div_const _)).mul continuousOn_id).mul continuousOn_const
        · intro t ht
          have hlogt : log t ≤ (u - 1) * log y := by
            have := log_le_log (by linarith [ht.1]) (ht.2.trans hc0_c)
            rwa [log_exp] at this
          have hv1 : 1 ≤ u - log t / log y := by
            have hdiv : log t / log y ≤ u - 1 := (div_le_iff₀ hlogy_pos).mpr hlogt
            linarith
          exact mul_ne_zero (mul_ne_zero (by linarith) (by dsimp; linarith [ht.1])) hlogy_pos.ne'
      refine (hgL_cont.intervalIntegrable_of_Icc hc0_lo).congr_ae ?_
      change ∀ᵐ t ∂volume.restrict (uIoc 1 c0), gL t = g' t
      rw [ae_restrict_iff' measurableSet_uIoc]
      have hne : ∀ᵐ t ∂volume, t ≠ c0 := by simp [ae_iff]
      filter_upwards [hne] with t ht hmem
      rw [Set.uIoc_of_le hc0_lo] at hmem
      have hlt_c : t < c := lt_of_lt_of_le (lt_of_le_of_ne hmem.2 ht) hc0_c
      have hlogt : log t < (u - 1) * log y := by
        have := log_lt_log (by linarith [hmem.1]) hlt_c
        rwa [log_exp] at this
      have hv1 : 1 < u - log t / log y := by
        have hdiv : log t / log y < u - 1 := (div_lt_iff₀ hlogy_pos).mpr hlogt
        linarith
      simp [g', hv1]
    have hright : IntervalIntegrable g' volume c0 z := by
      refine IntervalIntegrable.congr_ae (f := fun _ : ℝ => (0 : ℝ)) intervalIntegrable_const ?_
      change ∀ᵐ t ∂volume.restrict (uIoc c0 z), (0 : ℝ) = g' t
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with t hmem
      rw [Set.uIoc_of_le hc0_hi] at hmem
      have hgt_c : c < t := by
        have : c0 < z := lt_of_lt_of_le hmem.1 hmem.2
        have hc_eq : c0 = c := min_eq_right (by
          by_contra! hzc
          have : c0 = z := min_eq_left hzc.le
          linarith)
        linarith [hmem.1]
      have hlogt : (u - 1) * log y < log t := by
        have := log_lt_log (exp_pos _) hgt_c
        rwa [log_exp] at this
      have hv1 : ¬ (1 < u - log t / log y) := by
        have hdiv : u - 1 < log t / log y := (lt_div_iff₀ hlogy_pos).mpr hlogt
        linarith
      simp [g', hv1]
    exact hleft.trans hright
  have hg_deriv : ∀ t ∈ Ioo 1 z, t ≠ c → HasDerivAt g (g' t) t := by
    intro t ht htc
    have ht0 : t ≠ 0 := by linarith [ht.1]
    rcases lt_or_gt_of_ne htc with hlt | hgt
    · have hlogt : log t < (u - 1) * log y := by
        have := log_lt_log (by linarith [ht.1]) hlt
        rwa [log_exp] at this
      have hv1 : 1 < u - log t / log y := by
        have hdiv : log t / log y < u - 1 := (div_lt_iff₀ hlogy_pos).mpr hlogt
        linarith
      have hinner : HasDerivAt (fun s : ℝ => u - log s / log y) (-(t⁻¹ / log y)) t :=
        ((hasDerivAt_log ht0).div_const (log y)).const_sub u
      have hcomp := (hasDerivAt_rho hv1).comp t hinner
      have hval : (-rho (u - log t / log y - 1) / (u - log t / log y)) * -(t⁻¹ / log y) = g' t := by
        simp only [g', gL, hv1, ↓reduceIte]
        have hv0 : u - log t / log y ≠ 0 := by linarith
        field_simp [hv0, ht0, hlogy_pos.ne']
      simpa [g, Function.comp_def, hval] using hcomp
    · have hlogt : (u - 1) * log y < log t := by
        have := log_lt_log (exp_pos _) hgt
        rwa [log_exp] at this
      have hv1 : u - log t / log y < 1 := by
        have hdiv : u - 1 < log t / log y := (lt_div_iff₀ hlogy_pos).mpr hlogt
        linarith
      have hev : g =ᶠ[𝓝 t] fun _ : ℝ => (1 : ℝ) := by
        filter_upwards [eventually_gt_nhds hgt] with s hs
        have hlogs : (u - 1) * log y < log s := by
          have := log_lt_log (exp_pos _) hs
          rwa [log_exp] at this
        have hvs : u - log s / log y ≤ 1 := by
          have hdiv : u - 1 < log s / log y := (lt_div_iff₀ hlogy_pos).mpr hlogs
          linarith
        exact rho_eq_one hvs
      have hconst := (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
      have hg'0 : g' t = 0 := by simp [g', not_lt.mpr hv1.le]
      rwa [← hg'0] at hconst
  have hmain := abel_theta_abs_le hC₀ hθ hy hz_lo hz_hi hg_cont hg_nn hg_mono hg'_nn hg'_int hg_deriv
  -- Now bound each of the 5 terms on the RHS of hmain
  have hru_pos : 0 < rho u := rho_pos (by linarith)
  have hgz : g z ≤ u * rho u * (log y / 4) := by
    have h1 : g z ≤ rho (u - 1) :=
      rho_antitone (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith [hv_ge z ⟨hz1, le_rfl⟩]))
        (hv_ge z ⟨hz1, le_rfl⟩)
    have h2 : rho (u - 1) = u * rho u * rhoRatio u := by
      unfold rhoRatio
      field_simp [show u ≠ 0 by linarith, hru_pos.ne']
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hfrac (by positivity))
  have hg1 : g 1 = rho u := by simp [g]
  have hge : g (exp 1) ≤ 2 * rho u := by
    have h1 : g (exp 1) = rho (u - 1 / log y) := by simp [g]
    rw [h1]
    have h2 := rho_le_rho_mul_exp hu (by linarith [div_pos zero_lt_one hlogy_pos] : u - 1 / log y ≤ u)
    rw [show u - (u - 1 / log y) = 1 / log y by ring] at h2
    have hexp_le : exp (1 / log y * rhoRatio u) ≤ 2 := by
      have harg : 1 / log y * rhoRatio u ≤ 1 / 4 := by
        rw [one_div, inv_mul_le_iff₀ hlogy_pos]
        linarith
      have h4 : (exp (1 / 4 : ℝ)) ^ 4 < 2 ^ 4 := by
        rw [← exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      have hlt : exp (1 / 4 : ℝ) < 2 := by
        by_contra! hge2
        have : (2 : ℝ) ^ 4 ≤ (exp (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hge2 4
        linarith
      exact (exp_le_exp.mpr harg).trans hlt.le
    calc
      rho (u - 1 / log y) ≤ rho u * exp (1 / log y * rhoRatio u) := h2
      _ ≤ rho u * 2 := mul_le_mul_of_nonneg_left hexp_le hru_pos.le
      _ = 2 * rho u := by ring
  have hgsq : g (√y) ≤ rho u * (√6 * √u * √(log (u + 2))) := by
    have h1 : g (√y) = rho (u - 1 / 2) := by
      dsimp [g]
      rw [log_sqrt hy_pos.le]
      congr 1
      field_simp [hlogy_pos.ne']
    rw [h1]
    refine (rho_sub_half_le hu).trans (mul_le_mul_of_nonneg_left ?_ hru_pos.le)
    have hlog_nn : 0 ≤ log (u + 2) := log_nonneg (by linarith)
    have hsq_eq : √6 * √u * √(log (u + 2)) = √(6 * u * log (u + 2)) := by
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
    rw [hsq_eq]
    apply Real.sqrt_le_sqrt
    have : 2 * (u + 2) ≤ 6 * u := by linarith
    nlinarith
  have hint_le : ∫ t in (1 : ℝ)..z, g t / t ≤ log y * (u * rho u) := by
    have hfull : ∫ t in (1 : ℝ)..y, g t / t = log y * (u * rho u) := by
      have hy_eq : exp (1 * log y) = y := by rw [one_mul, exp_log hy_pos]
      have h := integral_rho_div_id (u := u) hy zero_le_one
      rw [hy_eq] at h
      rw [h]
      congr 1
      rw [intervalIntegral.integral_comp_sub_left rho u, sub_zero, ← rho_integral_eq hu]
    rw [← hfull]
    have hg_cont_y : ContinuousOn g (Icc 1 y) := by
      refine continuous_rho.comp_continuousOn ?_
      exact continuousOn_const.sub ((ContinuousOn.log continuousOn_id (fun t ht => by dsimp; linarith [ht.1])).div_const _)
    have hint_1z : IntervalIntegrable (fun t : ℝ => g t / t) volume 1 z :=
      (hg_cont.div continuousOn_id (fun t ht => by dsimp; linarith [ht.1])).intervalIntegrable_of_Icc hz1
    have hint_zy : IntervalIntegrable (fun t : ℝ => g t / t) volume z y :=
      ((hg_cont_y.mono (Set.Icc_subset_Icc_left hz1)).div continuousOn_id
        (fun t ht => by dsimp; linarith [ht.1, hz1])).intervalIntegrable_of_Icc hz_hi
    have hnn_zy : 0 ≤ ∫ t in z..y, g t / t := by
      apply intervalIntegral.integral_nonneg hz_hi
      intro t ht
      have hlogt : log t ≤ log y := log_le_log (by linarith [ht.1, hz1]) ht.2
      have hdiv : log t / log y ≤ 1 := (div_le_one hlogy_pos).mpr hlogt
      exact div_nonneg (rho_pos (by linarith)).le (by linarith [ht.1, hz1])
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_1z hint_zy
    linarith
  -- Combine all 5 bounds
  have hlog3 : 1 ≤ log (u + 2) := by
    have h1 : exp 1 ≤ u + 2 := by linarith [Real.exp_one_lt_d9]
    have h2 := log_le_log (exp_pos 1) h1
    rwa [log_exp] at h2
  have hsq_u : 1 ≤ √u := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu
  have hsq_log : 1 ≤ √(log (u + 2)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog3
  have h1_le_sq : rho u ≤ rho u * √u * √(log (u + 2)) := by
    have : 1 ≤ √u * √(log (u + 2)) := by nlinarith
    nlinarith
  have h2sq6 : 2 * √6 ≤ 5 := by
    have : (2 * √6) ^ 2 ≤ (5 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 6]
  have hterm1 : (8 * C₀ / (log y) ^ 2) * g z ≤ 2 * C₀ * (u * rho u / log y) := by
    calc
      (8 * C₀ / (log y) ^ 2) * g z ≤ (8 * C₀ / (log y) ^ 2) * (u * rho u * (log y / 4)) :=
        mul_le_mul_of_nonneg_left hgz (by positivity)
      _ = 2 * C₀ * (u * rho u / log y) := by field_simp [hlogy_pos.ne']; ring
  have hterm2 : g 1 + 2 * g (exp 1) ≤ 5 * C₀ * (rho u * √u * √(log (u + 2))) := by
    have : g 1 + 2 * g (exp 1) ≤ 5 * rho u := by linarith
    nlinarith
  have hterm3 : 2 * C₀ * g (√y) ≤ 5 * C₀ * (rho u * √u * √(log (u + 2))) := by
    calc
      2 * C₀ * g (√y) ≤ 2 * C₀ * (rho u * (√6 * √u * √(log (u + 2)))) :=
        mul_le_mul_of_nonneg_left hgsq (by linarith)
      _ = (2 * √6) * (C₀ * (rho u * √u * √(log (u + 2)))) := by ring
      _ ≤ 5 * (C₀ * (rho u * √u * √(log (u + 2)))) :=
        mul_le_mul_of_nonneg_right h2sq6 (by positivity)
      _ = 5 * C₀ * (rho u * √u * √(log (u + 2))) := by ring
  have hterm4 : (4 * C₀ / (log y) ^ 2) * ∫ t in (1 : ℝ)..z, g t / t ≤
      4 * C₀ * (u * rho u / log y) := by
    calc
      (4 * C₀ / (log y) ^ 2) * ∫ t in (1 : ℝ)..z, g t / t
        ≤ (4 * C₀ / (log y) ^ 2) * (log y * (u * rho u)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 4 * C₀ * (u * rho u / log y) := by field_simp [hlogy_pos.ne']
  have hrhs_eq : u * rho u * log y * eta0 C₀ u y =
      10 * C₀ * (rho u * √u * √(log (u + 2))) + 10 * C₀ * (u * rho u / log y) := by
    unfold eta0
    have hsu_pos : 0 < √u := sqrt_pos.mpr (by linarith)
    have hsq_u2 : √u * √u = u := mul_self_sqrt (by linarith)
    field_simp [hsu_pos.ne', hlogy_pos.ne']
    linear_combination -(log y * √(log (u + 2))) * hsq_u2
  have h6le10 : 6 * C₀ * (u * rho u / log y) ≤ 10 * C₀ * (u * rho u / log y) := by
    have : 0 ≤ C₀ * (u * rho u / log y) := by positivity
    linarith
  exact hmain.trans (by linarith)

lemma abs_W_sub_one_le {C₀ u y : ℝ}
    (hC₀ : 1 ≤ C₀)
    (hθ : ∀ t : ℝ, 2 ≤ t → |θ t - t| ≤ C₀ * t / (log t) ^ 2)
    (hy : exp 2 ≤ y) (hu : 1 ≤ u) (hfrac : rhoRatio u ≤ log y / 4) :
    |W u y - 1| ≤ eta0 C₀ u y := by
  have hy_pos : 0 < y := lt_of_lt_of_le (exp_pos 2) hy
  have hlogy_pos : 0 < log y := by
    have := log_le_log (exp_pos 2) hy
    rw [log_exp] at this
    linarith
  have hsq_le : √y ≤ y := by
    have h1 : 1 ≤ y := le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hy
    exact Real.sqrt_le_iff.mpr ⟨hy_pos.le, by nlinarith⟩
  have hden_pos : 0 < u * rho u * log y := mul_pos (mul_pos (by linarith) (rho_pos (by linarith))) hlogy_pos
  have hint : ∫ t in (1 : ℝ)..y, rho (u - log t / log y) / t = u * rho u * log y := by
    have hy_eq : exp (1 * log y) = y := by rw [one_mul, exp_log hy_pos]
    have h := integral_rho_div_id (u := u) hy zero_le_one
    rw [hy_eq] at h
    rw [h, intervalIntegral.integral_comp_sub_left rho u, sub_zero, ← rho_integral_eq hu]
    ring
  have hbd := dickman_abel_bound_general hC₀ hθ hy hsq_le le_rfl hu hfrac
  rw [hint] at hbd
  have heq : W u y - 1 =
      (1 / (u * rho u * log y)) *
        ((∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
            (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) - u * rho u * log y) := by
    unfold W
    rw [mul_sub, one_div_mul_cancel hden_pos.ne']
  rw [heq, abs_mul, abs_of_pos (one_div_pos.mpr hden_pos)]
  calc
    (1 / (u * rho u * log y)) * _ ≤ (1 / (u * rho u * log y)) * (u * rho u * log y * eta0 C₀ u y) :=
      mul_le_mul_of_nonneg_left hbd (one_div_pos.mpr hden_pos).le
    _ = eta0 C₀ u y := by rw [← mul_assoc, one_div_mul_cancel hden_pos.ne', one_mul]

lemma W1_le_half_add_eta0 {C₀ u y : ℝ}
    (hC₀ : 1 ≤ C₀)
    (hθ : ∀ t : ℝ, 2 ≤ t → |θ t - t| ≤ C₀ * t / (log t) ^ 2)
    (hy : exp 2 ≤ y) (hu : 1 ≤ u) (hfrac : rhoRatio u ≤ log y / 4) :
    W1 u y ≤ 1 / 2 + eta0 C₀ u y := by
  have hy_pos : 0 < y := lt_of_lt_of_le (exp_pos 2) hy
  have hlogy_pos : 0 < log y := by
    have := log_le_log (exp_pos 2) hy
    rw [log_exp] at this
    linarith
  have hsq_le : √y ≤ y := by
    have h1 : 1 ≤ y := le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hy
    exact Real.sqrt_le_iff.mpr ⟨hy_pos.le, by nlinarith⟩
  have hden_pos : 0 < u * rho u * log y := mul_pos (mul_pos (by linarith) (rho_pos (by linarith))) hlogy_pos
  have hint_le : ∫ t in (1 : ℝ)..(√y), rho (u - log t / log y) / t ≤ (1 / 2 : ℝ) * (u * rho u * log y) := by
    have hsq_eq : exp ((1 / 2 : ℝ) * log y) = √y := by
      rw [show (1 / 2 : ℝ) * log y = log y / 2 by ring, ← log_sqrt hy_pos.le, exp_log (sqrt_pos.mpr hy_pos)]
    have h := integral_rho_div_id (u := u) hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [hsq_eq] at h
    rw [h]
    have hhalf := integral_rho_half_le hu
    nlinarith
  have hbd := dickman_abel_bound_general hC₀ hθ hy le_rfl hsq_le hu hfrac
  have hsum_le : ∑ p ∈ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime,
      (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y) ≤
      (1 / 2 + eta0 C₀ u y) * (u * rho u * log y) := by
    have h1 := (abs_le.mp hbd).2
    linarith
  unfold W1
  calc
    (1 / (u * rho u * log y)) * _ ≤ (1 / (u * rho u * log y)) * ((1 / 2 + eta0 C₀ u y) * (u * rho u * log y)) :=
      mul_le_mul_of_nonneg_left hsum_le (one_div_pos.mpr hden_pos).le
    _ = 1 / 2 + eta0 C₀ u y := by
      rw [mul_left_comm, one_div_mul_cancel hden_pos.ne', mul_one]

lemma W1_le_W {u y : ℝ} (hy : exp 2 ≤ y) (hu : 1 ≤ u) :
    W1 u y ≤ W u y := by
  have hy_pos : 0 < y := lt_of_lt_of_le (exp_pos 2) hy
  have hlogy_pos : 0 < log y := by
    have := log_le_log (exp_pos 2) hy
    rw [log_exp] at this
    linarith
  have hsq_le : √y ≤ y := by
    have h1 : 1 ≤ y := le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hy
    exact Real.sqrt_le_iff.mpr ⟨hy_pos.le, by nlinarith⟩
  have hden_pos : 0 < u * rho u * log y := mul_pos (mul_pos (by linarith) (rho_pos (by linarith))) hlogy_pos
  unfold W1 W
  apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr hden_pos).le
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hsq_le)⟩, hp.2⟩
  · intro p hp _
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hpy : (p : ℝ) ≤ y :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.floor_le hy_pos.le)
    have hdiv : log (p : ℝ) / log y ≤ 1 :=
      (div_le_one hlogy_pos).mpr (log_le_log (by exact_mod_cast (by omega : 0 < p)) hpy)
    exact mul_nonneg (div_nonneg (log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))) (Nat.cast_nonneg p))
      (rho_pos (by linarith)).le

noncomputable def alpha (y u : ℝ) : ℝ :=
  (smoothCount (exp (u * log y)) y : ℝ) / (exp (u * log y) * rho u)

noncomputable def alphaPlus (y v : ℝ) : ℝ :=
  max 1 (sSup (alpha y '' Icc 1 v))

noncomputable def alphaMinus (y v : ℝ) : ℝ :=
  min 1 (sInf (alpha y '' Icc 1 v))

lemma alpha_nonneg {y u : ℝ} (hu : 0 ≤ u) : 0 ≤ alpha y u :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (exp_pos _).le (rho_pos hu).le)

lemma alpha_bddAbove {y v : ℝ} (hv : 1 ≤ v) : BddAbove (alpha y '' Icc 1 v) := by
  refine ⟨(rho v)⁻¹, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  unfold alpha
  have hsc : (smoothCount (exp (u * log y)) y : ℝ) ≤ exp (u * log y) :=
    smoothCount_le_self (exp_pos _).le
  have hru : rho v ≤ rho u := rho_antitone (mem_Ici.mpr (by linarith [hu.1])) (mem_Ici.mpr (by linarith)) hu.2
  have hrv_pos : 0 < rho v := rho_pos (by linarith)
  have hru_pos : 0 < rho u := rho_pos (by linarith [hu.1])
  calc
    (smoothCount (exp (u * log y)) y : ℝ) / (exp (u * log y) * rho u)
      ≤ exp (u * log y) / (exp (u * log y) * rho u) :=
        div_le_div_of_nonneg_right hsc (mul_nonneg (exp_pos _).le hru_pos.le)
    _ = (rho u)⁻¹ := by field_simp [(exp_pos _).ne', hru_pos.ne']
    _ ≤ (rho v)⁻¹ := inv_anti₀ hrv_pos hru

lemma alpha_bddBelow {y v : ℝ} : BddBelow (alpha y '' Icc 1 v) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact alpha_nonneg (by linarith [hu.1])

lemma alphaPlus_ge_one (y v : ℝ) : 1 ≤ alphaPlus y v := le_max_left _ _
lemma alphaMinus_le_one (y v : ℝ) : alphaMinus y v ≤ 1 := min_le_left _ _

lemma alphaMinus_nonneg {y v : ℝ} (hv : 1 ≤ v) : 0 ≤ alphaMinus y v := by
  unfold alphaMinus
  refine le_min zero_le_one (le_csInf ⟨alpha y 1, 1, ⟨le_rfl, hv⟩, rfl⟩ ?_)
  rintro _ ⟨u, hu, rfl⟩
  exact alpha_nonneg (by linarith [hu.1])

lemma alpha_le_alphaPlus {y u v : ℝ} (hv : 1 ≤ v) (hu : u ∈ Icc 1 v) :
    alpha y u ≤ alphaPlus y v :=
  le_trans (le_csSup (alpha_bddAbove hv) ⟨u, hu, rfl⟩) (le_max_right _ _)

lemma alphaMinus_le_alpha {y u v : ℝ} (hv : 1 ≤ v) (hu : u ∈ Icc 1 v) :
    alphaMinus y v ≤ alpha y u :=
  le_trans (min_le_right _ _) (csInf_le alpha_bddBelow ⟨u, hu, rfl⟩)

lemma alphaPlus_mono {y v₁ v₂ : ℝ} (hv₁ : 1 ≤ v₁) (h : v₁ ≤ v₂) :
    alphaPlus y v₁ ≤ alphaPlus y v₂ := by
  unfold alphaPlus
  refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
  exact csSup_le_csSup (alpha_bddAbove (hv₁.trans h)) ⟨alpha y 1, 1, ⟨le_rfl, hv₁⟩, rfl⟩
    (Set.image_mono (Set.Icc_subset_Icc_right h))

lemma alphaMinus_anti {y v₁ v₂ : ℝ} (hv₁ : 1 ≤ v₁) (h : v₁ ≤ v₂) :
    alphaMinus y v₂ ≤ alphaMinus y v₁ := by
  unfold alphaMinus
  refine le_min (min_le_left _ _) (le_trans (min_le_right _ _) ?_)
  exact csInf_le_csInf alpha_bddBelow ⟨alpha y 1, 1, ⟨le_rfl, hv₁⟩, rfl⟩
    (Set.image_mono (Set.Icc_subset_Icc_right h))

lemma alphaPlus_one {y : ℝ} (hy : exp 2 ≤ y) : alphaPlus y 1 = 1 := by
  unfold alphaPlus
  apply max_eq_left
  refine csSup_le (s := alpha y '' Icc 1 1) ?_ ?_
  · exact ⟨alpha y 1, 1, ⟨le_rfl, le_rfl⟩, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu1 : u = 1 := le_antisymm hu.2 hu.1
  subst hu1
  unfold alpha
  have hy_pos : 0 < y := lt_of_lt_of_le (exp_pos 2) hy
  rw [one_mul, exp_log hy_pos, rho_eq_one le_rfl, mul_one]
  exact (div_le_one hy_pos).mpr (smoothCount_le_self hy_pos.le)

lemma alphaMinus_one_ge {y : ℝ} (hy : exp 2 ≤ y) : 1 - 1 / y ≤ alphaMinus y 1 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (exp_pos 2) hy
  unfold alphaMinus
  refine le_min (sub_le_self _ (one_div_nonneg.mpr hy_pos.le)) ?_
  refine le_csInf (s := alpha y '' Icc 1 1) ?_ ?_
  · exact ⟨alpha y 1, 1, ⟨le_rfl, le_rfl⟩, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu1 : u = 1 := le_antisymm hu.2 hu.1
  subst hu1
  unfold alpha
  rw [one_mul, exp_log hy_pos, rho_eq_one le_rfl, mul_one, smoothCount_eq_floor hy_pos.le le_rfl]
  have hfl : y - 1 < (⌊y⌋₊ : ℝ) := Nat.sub_one_lt_floor y
  rw [le_div_iff₀ hy_pos]
  have : (1 - 1 / y) * y = y - 1 := by field_simp [hy_pos.ne']
  linarith

lemma smoothCount_le_alphaPlus {y t v : ℝ} (hy : exp 2 ≤ y) (hv : 1 ≤ v)
    (ht1 : 1 ≤ t) (htv : log t / log y ≤ v) :
    (smoothCount t y : ℝ) ≤ alphaPlus y v * (t * rho (log t / log y)) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (exp_pos 2) hy
  have hlogy_pos : 0 < log y := by
    have := log_le_log (exp_pos 2) hy
    rw [log_exp] at this
    linarith
  have ht_pos : 0 < t := by linarith
  rcases le_or_gt t y with hty | hty
  · have hdiv : log t / log y ≤ 1 := (div_le_one hlogy_pos).mpr (log_le_log ht_pos hty)
    rw [rho_eq_one hdiv, mul_one]
    calc
      (smoothCount t y : ℝ) ≤ t := smoothCount_le_self ht_pos.le
      _ ≤ alphaPlus y v * t := by nlinarith [alphaPlus_ge_one y v]
  · have hdiv1 : 1 ≤ log t / log y := (one_le_div hlogy_pos).mpr (log_le_log hy_pos hty.le)
    have hmem : log t / log y ∈ Icc 1 v := ⟨hdiv1, htv⟩
    have halp := alpha_le_alphaPlus (y := y) hv hmem
    unfold alpha at halp
    have hexp : exp (log t / log y * log y) = t := by
      rw [div_mul_cancel₀ _ hlogy_pos.ne', exp_log ht_pos]
    rw [hexp] at halp
    exact (div_le_iff₀ (mul_pos ht_pos (rho_pos (by linarith)))).mp halp

lemma alphaMinus_le_smoothCount {y t v : ℝ} (hy : exp 2 ≤ y) (hv : 1 ≤ v)
    (ht1 : 1 ≤ t) (htv : log t / log y ≤ v) :
    alphaMinus y v * (t * rho (log t / log y)) - (if t < y then 1 else 0) ≤
      (smoothCount t y : ℝ) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (exp_pos 2) hy
  have hlogy_pos : 0 < log y := by
    have := log_le_log (exp_pos 2) hy
    rw [log_exp] at this
    linarith
  have ht_pos : 0 < t := by linarith
  rcases lt_or_ge t y with hty | hty
  · simp only [hty, ↓reduceIte]
    have hdiv : log t / log y ≤ 1 := (div_le_one hlogy_pos).mpr (log_le_log ht_pos hty.le)
    rw [rho_eq_one hdiv, mul_one, smoothCount_eq_floor ht_pos.le hty.le]
    have hfl : t - 1 < (⌊t⌋₊ : ℝ) := Nat.sub_one_lt_floor t
    have ham := alphaMinus_le_one y v
    nlinarith
  · simp only [not_lt.mpr hty, ↓reduceIte, sub_zero]
    have hdiv1 : 1 ≤ log t / log y := (one_le_div hlogy_pos).mpr (log_le_log hy_pos hty)
    have hmem : log t / log y ∈ Icc 1 v := ⟨hdiv1, htv⟩
    have halp := alphaMinus_le_alpha (y := y) hv hmem
    unfold alpha at halp
    have hexp : exp (log t / log y * log y) = t := by
      rw [div_mul_cancel₀ _ hlogy_pos.ne', exp_log ht_pos]
    rw [hexp] at halp
    exact (le_div_iff₀ (mul_pos ht_pos (rho_pos (by linarith)))).mp halp


end HildebrandBootstrap

namespace HildebrandBootstrap

open Filter Real MeasureTheory Set intervalIntegral Finset
open scoped BigOperators Chebyshev Topology
open DickmanFn HildebrandId AbelSum

lemma upperPrimeSum {x y u v : ℝ} (hy : exp 2 ≤ y) (hv : 1 ≤ v)
    (hu : u ∈ Icc 1 (v + 1 / 2)) (hyx : y ≤ x) (hx_pos : 0 < x) (hlogx : log x = u * log y) :
    ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
    (smoothCount (x / (p : ℝ)) y : ℝ) * log (p : ℝ) ≤
    x * (u * rho u * log y) *
      (W1 u y * alphaPlus y (v + 1 / 2) + (W u y - W1 u y) * alphaPlus y v) := by
  have hy_pos := zero_lt_one.trans_le ((by linarith [Real.add_one_le_exp (2 : ℝ)] : 1 ≤ exp 2).trans hy)
  have hlogy_pos : 0 < log y := by linarith [log_le_log (exp_pos 2) hy, log_exp (2 : ℝ)]
  have hsq_le : √y ≤ y := by
    exact Real.sqrt_le_iff.mpr ⟨hy_pos.le, by nlinarith [Real.add_one_le_exp (2 : ℝ)]⟩
  have hru_pos : 0 < rho u := rho_pos (zero_le_one.trans hu.1)
  have hu1 := hu.1
  have hsub_fin : (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime ⊆ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hsq_le)⟩, hp.2⟩
  rw [← Finset.sum_sdiff hsub_fin]
  have hsmall : ∑ p ∈ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime,
      (smoothCount (x / (p : ℝ)) y : ℝ) * log (p : ℝ) ≤
      x * (u * rho u * log y) * (W1 u y * alphaPlus y (v + 1 / 2)) := by
    have hterm : ∀ p ∈ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime,
        (smoothCount (x / (p : ℝ)) y : ℝ) * log (p : ℝ) ≤
          x * alphaPlus y (v + 1 / 2) *
            ((log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) := by
      intro p hp
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hpy : (p : ℝ) ≤ y :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
          ((Nat.floor_le (sqrt_nonneg y)).trans hsq_le)
      have hxp1 : 1 ≤ x / (p : ℝ) := (one_le_div hp_pos).mpr (hpy.trans hyx)
      have hlog_xp : log (x / (p : ℝ)) / log y = u - log (p : ℝ) / log y := by
        rw [log_div hx_pos.ne' hp_pos.ne', hlogx, sub_div, mul_div_cancel_right₀ u hlogy_pos.ne']
      have hsc := smoothCount_le_alphaPlus hy (by linarith : 1 ≤ v + 1 / 2) hxp1 (by
        rw [hlog_xp]
        have : 0 ≤ log (p : ℝ) / log y := div_nonneg (log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))) hlogy_pos.le
        linarith [hu.2])
      rw [hlog_xp] at hsc
      have hlogp_nn : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      calc
        (smoothCount (x / (p : ℝ)) y : ℝ) * log (p : ℝ)
          ≤ alphaPlus y (v + 1 / 2) * (x / (p : ℝ) * rho (u - log (p : ℝ) / log y)) * log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hsc hlogp_nn
        _ = x * alphaPlus y (v + 1 / 2) * ((log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) := by
            ring
    calc
      _ ≤ ∑ p ∈ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime,
            x * alphaPlus y (v + 1 / 2) * ((log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) :=
          Finset.sum_le_sum hterm
      _ = x * alphaPlus y (v + 1 / 2) *
            ∑ p ∈ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime,
              (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y) := by rw [← Finset.mul_sum]
      _ = x * (u * rho u * log y) * (W1 u y * alphaPlus y (v + 1 / 2)) := by
          unfold W1
          have hd : u * rho u * log y ≠ 0 := by positivity
          field_simp [hd]
  have hlarge : ∑ p ∈ ((Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime \ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime),
      (smoothCount (x / (p : ℝ)) y : ℝ) * log (p : ℝ) ≤
      x * (u * rho u * log y) * ((W u y - W1 u y) * alphaPlus y v) := by
    have hterm : ∀ p ∈ ((Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime \ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime),
        (smoothCount (x / (p : ℝ)) y : ℝ) * log (p : ℝ) ≤
          x * alphaPlus y v *
            ((log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1).1
      have hpr : p.Prime := (Finset.mem_filter.mp hp.1).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hpy : (p : ℝ) ≤ y :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1).2)
          (Nat.floor_le hy_pos.le)
      have hpgt_sq : √y < (p : ℝ) := by
        by_contra! hle
        apply hp.2
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hp2, Nat.le_floor hle⟩, hpr⟩
      have hxp1 : 1 ≤ x / (p : ℝ) := (one_le_div hp_pos).mpr (hpy.trans hyx)
      have hlog_xp : log (x / (p : ℝ)) / log y = u - log (p : ℝ) / log y := by
        rw [log_div hx_pos.ne' hp_pos.ne', hlogx, sub_div, mul_div_cancel_right₀ u hlogy_pos.ne']
      have hdiv_ge : 1 / 2 ≤ log (p : ℝ) / log y := by
        have h1 : log (√y) ≤ log (p : ℝ) := log_le_log (sqrt_pos.mpr hy_pos) hpgt_sq.le
        rw [log_sqrt hy_pos.le] at h1
        exact (le_div_iff₀ hlogy_pos).mpr (by linarith)
      have hsc := smoothCount_le_alphaPlus hy hv hxp1 (by rw [hlog_xp]; linarith [hu.2])
      rw [hlog_xp] at hsc
      have hlogp_nn : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      calc
        (smoothCount (x / (p : ℝ)) y : ℝ) * log (p : ℝ)
          ≤ alphaPlus y v * (x / (p : ℝ) * rho (u - log (p : ℝ) / log y)) * log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hsc hlogp_nn
        _ = x * alphaPlus y v * ((log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) := by
            ring
    have hdiff_sum : (∑ p ∈ ((Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime \ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime),
        (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) =
        (u * rho u * log y) * (W u y - W1 u y) := by
      have hadd := Finset.sum_sdiff hsub_fin (f := fun p : ℕ =>
        (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y))
      unfold W W1
      have hd : u * rho u * log y ≠ 0 := by positivity
      have hW1 : (u * rho u * log y) * ((1 / (u * rho u * log y)) *
          ∑ p ∈ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime,
            (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) =
          ∑ p ∈ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime,
            (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y) := by field_simp [hd]
      have hW : (u * rho u * log y) * ((1 / (u * rho u * log y)) *
          ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
            (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) =
          ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
            (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y) := by field_simp [hd]
      linarith [mul_sub (u * rho u * log y)
        ((1 / (u * rho u * log y)) * ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
            (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y))
        ((1 / (u * rho u * log y)) * ∑ p ∈ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime,
            (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y))]
    calc
      _ ≤ ∑ p ∈ ((Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime \ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime),
            x * alphaPlus y v * ((log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) :=
          Finset.sum_le_sum hterm
      _ = x * alphaPlus y v *
            ∑ p ∈ ((Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime \ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime),
              (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y) := by rw [← Finset.mul_sum]
      _ = x * (u * rho u * log y) * ((W u y - W1 u y) * alphaPlus y v) := by
          rw [hdiff_sum]; ring
  linarith

lemma upperPrimePowers {x y u v C_pp : ℝ}
    (hCpp : ∀ N M : ℕ,
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
        ∑ m ∈ Finset.Icc 2 M,
          log (p : ℝ) / (p : ℝ) ^ m * exp ((m : ℝ) * log (p : ℝ) / 4) ≤ C_pp)
    (hy : exp 2 ≤ y) (hv : 1 ≤ v) (hu : u ∈ Icc 1 (v + 1 / 2))
    (hyx : y ≤ x) (hx_pos : 0 < x) (hlogx : log x = u * log y)
    (hfrac_u : rhoRatio u ≤ log y / 4) :
    ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
    ∑ m ∈ Finset.Icc 2 (Nat.log p ⌊x⌋₊),
      (smoothCount (x / (p : ℝ) ^ m) y : ℝ) * log (p : ℝ) ≤
    x * (u * rho u * log y) * ((C_pp / (u * log y)) * alphaPlus y (v + 1 / 2)) := by
  have hlogy_pos : 0 < log y := by linarith [log_le_log (exp_pos 2) hy, log_exp (2 : ℝ)]
  have hru_pos : 0 < rho u := rho_pos (zero_le_one.trans hu.1)
  have hu1 := hu.1
  have hterm : ∀ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
      ∑ m ∈ Finset.Icc 2 (Nat.log p ⌊x⌋₊),
        (smoothCount (x / (p : ℝ) ^ m) y : ℝ) * log (p : ℝ) ≤
      x * rho u * alphaPlus y (v + 1 / 2) *
        ∑ m ∈ Finset.Icc 2 ⌊x⌋₊,
          log (p : ℝ) / (p : ℝ) ^ m * exp ((m : ℝ) * log (p : ℝ) / 4) := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlogp_nn : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hlog_le : Nat.log p ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.log_le_self p ⌊x⌋₊
    have hAp_nn := zero_le_one.trans (alphaPlus_ge_one y (v + 1 / 2))
    rw [Finset.mul_sum]
    have hsub_m : Finset.Icc 2 (Nat.log p ⌊x⌋₊) ⊆ Finset.Icc 2 ⌊x⌋₊ :=
      Finset.Icc_subset_Icc_right hlog_le
    refine le_trans (Finset.sum_le_sum (fun m hm => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_m (fun m _ _ => by positivity))
    have hm_le : p ^ m ≤ ⌊x⌋₊ := Nat.pow_le_of_le_log (by
      have : (1 : ℝ) ≤ x := le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hyx
      have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using this)
      omega) (Finset.mem_Icc.mp hm).2
    have hpm_le : (p : ℝ) ^ m ≤ x :=
      le_trans (by exact_mod_cast hm_le) (Nat.floor_le hx_pos.le)
    have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp_pos m
    have hxpm1 : 1 ≤ x / (p : ℝ) ^ m := (one_le_div hpm_pos).mpr hpm_le
    have hlog_xpm : log (x / (p : ℝ) ^ m) / log y = u - (m : ℝ) * log (p : ℝ) / log y := by
      rw [log_div hx_pos.ne' hpm_pos.ne', hlogx, Real.log_pow, sub_div, mul_div_cancel_right₀ u hlogy_pos.ne']
    have hsc := smoothCount_le_alphaPlus hy (by linarith : 1 ≤ v + 1 / 2) hxpm1 (by
      rw [hlog_xpm]
      have : 0 ≤ (m : ℝ) * log (p : ℝ) / log y := by positivity
      linarith [hu.2])
    rw [hlog_xpm] at hsc
    have hrho_bd := rho_le_rho_mul_exp hu1 (by
      have : 0 ≤ (m : ℝ) * log (p : ℝ) / log y := by positivity
      linarith : u - (m : ℝ) * log (p : ℝ) / log y ≤ u)
    rw [show u - (u - (m : ℝ) * log (p : ℝ) / log y) = (m : ℝ) * log (p : ℝ) / log y by ring] at hrho_bd
    have hexp_bd : exp ((m : ℝ) * log (p : ℝ) / log y * rhoRatio u) ≤ exp ((m : ℝ) * log (p : ℝ) / 4) := by
      apply exp_le_exp.mpr
      rw [div_mul_eq_mul_div, div_le_iff₀ hlogy_pos]
      have hmn : 0 ≤ (m : ℝ) * log (p : ℝ) := by positivity
      nlinarith
    have hrho_bd2 : rho (u - (m : ℝ) * log (p : ℝ) / log y) ≤
        rho u * exp ((m : ℝ) * log (p : ℝ) / 4) :=
      hrho_bd.trans (mul_le_mul_of_nonneg_left hexp_bd hru_pos.le)
    calc
      (smoothCount (x / (p : ℝ) ^ m) y : ℝ) * log (p : ℝ)
        ≤ alphaPlus y (v + 1 / 2) * (x / (p : ℝ) ^ m * rho (u - (m : ℝ) * log (p : ℝ) / log y)) * log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hsc hlogp_nn
      _ ≤ alphaPlus y (v + 1 / 2) * (x / (p : ℝ) ^ m * (rho u * exp ((m : ℝ) * log (p : ℝ) / 4))) * log (p : ℝ) := by
          gcongr
      _ = x * rho u * alphaPlus y (v + 1 / 2) * (log (p : ℝ) / (p : ℝ) ^ m * exp ((m : ℝ) * log (p : ℝ) / 4)) := by
          ring
  calc
    _ ≤ ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
          x * rho u * alphaPlus y (v + 1 / 2) *
            ∑ m ∈ Finset.Icc 2 ⌊x⌋₊,
              log (p : ℝ) / (p : ℝ) ^ m * exp ((m : ℝ) * log (p : ℝ) / 4) :=
        Finset.sum_le_sum hterm
    _ = x * rho u * alphaPlus y (v + 1 / 2) *
          ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
            ∑ m ∈ Finset.Icc 2 ⌊x⌋₊,
              log (p : ℝ) / (p : ℝ) ^ m * exp ((m : ℝ) * log (p : ℝ) / 4) := by rw [← Finset.mul_sum]
    _ ≤ x * rho u * alphaPlus y (v + 1 / 2) * C_pp :=
        mul_le_mul_of_nonneg_left (hCpp ⌊y⌋₊ ⌊x⌋₊) (by
          have : 0 ≤ alphaPlus y (v + 1 / 2) := by linarith [alphaPlus_ge_one y (v + 1 / 2)]
          positivity)
    _ = x * (u * rho u * log y) * ((C_pp / (u * log y)) * alphaPlus y (v + 1 / 2)) := by
        field_simp [show u ≠ 0 by linarith, hlogy_pos.ne']

lemma upperIntegral {x y u v : ℝ} (hy : exp 2 ≤ y) (hv : 1 ≤ v)
    (hu : u ∈ Icc 1 (v + 1 / 2)) (hyx : y ≤ x) (hx_pos : 0 < x) (hlogx : log x = u * log y)
    (hfrac_u : rhoRatio u ≤ log y / 4) :
    ∫ t in (1 : ℝ)..x, (smoothCount t y : ℝ) / t ≤
    x * (u * rho u * log y) * ((2 / (u * log y)) * alphaPlus y (v + 1 / 2)) := by
  have hlogy_pos : 0 < log y := by linarith [log_le_log (exp_pos 2) hy, log_exp (2 : ℝ)]
  have hru_pos : 0 < rho u := rho_pos (zero_le_one.trans hu.1)
  have hu1 := hu.1
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hyx
  have hint_sc : IntervalIntegrable (fun t : ℝ => (smoothCount t y : ℝ) / t) volume 1 x := by
    have hcongr : ∀ t ∈ Set.uIoc 1 x,
        (smoothCount t y : ℝ) / t =
          ∑ n ∈ smoothSet x y, (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t := by
      intro t ht
      rw [Set.uIoc_of_le hx1] at ht
      rw [smoothCount_eq_sum_ite ht.2 (by linarith [ht.1]), Finset.sum_div]
    have hsum_int : IntervalIntegrable
        (∑ n ∈ smoothSet x y, fun t : ℝ => (if (n : ℝ) ≤ t then (1 : ℝ) else 0) / t) volume 1 x := by
      apply IntervalIntegrable.sum
      intro n hn
      rw [mem_smoothSet] at hn
      have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.1.2) (Nat.floor_le hx_pos.le)
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.1
      have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 x :=
        (continuousOn_id.inv₀ (fun t ht => by dsimp; linarith [ht.1])).intervalIntegrable_of_Icc hx1
      have h1 := intervalIntegrable_ite_mul h1n hnx hinv
      exact h1.congr (fun t _ => by split_ifs <;> simp [one_div])
    exact (hsum_int.congr (fun t _ => Finset.sum_apply t _ _)).congr (fun t ht => (hcongr t ht).symm)
  have hsqrt_int : IntervalIntegrable (fun t : ℝ => (alphaPlus y (v + 1 / 2) * rho u) * √(x / t)) volume 1 x := by
    refine IntervalIntegrable.const_mul ?_ _
    refine ContinuousOn.intervalIntegrable_of_Icc hx1 ?_
    exact continuous_sqrt.comp_continuousOn (continuousOn_const.div continuousOn_id (fun t ht => by dsimp; linarith [ht.1]))
  have hmono : ∫ t in (1 : ℝ)..x, (smoothCount t y : ℝ) / t ≤
      ∫ t in (1 : ℝ)..x, (alphaPlus y (v + 1 / 2) * rho u) * √(x / t) := by
    apply intervalIntegral.integral_mono_on hx1 hint_sc hsqrt_int
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have htv : log t / log y ≤ v + 1 / 2 := by
      have : log t ≤ u * log y := by rw [← hlogx]; exact log_le_log ht0 ht.2
      have : log t / log y ≤ u := (div_le_iff₀ hlogy_pos).mpr this
      linarith [hu.2]
    have hsc := smoothCount_le_alphaPlus hy (by linarith : 1 ≤ v + 1 / 2) ht.1 htv
    have hdiv_le : (smoothCount t y : ℝ) / t ≤ alphaPlus y (v + 1 / 2) * rho (log t / log y) := by
      rw [div_le_iff₀ ht0]; linarith
    have hrho_bd := rho_le_rho_mul_exp hu1 (by
      have : log t ≤ u * log y := by rw [← hlogx]; exact log_le_log ht0 ht.2
      exact (div_le_iff₀ hlogy_pos).mpr this : log t / log y ≤ u)
    have hexp_le : exp ((u - log t / log y) * rhoRatio u) ≤ √(x / t) := by
      have h1 : (u - log t / log y) * rhoRatio u ≤ log (x / t) / 2 := by
        have hsub_eq : u - log t / log y = log (x / t) / log y := by
          rw [log_div hx_pos.ne' ht0.ne', hlogx, sub_div, mul_div_cancel_right₀ u hlogy_pos.ne']
        rw [hsub_eq, div_mul_eq_mul_div, div_le_iff₀ hlogy_pos]
        have hlog_nn : 0 ≤ log (x / t) := log_nonneg ((one_le_div ht0).mpr ht.2)
        nlinarith
      calc
        exp ((u - log t / log y) * rhoRatio u) ≤ exp (log (x / t) / 2) := exp_le_exp.mpr h1
        _ = √(x / t) := by
            rw [← log_sqrt (div_nonneg hx_pos.le ht0.le), exp_log (sqrt_pos.mpr (div_pos hx_pos ht0))]
    have hAp_nn : 0 ≤ alphaPlus y (v + 1 / 2) := by linarith [alphaPlus_ge_one y (v + 1 / 2)]
    calc
      (smoothCount t y : ℝ) / t ≤ alphaPlus y (v + 1 / 2) * rho (log t / log y) := hdiv_le
      _ ≤ alphaPlus y (v + 1 / 2) * (rho u * √(x / t)) :=
          mul_le_mul_of_nonneg_left (hrho_bd.trans (mul_le_mul_of_nonneg_left hexp_le hru_pos.le)) hAp_nn
      _ = (alphaPlus y (v + 1 / 2) * rho u) * √(x / t) := by ring
  calc
    ∫ t in (1 : ℝ)..x, (smoothCount t y : ℝ) / t
      ≤ (alphaPlus y (v + 1 / 2) * rho u) * ∫ t in (1 : ℝ)..x, √(x / t) := by
        rw [← intervalIntegral.integral_const_mul]; exact hmono
    _ ≤ (alphaPlus y (v + 1 / 2) * rho u) * (2 * x) :=
        mul_le_mul_of_nonneg_left (integral_sqrt_div_le hx1) (by
          have : 0 ≤ alphaPlus y (v + 1 / 2) := by linarith [alphaPlus_ge_one y (v + 1 / 2)]
          positivity)
    _ = x * (u * rho u * log y) * ((2 / (u * log y)) * alphaPlus y (v + 1 / 2)) := by
        field_simp [show u ≠ 0 by linarith, hlogy_pos.ne']

lemma alphaPlus_step {C₀ C_pp y v : ℝ}
    (hC₀ : 1 ≤ C₀) (hCpp_pos : 0 < C_pp)
    (hCpp : ∀ N M : ℕ,
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
        ∑ m ∈ Finset.Icc 2 M,
          log (p : ℝ) / (p : ℝ) ^ m * exp ((m : ℝ) * log (p : ℝ) / 4) ≤ C_pp)
    (hθ : ∀ t : ℝ, 2 ≤ t → |θ t - t| ≤ C₀ * t / (log t) ^ 2)
    (hy : exp 2 ≤ y) (hv : 1 ≤ v)
    (hfrac : rhoRatio (v + 1 / 2) ≤ log y / 4)
    (hbar_le : (10 * C₀ + C_pp + 2) * (√(log (v + 1 / 2 + 2)) / (√v * log y) + 1 / (log y) ^ 2) ≤ 1 / 4) :
    alphaPlus y (v + 1 / 2) ≤
      (1 + 4 * ((10 * C₀ + C_pp + 2) *
        (√(log (v + 1 / 2 + 2)) / (√v * log y) + 1 / (log y) ^ 2))) * alphaPlus y v := by
  set barEta := (10 * C₀ + C_pp + 2) * (√(log (v + 1 / 2 + 2)) / (√v * log y) + 1 / (log y) ^ 2)
  have hy_pos : 0 < y := lt_of_lt_of_le (exp_pos 2) hy
  have hlogy_ge2 : 2 ≤ log y := by
    simpa only [log_exp] using log_le_log (exp_pos 2) hy
  have hlogy_pos : 0 < log y := by linarith
  have hsq_le : √y ≤ y := by
    have h1 : 1 ≤ y := le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hy
    exact Real.sqrt_le_iff.mpr ⟨hy_pos.le, by nlinarith⟩
  have hstep_all : ∀ u ∈ Icc 1 (v + 1 / 2),
      alpha y u ≤ (3 / 4 : ℝ) * alphaPlus y (v + 1 / 2) + (1 / 4 + barEta) * alphaPlus y v := by
    intro u hu
    have hAp_mono : alphaPlus y v ≤ alphaPlus y (v + 1 / 2) := alphaPlus_mono hv (by linarith)
    have hAp_ge1 : 1 ≤ alphaPlus y v := alphaPlus_ge_one y v
    have hbar_nn : 0 ≤ barEta := by
      dsimp [barEta]
      have h1 : 0 ≤ log (v + 1 / 2 + 2) := log_nonneg (by linarith)
      positivity
    rcases le_or_gt u v with huv | huv
    · have h1 := alpha_le_alphaPlus (y := y) hv ⟨hu.1, huv⟩
      nlinarith only [h1, hAp_mono, mul_nonneg hbar_nn (zero_le_one.trans hAp_ge1)]
    · -- Main case: u ∈ (v, v + 1/2]
      have hu1 : 1 ≤ u := hu.1
      have hfrac_u : rhoRatio u ≤ log y / 4 :=
        (strictMonoOn_rhoRatio.monotoneOn (mem_Ici.mpr hu1) (mem_Ici.mpr (by linarith)) hu.2).trans hfrac
      set x := exp (u * log y)
      have hx_pos : 0 < x := exp_pos _
      have hyx : y ≤ x := by
        rw [← exp_log hy_pos]
        exact exp_le_exp.mpr (by nlinarith)
      have hlogx : log x = u * log y := log_exp _
      have hru_pos : 0 < rho u := rho_pos (by linarith)
      have hden_pos : 0 < x * (u * rho u * log y) := by positivity
      have hid := hildebrand_split (le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hy) hyx
      -- Bound S1 (m = 1 sum)
      have hS1 := upperPrimeSum hy hv hu hyx hx_pos hlogx
      -- Bound E1 (prime powers m ≥ 2)
      have hE1 := upperPrimePowers hCpp hy hv hu hyx hx_pos hlogx hfrac_u
      -- Bound E2 (integral term)
      have hE2 := upperIntegral hy hv hu hyx hx_pos hlogx hfrac_u
      -- Combine S1 + E1 + E2 and divide by x * u * rho u * log y
      have hcomb : alpha y u ≤
          (W1 u y + (C_pp + 2) / (u * log y)) * alphaPlus y (v + 1 / 2) +
            (W u y - W1 u y) * alphaPlus y v := by
        have htot : (smoothCount x y : ℝ) * (u * log y) ≤
            x * (u * rho u * log y) *
              ((W1 u y + (C_pp + 2) / (u * log y)) * alphaPlus y (v + 1 / 2) +
                (W u y - W1 u y) * alphaPlus y v) := by
          have hcount_log := hid
          rw [hlogx] at hcount_log
          rw [hcount_log]
          exact (add_le_add (add_le_add hS1 hE1) hE2).trans_eq (by ring)
        unfold alpha
        rw [div_le_iff₀ (mul_pos hx_pos hru_pos)]
        have hmul : (smoothCount x y : ℝ) * (u * log y) ≤
            ((W1 u y + (C_pp + 2) / (u * log y)) * alphaPlus y (v + 1 / 2) +
              (W u y - W1 u y) * alphaPlus y v) * (x * rho u) * (u * log y) := by
          linarith only [htot]
        exact le_of_mul_le_mul_right hmul (mul_pos (by linarith) hlogy_pos)
      -- Now compare eta0(C₀, u, y) + (C_pp + 2)/(u * log y) ≤ barEta
      have hlog_v : 1 ≤ log (v + 1 / 2 + 2) := by
        have h1 : exp 1 ≤ v + 1 / 2 + 2 := by linarith [Real.exp_one_lt_d9]
        have h2 := log_le_log (exp_pos 1) h1
        rwa [log_exp] at h2
      have hsq_logv : 1 ≤ √(log (v + 1 / 2 + 2)) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlog_v
      have hinv_u_le : 1 / (u * log y) ≤ √(log (v + 1 / 2 + 2)) / (√v * log y) := by
        have h1 : √v ≤ u := by
          have : √v ≤ v := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
          linarith
        have h2 : 1 / (u * log y) ≤ 1 / (√v * log y) :=
          one_div_le_one_div_of_le (mul_pos (sqrt_pos.mpr (by linarith)) hlogy_pos)
            (mul_le_mul_of_nonneg_right h1 hlogy_pos.le)
        calc
          1 / (u * log y) ≤ 1 / (√v * log y) := h2
          _ ≤ √(log (v + 1 / 2 + 2)) / (√v * log y) :=
              div_le_div_of_nonneg_right hsq_logv (mul_nonneg (sqrt_nonneg v) hlogy_pos.le)
      have heta_le : eta0 C₀ u y + (C_pp + 2) / (u * log y) ≤ barEta := by
        have hlog_mono : √(log (u + 2)) ≤ √(log (v + 1 / 2 + 2)) :=
          Real.sqrt_le_sqrt (log_le_log (by linarith) (by linarith [hu.2]))
        have hsq_mono : √v ≤ √u := Real.sqrt_le_sqrt huv.le
        have hfrac_le : √(log (u + 2)) / (√u * log y) ≤ √(log (v + 1 / 2 + 2)) / (√v * log y) := by
          calc
            √(log (u + 2)) / (√u * log y) ≤ √(log (v + 1 / 2 + 2)) / (√u * log y) :=
              div_le_div_of_nonneg_right hlog_mono (mul_nonneg (sqrt_nonneg u) hlogy_pos.le)
            _ ≤ √(log (v + 1 / 2 + 2)) / (√v * log y) :=
              div_le_div_of_nonneg_left (sqrt_nonneg _)
                (mul_pos (sqrt_pos.mpr (by linarith)) hlogy_pos)
                (mul_le_mul_of_nonneg_right hsq_mono hlogy_pos.le)
        have he0 : eta0 C₀ u y ≤ 10 * C₀ * (√(log (v + 1 / 2 + 2)) / (√v * log y) + 1 / (log y) ^ 2) := by
          unfold eta0
          have : 0 ≤ 10 * C₀ := by linarith
          exact mul_le_mul_of_nonneg_left (add_le_add_left hfrac_le _) this
        have hcp : (C_pp + 2) / (u * log y) ≤
            (C_pp + 2) * (√(log (v + 1 / 2 + 2)) / (√v * log y) + 1 / (log y) ^ 2) := by
          have h1 : (C_pp + 2) / (u * log y) = (C_pp + 2) * (1 / (u * log y)) := by ring
          rw [h1]
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          have : 0 ≤ 1 / (log y) ^ 2 := by positivity
          linarith
        dsimp [barEta]
        linarith
      have hW_bd := (abs_le.mp (abs_W_sub_one_le hC₀ hθ hy hu1 hfrac_u)).2
      have hW1_bd := W1_le_half_add_eta0 hC₀ hθ hy hu1 hfrac_u
      have hr_le : W1 u y + (C_pp + 2) / (u * log y) ≤ 3 / 4 := by linarith
      -- Combine using r ≤ 3/4 and alphaPlus(v) ≤ alphaPlus(v + 1/2)
      set r := W1 u y + (C_pp + 2) / (u * log y)
      have h1 : r * alphaPlus y (v + 1 / 2) + (W u y - W1 u y) * alphaPlus y v ≤
          r * alphaPlus y (v + 1 / 2) + (1 - r + barEta) * alphaPlus y v := by
        have hW2 : W u y - W1 u y ≤ 1 - r + barEta := by
          dsimp [r]
          linarith
        exact add_le_add_right (mul_le_mul_of_nonneg_right hW2 (zero_le_one.trans hAp_ge1)) _
      have h2 : r * alphaPlus y (v + 1 / 2) + (1 - r + barEta) * alphaPlus y v ≤
          (3 / 4 : ℝ) * alphaPlus y (v + 1 / 2) + (1 / 4 + barEta) * alphaPlus y v := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hr_le) (sub_nonneg.mpr hAp_mono)]
      exact hcomb.trans (h1.trans h2)
  have hsup : alphaPlus y (v + 1 / 2) ≤
      (3 / 4 : ℝ) * alphaPlus y (v + 1 / 2) + (1 / 4 + barEta) * alphaPlus y v := by
    change max 1 (sSup (alpha y '' Icc 1 (v + 1 / 2))) ≤ _
    apply max_le
    · have h1 : 1 ≤ alphaPlus y v := alphaPlus_ge_one y v
      have h2 : alphaPlus y v ≤ alphaPlus y (v + 1 / 2) := alphaPlus_mono hv (by linarith)
      have hbar_nn : 0 ≤ barEta := by
        dsimp [barEta]
        have : 0 ≤ log (v + 1 / 2 + 2) := log_nonneg (by linarith)
        positivity
      nlinarith only [h1, h2, mul_nonneg hbar_nn (zero_le_one.trans h1)]
    · refine csSup_le (s := alpha y '' Icc 1 (v + 1 / 2)) ?_ ?_
      · exact ⟨alpha y 1, 1, ⟨le_rfl, by linarith⟩, rfl⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact hstep_all u hu
  linarith only [hsup]


end HildebrandBootstrap

namespace HildebrandBootstrap

open Filter Real MeasureTheory Set intervalIntegral Finset
open scoped BigOperators Chebyshev Topology
open DickmanFn HildebrandId AbelSum

lemma lowerPrimePenalty {x y u : ℝ} {k : ℕ} (hy : exp 2 ≤ y)
    (hu : u ∈ Icc 1 (1 + (k : ℝ) / 2 + 1 / 2))
    (huv : 1 + (k : ℝ) / 2 < u) (hyx : y ≤ x) (hx_pos : 0 < x)
    (hlogx : log x = u * log y) :
    ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
    (if x / (p : ℝ) < y then (1 : ℝ) else 0) * log (p : ℝ) ≤
    x * (u * rho u * log y) * (if k < 2 then (7 : ℝ) / log y else 0) := by
  have hy_pos : 0 < y := (exp_pos 2).trans_le hy
  have hlogy_pos : 0 < log y := by linarith [log_le_log (exp_pos 2) hy, log_exp (2 : ℝ)]
  have hru_pos : 0 < rho u := rho_pos (zero_le_one.trans hu.1)
  have hu1 := hu.1
  have hx_exp : exp (u * log y) = x := by rw [← hlogx, exp_log hx_pos]
  by_cases hk2 : k < 2
  · simp only [hk2, ↓reduceIte]
    have hle_theta : ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
        (if x / (p : ℝ) < y then (1 : ℝ) else 0) * log (p : ℝ) ≤ θ y := by
      rw [theta_eq_sum_ite hy_pos.le le_rfl]
      apply Finset.sum_le_sum
      intro p hp
      have hpy : (p : ℝ) ≤ y :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
          (Nat.floor_le hy_pos.le)
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hlogp_nn : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      simp only [hpy, ↓reduceIte]
      split_ifs <;> linarith
    have htheta_le : θ y ≤ 2 * y := by
      have h1 := Chebyshev.theta_le_log4_mul_x hy_pos.le
      have hlog4 : log 4 ≤ 2 := by
        have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [h4, Real.log_pow]
        have : log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
        push_cast; linarith
      nlinarith
    have hu_le2 : u ≤ 2 := by
      have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
      linarith [hu.2]
    have hrho_ge : (2 / 7 : ℝ) ≤ rho u := by
      have h1 := rho_antitone (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2)) hu_le2
      rw [rho_on_Icc_one_two (by norm_num) le_rfl] at h1
      have hlog2 : log 2 < 5 / 7 := lt_trans Real.log_two_lt_d9 (by norm_num)
      linarith
    have hrhs_ge : 2 * y ≤ x * (u * rho u * log y) * (7 / log y) := by
      have heq : x * (u * rho u * log y) * (7 / log y) = 7 * x * u * rho u := by
        field_simp [hlogy_pos.ne']
      rw [heq]
      have h1 : 2 * x ≤ 7 * x * rho u := by nlinarith
      have h2 : 7 * x * rho u ≤ 7 * x * u * rho u := by nlinarith
      linarith
    linarith
  · simp only [hk2, ↓reduceIte, mul_zero]
    have hu_gt2 : 2 < u := by
      have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      linarith
    have hzero : ∀ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
        (if x / (p : ℝ) < y then (1 : ℝ) else 0) * log (p : ℝ) = 0 := by
      intro p hp
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hpy : (p : ℝ) ≤ y :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
          (Nat.floor_le hy_pos.le)
      have hge : y ≤ x / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        have hy2 : y * y ≤ x := by
          rw [← hx_exp, ← exp_log hy_pos, ← exp_add, log_exp]
          exact exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hu_gt2.le) hlogy_pos.le])
        nlinarith
      simp [not_lt.mpr hge]
    rw [Finset.sum_eq_zero hzero]

lemma lowerPrimeSum {x y u v : ℝ} {k : ℕ} (hy : exp 2 ≤ y)
    (hv : 1 ≤ v) (hu : u ∈ Icc 1 (v + 1 / 2)) (hyx : y ≤ x) (hx_pos : 0 < x)
    (hlogx : log x = u * log y)
    (hpen : ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
      (if x / (p : ℝ) < y then (1 : ℝ) else 0) * log (p : ℝ) ≤
      x * (u * rho u * log y) * (if k < 2 then (7 : ℝ) / log y else 0)) :
    x * (u * rho u * log y) *
    (W1 u y * alphaMinus y (v + 1 / 2) + (W u y - W1 u y) * alphaMinus y v -
      (if k < 2 then (7 : ℝ) / log y else 0)) ≤
    ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
      (smoothCount (x / (p : ℝ)) y : ℝ) * log (p : ℝ) := by
  have hy_pos : 0 < y := (exp_pos 2).trans_le hy
  have hlogy_pos : 0 < log y := by linarith [log_le_log (exp_pos 2) hy, log_exp (2 : ℝ)]
  have hsq_le : √y ≤ y := by
    exact Real.sqrt_le_iff.mpr ⟨hy_pos.le, by nlinarith [Real.add_one_le_exp (2 : ℝ)]⟩
  have hru_pos : 0 < rho u := rho_pos (zero_le_one.trans hu.1)
  have hu1 := hu.1
  have hsub_fin : (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime ⊆ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hsq_le)⟩, hp.2⟩
  rw [← Finset.sum_sdiff hsub_fin]
  have hpen_sum := hpen
  have hsmall : x * (u * rho u * log y) * (W1 u y * alphaMinus y (v + 1 / 2)) -
      ∑ p ∈ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime,
        (if x / (p : ℝ) < y then (1 : ℝ) else 0) * log (p : ℝ) ≤
      ∑ p ∈ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime,
        (smoothCount (x / (p : ℝ)) y : ℝ) * log (p : ℝ) := by
    have hterm : ∀ p ∈ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime,
        x * alphaMinus y (v + 1 / 2) *
          ((log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) -
          (if x / (p : ℝ) < y then (1 : ℝ) else 0) * log (p : ℝ) ≤
        (smoothCount (x / (p : ℝ)) y : ℝ) * log (p : ℝ) := by
      intro p hp
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hpy : (p : ℝ) ≤ y :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
          ((Nat.floor_le (sqrt_nonneg y)).trans hsq_le)
      have hxp1 : 1 ≤ x / (p : ℝ) := (one_le_div hp_pos).mpr (hpy.trans hyx)
      have hlog_xp : log (x / (p : ℝ)) / log y = u - log (p : ℝ) / log y := by
        rw [log_div hx_pos.ne' hp_pos.ne', hlogx, sub_div, mul_div_cancel_right₀ u hlogy_pos.ne']
      have hsc := alphaMinus_le_smoothCount hy (by linarith : 1 ≤ v + 1 / 2) hxp1 (by
        rw [hlog_xp]
        have : 0 ≤ log (p : ℝ) / log y := div_nonneg (log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))) hlogy_pos.le
        linarith [hu.2])
      rw [hlog_xp] at hsc
      have hlogp_nn : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      have hmul := mul_le_mul_of_nonneg_right hsc hlogp_nn
      linarith [show (alphaMinus y (v + 1 / 2) * (x / (p : ℝ) * rho (u - log (p : ℝ) / log y)) -
          if x / (p : ℝ) < y then 1 else 0) * log (p : ℝ) =
          x * alphaMinus y (v + 1 / 2) * ((log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) -
          (if x / (p : ℝ) < y then 1 else 0) * log (p : ℝ) by ring]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have heq : x * alphaMinus y (v + 1 / 2) *
        ∑ p ∈ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime,
          (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y) =
        x * (u * rho u * log y) * (W1 u y * alphaMinus y (v + 1 / 2)) := by
      unfold W1
      have hd : u * rho u * log y ≠ 0 := by positivity
      field_simp [hd]
    linarith
  have hlarge : x * (u * rho u * log y) * ((W u y - W1 u y) * alphaMinus y v) -
      ∑ p ∈ ((Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime \ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime),
        (if x / (p : ℝ) < y then (1 : ℝ) else 0) * log (p : ℝ) ≤
      ∑ p ∈ ((Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime \ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime),
        (smoothCount (x / (p : ℝ)) y : ℝ) * log (p : ℝ) := by
    have hterm : ∀ p ∈ ((Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime \ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime),
        x * alphaMinus y v *
          ((log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) -
          (if x / (p : ℝ) < y then (1 : ℝ) else 0) * log (p : ℝ) ≤
        (smoothCount (x / (p : ℝ)) y : ℝ) * log (p : ℝ) := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1).1
      have hpr : p.Prime := (Finset.mem_filter.mp hp.1).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hpy : (p : ℝ) ≤ y :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1).2)
          (Nat.floor_le hy_pos.le)
      have hpgt_sq : √y < (p : ℝ) := by
        by_contra! hle
        apply hp.2
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hp2, Nat.le_floor hle⟩, hpr⟩
      have hxp1 : 1 ≤ x / (p : ℝ) := (one_le_div hp_pos).mpr (hpy.trans hyx)
      have hlog_xp : log (x / (p : ℝ)) / log y = u - log (p : ℝ) / log y := by
        rw [log_div hx_pos.ne' hp_pos.ne', hlogx, sub_div, mul_div_cancel_right₀ u hlogy_pos.ne']
      have hdiv_ge : 1 / 2 ≤ log (p : ℝ) / log y := by
        have h1 : log (√y) ≤ log (p : ℝ) := log_le_log (sqrt_pos.mpr hy_pos) hpgt_sq.le
        rw [log_sqrt hy_pos.le] at h1
        exact (le_div_iff₀ hlogy_pos).mpr (by linarith)
      have hsc := alphaMinus_le_smoothCount hy hv hxp1 (by rw [hlog_xp]; linarith [hu.2])
      rw [hlog_xp] at hsc
      have hlogp_nn : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      have hmul := mul_le_mul_of_nonneg_right hsc hlogp_nn
      linarith [show (alphaMinus y v * (x / (p : ℝ) * rho (u - log (p : ℝ) / log y)) -
          if x / (p : ℝ) < y then 1 else 0) * log (p : ℝ) =
          x * alphaMinus y v * ((log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) -
          (if x / (p : ℝ) < y then 1 else 0) * log (p : ℝ) by ring]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hdiff_sum : (∑ p ∈ ((Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime \ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime),
        (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) =
        (u * rho u * log y) * (W u y - W1 u y) := by
      have hadd := Finset.sum_sdiff hsub_fin (f := fun p : ℕ =>
        (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y))
      unfold W W1
      have hd : u * rho u * log y ≠ 0 := by positivity
      have hW1 : (u * rho u * log y) * ((1 / (u * rho u * log y)) *
          ∑ p ∈ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime,
            (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) =
          ∑ p ∈ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime,
            (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y) := by field_simp [hd]
      have hW : (u * rho u * log y) * ((1 / (u * rho u * log y)) *
          ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
            (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y)) =
          ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
            (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y) := by field_simp [hd]
      linarith [mul_sub (u * rho u * log y)
        ((1 / (u * rho u * log y)) * ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
            (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y))
        ((1 / (u * rho u * log y)) * ∑ p ∈ (Finset.Icc 2 ⌊√y⌋₊).filter Nat.Prime,
            (log (p : ℝ) / (p : ℝ)) * rho (u - log (p : ℝ) / log y))]
    rw [hdiff_sum] at hsum
    linarith
  have hpen_split := Finset.sum_sdiff hsub_fin (f := fun p : ℕ =>
    (if x / (p : ℝ) < y then (1 : ℝ) else 0) * log (p : ℝ))
  linarith

lemma alphaMinus_step {C₀ y : ℝ} {k : ℕ}
    (hC₀ : 1 ≤ C₀)
    (hθ : ∀ t : ℝ, 2 ≤ t → |θ t - t| ≤ C₀ * t / (log t) ^ 2)
    (hy : exp 2 ≤ y)
    (hfrac : rhoRatio (1 + (k : ℝ) / 2 + 1 / 2) ≤ log y / 4)
    (hbar_le : 10 * C₀ * (√(log (1 + (k : ℝ) / 2 + 1 / 2 + 2)) / (√(1 + (k : ℝ) / 2) * log y) + 1 / (log y) ^ 2) ≤ 1 / 4) :
    alphaMinus y (1 + (k : ℝ) / 2) -
      4 * (10 * C₀ * (√(log (1 + (k : ℝ) / 2 + 1 / 2 + 2)) / (√(1 + (k : ℝ) / 2) * log y) + 1 / (log y) ^ 2)) -
      (if k < 2 then 28 / log y else 0) ≤
      alphaMinus y (1 + (k : ℝ) / 2 + 1 / 2) := by
  set v : ℝ := 1 + (k : ℝ) / 2
  set barEta := 10 * C₀ * (√(log (v + 1 / 2 + 2)) / (√v * log y) + 1 / (log y) ^ 2)
  have hv : 1 ≤ v := by dsimp [v]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hy_pos : 0 < y := lt_of_lt_of_le (exp_pos 2) hy
  have hlogy_ge2 : 2 ≤ log y := by
    simpa only [log_exp] using log_le_log (exp_pos 2) hy
  have hlogy_pos : 0 < log y := by linarith
  have hsq_le : √y ≤ y := by
    have h1 : 1 ≤ y := le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hy
    exact Real.sqrt_le_iff.mpr ⟨hy_pos.le, by nlinarith⟩
  have hAm_anti : alphaMinus y (v + 1 / 2) ≤ alphaMinus y v := alphaMinus_anti hv (by linarith)
  have hAm_nn : 0 ≤ alphaMinus y (v + 1 / 2) := alphaMinus_nonneg (by linarith)
  have hAm_le1 : alphaMinus y v ≤ 1 := alphaMinus_le_one y v
  have hbar_nn : 0 ≤ barEta := by
    dsimp [barEta]
    have : 0 ≤ log (v + 1 / 2 + 2) := log_nonneg (by linarith)
    positivity
  have hpen_nn : 0 ≤ (if k < 2 then (7 : ℝ) / log y else 0) := by
    split_ifs <;> positivity
  have hstep_all : ∀ u ∈ Icc 1 (v + 1 / 2),
      (3 / 4 : ℝ) * alphaMinus y (v + 1 / 2) + (1 / 4 : ℝ) * alphaMinus y v - barEta -
        (if k < 2 then (7 : ℝ) / log y else 0) ≤ alpha y u := by
    intro u hu
    rcases le_or_gt u v with huv | huv
    · have h1 := alphaMinus_le_alpha (y := y) hv ⟨hu.1, huv⟩
      linarith only [h1, hAm_anti, hbar_nn, hpen_nn]
    · have hu1 : 1 ≤ u := hu.1
      have hfrac_u : rhoRatio u ≤ log y / 4 :=
        (strictMonoOn_rhoRatio.monotoneOn (mem_Ici.mpr hu1) (mem_Ici.mpr (by linarith)) hu.2).trans hfrac
      set x := exp (u * log y)
      have hx_pos : 0 < x := exp_pos _
      have hyx : y ≤ x := by
        rw [← exp_log hy_pos]
        exact exp_le_exp.mpr (by nlinarith)
      have hlogx : log x = u * log y := log_exp _
      have hru_pos : 0 < rho u := rho_pos (by linarith)
      have hid := hildebrand_split (le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hy) hyx
      -- Drop E1 ≥ 0 and E2 ≥ 0
      have hE1_nn : 0 ≤ ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime,
          ∑ m ∈ Finset.Icc 2 (Nat.log p ⌊x⌋₊),
            (smoothCount (x / (p : ℝ) ^ m) y : ℝ) * log (p : ℝ) := by
        apply Finset.sum_nonneg; intro p hp
        apply Finset.sum_nonneg; intro m _
        have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast (by omega : 1 ≤ p)))
      have hE2_nn : 0 ≤ ∫ t in (1 : ℝ)..x, (smoothCount t y : ℝ) / t := by
        apply intervalIntegral.integral_nonneg (le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hyx)
        intro t ht
        exact div_nonneg (Nat.cast_nonneg _) (by linarith [ht.1])
      have hpen := lowerPrimePenalty (k := k) hy hu huv hyx hx_pos hlogx
      have hS1_ge := lowerPrimeSum (k := k) hy hv hu hyx hx_pos hlogx hpen
      have hcomb : W1 u y * alphaMinus y (v + 1 / 2) + (W u y - W1 u y) * alphaMinus y v -
          (if k < 2 then (7 : ℝ) / log y else 0) ≤ alpha y u := by
        have htot : x * (u * rho u * log y) *
            (W1 u y * alphaMinus y (v + 1 / 2) + (W u y - W1 u y) * alphaMinus y v -
              (if k < 2 then (7 : ℝ) / log y else 0)) ≤
            (smoothCount x y : ℝ) * (u * log y) := by
          have hcount_log := hid
          rw [hlogx] at hcount_log
          rw [hcount_log]
          apply le_trans _ (le_add_of_nonneg_right hE2_nn)
          apply le_trans _ (le_add_of_nonneg_right hE1_nn)
          exact hS1_ge
        unfold alpha
        rw [le_div_iff₀ (mul_pos hx_pos hru_pos)]
        have hmul : (W1 u y * alphaMinus y (v + 1 / 2) + (W u y - W1 u y) * alphaMinus y v -
            (if k < 2 then (7 : ℝ) / log y else 0)) * (x * rho u) * (u * log y) ≤
            (smoothCount x y : ℝ) * (u * log y) := by linarith only [htot]
        exact le_of_mul_le_mul_right hmul (mul_pos (by linarith) hlogy_pos)
      have heta_le : eta0 C₀ u y ≤ barEta := by
        have hlog_mono : √(log (u + 2)) ≤ √(log (v + 1 / 2 + 2)) :=
          Real.sqrt_le_sqrt (log_le_log (by linarith) (by linarith [hu.2]))
        have hsq_mono : √v ≤ √u := Real.sqrt_le_sqrt huv.le
        have hfrac_le : √(log (u + 2)) / (√u * log y) ≤ √(log (v + 1 / 2 + 2)) / (√v * log y) := by
          calc
            √(log (u + 2)) / (√u * log y) ≤ √(log (v + 1 / 2 + 2)) / (√u * log y) :=
              div_le_div_of_nonneg_right hlog_mono (mul_nonneg (sqrt_nonneg u) hlogy_pos.le)
            _ ≤ √(log (v + 1 / 2 + 2)) / (√v * log y) :=
              div_le_div_of_nonneg_left (sqrt_nonneg _)
                (mul_pos (sqrt_pos.mpr (by linarith)) hlogy_pos)
                (mul_le_mul_of_nonneg_right hsq_mono hlogy_pos.le)
        unfold eta0; dsimp [barEta]
        have : 0 ≤ 10 * C₀ := by linarith
        exact mul_le_mul_of_nonneg_left (add_le_add_left hfrac_le _) this
      have hW_lo := (abs_le.mp (abs_W_sub_one_le hC₀ hθ hy hu1 hfrac_u)).1
      have hW1_hi := W1_le_half_add_eta0 hC₀ hθ hy hu1 hfrac_u
      have hW1_le : W1 u y ≤ 3 / 4 := by linarith
      have h1 : (3 / 4 : ℝ) * alphaMinus y (v + 1 / 2) + (1 / 4 : ℝ) * alphaMinus y v - barEta ≤
          W1 u y * alphaMinus y (v + 1 / 2) + (W u y - W1 u y) * alphaMinus y v := by
        have hW2_lo : 1 - W1 u y - barEta ≤ W u y - W1 u y := by linarith
        have ha : (1 - W1 u y - barEta) * alphaMinus y v ≤ (W u y - W1 u y) * alphaMinus y v :=
          mul_le_mul_of_nonneg_right hW2_lo (hAm_nn.trans hAm_anti)
        have hb : (3 / 4 : ℝ) * alphaMinus y (v + 1 / 2) + (1 / 4 : ℝ) * alphaMinus y v ≤
            W1 u y * alphaMinus y (v + 1 / 2) + (1 - W1 u y) * alphaMinus y v := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr hW1_le) (sub_nonneg.mpr hAm_anti)]
        have hc : barEta * alphaMinus y v ≤ barEta := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hAm_le1 hbar_nn
        linarith only [ha, hb, hc]
      linarith only [h1, hcomb]
  have hinf : (3 / 4 : ℝ) * alphaMinus y (v + 1 / 2) + (1 / 4 : ℝ) * alphaMinus y v - barEta -
      (if k < 2 then (7 : ℝ) / log y else 0) ≤ alphaMinus y (v + 1 / 2) := by
    change _ ≤ min 1 (sInf (alpha y '' Icc 1 (v + 1 / 2)))
    apply le_min
    · linarith only [hAm_anti, hAm_le1, hbar_nn, hpen_nn]
    · refine le_csInf (s := alpha y '' Icc 1 (v + 1 / 2)) ?_ ?_
      · exact ⟨alpha y 1, 1, ⟨le_rfl, by linarith⟩, rfl⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact hstep_all u hu
  by_cases hk2 : k < 2
  · simp only [hk2, if_true] at hinf ⊢
    rw [show (28 : ℝ) / log y = 4 * (7 / log y) by ring]
    linarith only [hinf]
  · simp only [hk2, if_false] at hinf ⊢
    linarith only [hinf]

end HildebrandBootstrap

namespace HildebrandBootstrap

open Filter Real MeasureTheory Set intervalIntegral Finset
open scoped BigOperators Chebyshev Topology
open DickmanFn HildebrandId AbelSum

lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (√(1 + (k : ℝ) / 2))⁻¹ ≤ 2 * √(2 * (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep : (√(1 + (n : ℝ) / 2))⁻¹ ≤ 2 * √(2 * ((n + 1 : ℕ) : ℝ)) - 2 * √(2 * (n : ℝ)) := by
      have ha_pos : 0 < √(2 * (n : ℝ) + 2) := sqrt_pos.mpr (by positivity)
      have hb_nn : 0 ≤ √(2 * (n : ℝ)) := sqrt_nonneg _
      have hdiff : √(2 * (n : ℝ) + 2) - √(2 * (n : ℝ)) = 2 / (√(2 * (n : ℝ) + 2) + √(2 * (n : ℝ))) := by
        rw [eq_div_iff (by linarith)]
        have h1 := mul_self_sqrt (show (0 : ℝ) ≤ 2 * (n : ℝ) + 2 by positivity)
        have h2 := mul_self_sqrt (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
        nlinarith
      have hcast : 2 * ((n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
      rw [hcast, ← mul_sub, hdiff]
      have hle : √(2 * (n : ℝ) + 2) + √(2 * (n : ℝ)) ≤ 2 * √(2 * (n : ℝ) + 2) := by
        have := Real.sqrt_le_sqrt (show 2 * (n : ℝ) ≤ 2 * (n : ℝ) + 2 by linarith)
        linarith
      have hge : 2 * (2 / (2 * √(2 * (n : ℝ) + 2))) ≤ 2 * (2 / (√(2 * (n : ℝ) + 2) + √(2 * (n : ℝ)))) := by
        gcongr
      have hsq2 : √(2 * (n : ℝ) + 2) ≤ 2 * √(1 + (n : ℝ) / 2) := by
        calc
          _ ≤ √(4 * (1 + (n : ℝ) / 2)) := Real.sqrt_le_sqrt (by linarith)
          _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
      have hmid : (√(1 + (n : ℝ) / 2))⁻¹ ≤ 2 * (2 / (2 * √(2 * (n : ℝ) + 2))) := by
        have hs1 : 0 < √(1 + (n : ℝ) / 2) := sqrt_pos.mpr (by positivity)
        calc
          _ = 2 * (2 / (2 * (2 * √(1 + (n : ℝ) / 2)))) := by
            field_simp [hs1.ne']
          _ ≤ _ := by gcongr
      linarith
    linarith

lemma hildebrand_bootstrap {C₀ C_pp y : ℝ} {N : ℕ}
    (hC₀ : 1 ≤ C₀) (hCpp_pos : 0 < C_pp)
    (hCpp : ∀ N M : ℕ,
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
        ∑ m ∈ Finset.Icc 2 M,
          log (p : ℝ) / (p : ℝ) ^ m * exp ((m : ℝ) * log (p : ℝ) / 4) ≤ C_pp)
    (hθ : ∀ t : ℝ, 2 ≤ t → |θ t - t| ≤ C₀ * t / (log t) ^ 2)
    (hy : exp 2 ≤ y)
    (hfrac : rhoRatio (1 + (N : ℝ) / 2) ≤ log y / 4)
    (hsum_small : (10 * C₀ + C_pp + 2) *
      (2 * √(2 * (N : ℝ)) * √(log (1 + (N : ℝ) / 2 + 2)) / log y + (N : ℝ) / (log y) ^ 2) ≤ 1 / 100) :
    alphaPlus y (1 + (N : ℝ) / 2) ≤ exp (1 / 25) ∧
      1 - 1 / y - 56 / log y - 1 / 25 ≤ alphaMinus y (1 + (N : ℝ) / 2) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (exp_pos 2) hy
  have hlogy_pos : 0 < log y := by
    have := log_le_log (exp_pos 2) hy
    rw [log_exp] at this
    linarith
  set K := 10 * C₀ + C_pp + 2
  have hK_pos : 0 < K := by positivity
  let term (k : ℕ) : ℝ :=
    K * (√(log (1 + (k : ℝ) / 2 + 1 / 2 + 2)) / (√(1 + (k : ℝ) / 2) * log y) + 1 / (log y) ^ 2)
  have hsum_bd : ∑ k ∈ Finset.range N, term k ≤ 1 / 100 := by
    have h1 : ∀ j ∈ Finset.range N,
        term j ≤ K * (√(log (1 + (N : ℝ) / 2 + 2)) / log y * (√(1 + (j : ℝ) / 2))⁻¹ + 1 / (log y) ^ 2) := by
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      have hj1 : ((j : ℝ) / 2 + 1 / 2) ≤ (N : ℝ) / 2 := by
        have : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hjN
        linarith
      have hlog_le : √(log (1 + (j : ℝ) / 2 + 1 / 2 + 2)) ≤ √(log (1 + (N : ℝ) / 2 + 2)) :=
        Real.sqrt_le_sqrt (log_le_log (by positivity) (by linarith))
      dsimp [term]
      apply mul_le_mul_of_nonneg_left _ hK_pos.le
      apply add_le_add_left
      rw [show √(log (1 + (N : ℝ) / 2 + 2)) / log y * (√(1 + (j : ℝ) / 2))⁻¹ =
          √(log (1 + (N : ℝ) / 2 + 2)) / (√(1 + (j : ℝ) / 2) * log y) by ring]
      exact div_le_div_of_nonneg_right hlog_le (mul_nonneg (sqrt_nonneg _) hlogy_pos.le)
    calc
      ∑ j ∈ Finset.range N, term j
        ≤ ∑ j ∈ Finset.range N,
            K * (√(log (1 + (N : ℝ) / 2 + 2)) / log y * (√(1 + (j : ℝ) / 2))⁻¹ + 1 / (log y) ^ 2) :=
          Finset.sum_le_sum h1
      _ = K * (√(log (1 + (N : ℝ) / 2 + 2)) / log y *
            (∑ j ∈ Finset.range N, (√(1 + (j : ℝ) / 2))⁻¹) + (N : ℝ) / (log y) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ K * (√(log (1 + (N : ℝ) / 2 + 2)) / log y * (2 * √(2 * (N : ℝ))) + (N : ℝ) / (log y) ^ 2) := by
          gcongr
          exact sum_inv_sqrt_le N
      _ = K * (2 * √(2 * (N : ℝ)) * √(log (1 + (N : ℝ) / 2 + 2)) / log y + (N : ℝ) / (log y) ^ 2) := by
          ring
      _ ≤ 1 / 100 := hsum_small
  have hterm_le : ∀ k < N, term k ≤ 1 / 4 := by
    intro k hk
    have hle := Finset.single_le_sum (f := term) (fun j _ => by dsimp [term]; positivity)
      (Finset.mem_range.mpr hk)
    linarith
  -- Induction for alphaPlus and alphaMinus up to m ≤ N
  have hind : ∀ m : ℕ, m ≤ N →
      alphaPlus y (1 + (m : ℝ) / 2) ≤ exp (4 * ∑ k ∈ Finset.range m, term k) ∧
      1 - 1 / y - (∑ k ∈ Finset.range m, if k < 2 then 28 / log y else 0) -
        4 * ∑ k ∈ Finset.range m, term k ≤ alphaMinus y (1 + (m : ℝ) / 2) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_div, add_zero, Finset.range_zero, Finset.sum_empty,
        mul_zero, exp_zero, sub_zero]
      exact ⟨(alphaPlus_one hy).le, alphaMinus_one_ge hy⟩
    | succ k ih =>
      intro hkN
      obtain ⟨ihp, ihm⟩ := ih (Nat.le_of_succ_le hkN)
      have hcast : 1 + ((k + 1 : ℕ) : ℝ) / 2 = 1 + (k : ℝ) / 2 + 1 / 2 := by push_cast; ring
      rw [hcast, Finset.sum_range_succ, Finset.sum_range_succ]
      have hfrac_k : rhoRatio (1 + (k : ℝ) / 2 + 1 / 2) ≤ log y / 4 := by
        refine (strictMonoOn_rhoRatio.monotoneOn (mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) N]))
          (mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) N])) ?_).trans hfrac
        have : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkN
        linarith
      have htk : term k ≤ 1 / 4 := hterm_le k hkN
      constructor
      · have hstep := alphaPlus_step hC₀ hCpp_pos hCpp hθ hy (by linarith [Nat.cast_nonneg (α := ℝ) k] : 1 ≤ 1 + (k : ℝ) / 2)
          hfrac_k htk
        have hexp : 1 + 4 * term k ≤ exp (4 * term k) := by
          linarith [Real.add_one_le_exp (4 * term k)]
        calc
          alphaPlus y (1 + (k : ℝ) / 2 + 1 / 2)
            ≤ (1 + 4 * term k) * alphaPlus y (1 + (k : ℝ) / 2) := hstep
          _ ≤ exp (4 * term k) * exp (4 * ∑ j ∈ Finset.range k, term j) :=
              mul_le_mul hexp ihp (by linarith [alphaPlus_ge_one y (1 + (k : ℝ) / 2)]) (exp_pos _).le
          _ = exp (4 * (∑ j ∈ Finset.range k, term j + term k)) := by
              rw [← exp_add]; congr 1; ring
      · have htk_small : 10 * C₀ * (√(log (1 + (k : ℝ) / 2 + 1 / 2 + 2)) / (√(1 + (k : ℝ) / 2) * log y) + 1 / (log y) ^ 2) ≤
            term k := by
          dsimp [term, K]
          have : 0 ≤ √(log (1 + (k : ℝ) / 2 + 1 / 2 + 2)) / (√(1 + (k : ℝ) / 2) * log y) + 1 / (log y) ^ 2 := by
            have : 0 ≤ log (1 + (k : ℝ) / 2 + 1 / 2 + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
            positivity
          nlinarith
        have hstep := alphaMinus_step hC₀ hθ hy hfrac_k (htk_small.trans htk)
        linarith
  obtain ⟨hpN, hmN⟩ := hind N le_rfl
  have hpen_le : (∑ k ∈ Finset.range N, if k < 2 then 28 / log y else 0) ≤ 56 / log y := by
    have hsub : (Finset.range N).filter (· < 2) ⊆ Finset.range 2 := by
      intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range N).filter (· < 2)).card ≤ 2 := by
      calc
        ((Finset.range N).filter (· < 2)).card ≤ (Finset.range 2).card := Finset.card_le_card hsub
        _ = 2 := by simp
    have hcard_r : (((Finset.range N).filter (· < 2)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
    calc
      _ ≤ 2 * (28 / log y) := mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ = 56 / log y := by ring
  exact ⟨hpN.trans (exp_le_exp.mpr (by linarith)), by linarith⟩

lemma theta_bound_of_quantitative_theta
    (hq : ∃ c > 0, (fun x : ℝ => θ x - x) =O[atTop] fun x => x * exp (-c * log x ^ (1 / 10 : ℝ))) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ t : ℝ, 2 ≤ t → |θ t - t| ≤ C₀ * t / (log t) ^ 2 := by
  obtain ⟨c, hc, hO⟩ := hq
  obtain ⟨B, hB, hbound⟩ := hO.exists_pos
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hbound.bound
  set T := max 2 T₀
  have hT2 : 2 ≤ T := le_max_left 2 T₀
  have hlogT_pos : 0 < log T := log_pos (by linarith)
  set C1 := B * (Nat.factorial 20 : ℝ) / c ^ 20
  set C₀ := max 1 (max C1 ((log T) ^ 2))
  refine ⟨C₀, le_max_left _ _, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hlogt_pos : 0 < log t := log_pos (by linarith)
  rcases le_or_gt t T with htT | htT
  · have h1 : |θ t - t| ≤ t := abs_theta_sub_le_self ht0.le
    have h2 : log t ≤ log T := log_le_log ht0 htT
    have h3 : (log t) ^ 2 ≤ (log T) ^ 2 := sq_le_sq' (by linarith) h2
    have h4 : (log T) ^ 2 ≤ C₀ := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [le_div_iff₀ (sq_pos_of_pos hlogt_pos)]
    nlinarith
  · have hbt := hT₀ t (le_trans (le_max_right 2 T₀) htT.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos ht0 (exp_pos _))] at hbt
    set s := c * (log t) ^ (1 / 10 : ℝ)
    have hs_pos : 0 < s := mul_pos hc (rpow_pos_of_pos hlogt_pos _)
    have hpow_fac : s ^ 20 / (Nat.factorial 20 : ℝ) ≤ exp s :=
      Real.pow_div_factorial_le_exp s hs_pos.le 20
    have hs20 : s ^ 20 = c ^ 20 * (log t) ^ 2 := by
      dsimp [s]
      rw [mul_pow, ← Real.rpow_natCast ((log t) ^ (1 / 10 : ℝ)) 20,
        ← Real.rpow_mul hlogt_pos.le]
      norm_num
    have hexp_le : exp (-s) ≤ (Nat.factorial 20 : ℝ) / (c ^ 20 * (log t) ^ 2) := by
      rw [exp_neg, inv_le_comm₀ (exp_pos s) (by positivity)]
      rw [inv_div, ← hs20]
      exact hpow_fac
    have hC1_le : C1 ≤ C₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    calc
      |θ t - t| ≤ B * (t * exp (-s)) := by simpa only [s, neg_mul] using hbt
      _ ≤ B * (t * ((Nat.factorial 20 : ℝ) / (c ^ 20 * (log t) ^ 2))) := by
          gcongr
      _ = C1 * t / (log t) ^ 2 := by
          dsimp [C1]
          field_simp [pow_ne_zero 20 hc.ne', (sq_pos_of_pos hlogt_pos).ne']
      _ ≤ C₀ * t / (log t) ^ 2 := by
          gcongr


end HildebrandBootstrap

namespace HildebrandBootstrap

open Filter Real MeasureTheory Set intervalIntegral Finset
open scoped BigOperators Chebyshev Topology
open DickmanFn HildebrandId AbelSum

lemma cutoffSmall {K a t u y : ℝ} {N : ℕ} (hK_pos : 0 < K)
    (ht_pos : 0 < t) (ht_ge1 : 1 ≤ t) (ha_pos : 0 < a)
    (hN_le : (N : ℝ) ≤ 5 * u) (hlogN_le_2a : log (1 + (N : ℝ) / 2 + 2) ≤ 2 * a)
    (h_u_div_t : u / t = √2 / a) (h_ua_eq : u * a = √2 * t)
    (hlogy_pos : 0 < log y) (hlogy_quarter_t : t / 4 ≤ log y)
    (htbig : 10000 * K ≤ √t) (habig : 100000 * K ≤ a) :
    K *
      (2 * √(2 * (N : ℝ)) * √(log (1 + (N : ℝ) / 2 + 2)) / log y + (N : ℝ) / (log y) ^ 2) ≤ 1 / 100 := by
  have hu_nn : 0 ≤ u := by linarith only [hN_le, Nat.cast_nonneg (α := ℝ) N]
  have hterm1 : K * (2 * √(2 * (N : ℝ)) * √(log (1 + (N : ℝ) / 2 + 2)) / log y) ≤ 1 / 200 := by
    have hnum : 2 * √(2 * (N : ℝ)) * √(log (1 + (N : ℝ) / 2 + 2)) ≤ 12 * √(t) := by
      have h1 : √(2 * (N : ℝ)) * √(log (1 + (N : ℝ) / 2 + 2)) =
          √(2 * (N : ℝ) * log (1 + (N : ℝ) / 2 + 2)) :=
        (Real.sqrt_mul (by positivity) _).symm
      rw [mul_assoc, h1]
      have h2 : 2 * (N : ℝ) * log (1 + (N : ℝ) / 2 + 2) ≤ 36 * t := by
        have ha_nn : 0 ≤ a := by linarith
        have hlog_nn : 0 ≤ log (1 + (N : ℝ) / 2 + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
        calc
          2 * (N : ℝ) * log (1 + (N : ℝ) / 2 + 2) ≤ 2 * (5 * u) * (2 * a) := by gcongr
          _ = 20 * (u * a) := by ring
          _ = 20 * (√2 * t) := by rw [h_ua_eq]
          _ ≤ 36 * t := by
              have h2lt : √(2 : ℝ) ≤ 9 / 5 := by
                have : (√(2 : ℝ)) ^ 2 ≤ (9 / 5 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
                nlinarith [Real.sqrt_nonneg 2]
              nlinarith
      have h3 : √(2 * (N : ℝ) * log (1 + (N : ℝ) / 2 + 2)) ≤ 6 * √(t) := by
        have h6 : 6 * √(t) = √(36 * t) := by
          rw [Real.sqrt_mul (by norm_num), show √(36 : ℝ) = 6 by
            rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        rw [h6]
        exact Real.sqrt_le_sqrt h2
      linarith
    have hdiv : 2 * √(2 * (N : ℝ)) * √(log (1 + (N : ℝ) / 2 + 2)) / log y ≤ 48 / √(t) := by
      have hsqt_pos : 0 < √(t) := sqrt_pos.mpr ht_pos
      have hsqt2 : √(t) * √(t) = t := mul_self_sqrt ht_pos.le
      calc
        2 * √(2 * (N : ℝ)) * √(log (1 + (N : ℝ) / 2 + 2)) / log y
          ≤ (12 * √(t)) / (t / 4) := by
            exact div_le_div₀ (by positivity) hnum (by positivity) hlogy_quarter_t
        _ = 48 / √(t) := by
            field_simp [hsqt_pos.ne', ht_pos.ne']
            nlinarith
    have hsqt_pos : 0 < √(t) := sqrt_pos.mpr ht_pos
    calc
      K * (2 * √(2 * (N : ℝ)) * √(log (1 + (N : ℝ) / 2 + 2)) / log y)
        ≤ K * (48 / √(t)) := mul_le_mul_of_nonneg_left hdiv hK_pos.le
      _ ≤ 1 / 200 := by
          rw [mul_div_assoc', div_le_iff₀ hsqt_pos]
          linarith [htbig]
  have hterm2 : K * ((N : ℝ) / (log y) ^ 2) ≤ 1 / 200 := by
    have hdiv : (N : ℝ) / (log y) ^ 2 ≤ 160 / a := by
      have hap : 0 < a := by linarith
      have hsq : (t) ^ 2 / 16 ≤ (log y) ^ 2 := by nlinarith
      calc
        (N : ℝ) / (log y) ^ 2 ≤ (5 * u) / ((t) ^ 2 / 16) :=
          div_le_div₀ (by positivity) hN_le (by positivity) hsq
        _ = 80 * (u / t) / t := by field_simp [ht_pos.ne'] <;> ring
        _ = 80 * (√2 / a) / t := by rw [h_u_div_t]
        _ ≤ 80 * (2 / a) / 1 := by
            have h1 : √2 / a ≤ 2 / a := div_le_div_of_nonneg_right (show √(2 : ℝ) ≤ 2 by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg (2 : ℝ)]) hap.le
            exact div_le_div₀ (by positivity) (by nlinarith) zero_lt_one ht_ge1
        _ = 160 / a := by ring
    have hap : 0 < a := by linarith
    calc
      K * ((N : ℝ) / (log y) ^ 2) ≤ K * (160 / a) := mul_le_mul_of_nonneg_left hdiv hK_pos.le
      _ ≤ 1 / 200 := by
          rw [mul_div_assoc', div_le_iff₀ hap]
          linarith [habig]
  linarith only [hterm1, hterm2, mul_add K (2 * √(2 * (N : ℝ)) * √(log (1 + (N : ℝ) / 2 + 2)) / log y) ((N : ℝ) / (log y) ^ 2)]

noncomputable def cutoffLog (x : ℕ) : ℝ := log (x : ℝ)

noncomputable def cutoffLogLog (x : ℕ) : ℝ := log (cutoffLog x)

noncomputable def cutoffRoot (x : ℕ) : ℝ := √(cutoffLog x * cutoffLogLog x)

noncomputable def cutoffConstant : ℝ := (√(2 : ℝ))⁻¹

noncomputable def smoothCutoff (x : ℕ) : ℝ := exp (cutoffConstant * cutoffRoot x)

noncomputable def smoothU (x : ℕ) : ℝ := √(2 * cutoffLog x / cutoffLogLog x)

lemma factorTwoAtCutoff {C₀ C_pp : ℝ} (hC₀ : 1 ≤ C₀) (hCpp_pos : 0 < C_pp)
    (hCpp : ∀ N M : ℕ,
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
        ∑ m ∈ Finset.Icc 2 M,
          log (p : ℝ) / (p : ℝ) ^ m * exp ((m : ℝ) * log (p : ℝ) / 4) ≤ C_pp)
    (hθ : ∀ r : ℝ, 2 ≤ r → |θ r - r| ≤ C₀ * r / (log r) ^ 2)
    {x : ℕ}
    (htbig : 10000 * (10 * C₀ + C_pp + 2) ≤ √(cutoffRoot x))
    (habig : 100000 * (10 * C₀ + C_pp + 2) ≤ cutoffLogLog x)
    (hbbig : 100 ≤ cutoffLog x) (hYbig : max (exp 8) 2000 ≤ smoothCutoff x)
    (hubig : 4 ≤ smoothU x) (hadivt : cutoffLogLog x / cutoffRoot x < cutoffConstant / 64)
    (hbY : 100 * (cutoffLog x) ^ 2 ≤ smoothCutoff x) (hx2 : 2 ≤ x) :
    let count := ((Finset.Icc 1 x).filter
      (fun n => ∀ p : ℕ, p ∈ n.primeFactors → (p : ℝ) < smoothCutoff x)).card
    (x : ℝ) * rho (smoothU x) / 2 ≤ count ∧ (count : ℝ) ≤ 2 * ((x : ℝ) * rho (smoothU x)) := by
  dsimp only
  have hK_pos : 0 < 10 * C₀ + C_pp + 2 := by positivity
  have hc_pos : 0 < cutoffConstant := by unfold cutoffConstant; positivity
  have hK_ge : 1 ≤ 10 * C₀ + C_pp + 2 := by linarith only [hC₀, hCpp_pos]
  -- Let y = (⌈smoothCutoff x⌉₊ - 1 : ℕ) : ℝ
  set yN : ℕ := ⌈smoothCutoff x⌉₊ - 1
  set y : ℝ := (yN : ℝ)
  have hY_ge8 : exp 8 ≤ smoothCutoff x := le_trans (le_max_left _ _) hYbig
  have hY_ge2000 : 2000 ≤ smoothCutoff x := le_trans (le_max_right _ _) hYbig
  have hceil_ge1 : 1 ≤ ⌈smoothCutoff x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.le_ceil (smoothCutoff x)
    rw [h0, Nat.cast_zero] at this; linarith)
  have hy_lo : smoothCutoff x - 1 ≤ y := by
    have h1 : smoothCutoff x ≤ (⌈smoothCutoff x⌉₊ : ℝ) := Nat.le_ceil (smoothCutoff x)
    have h2 : (yN : ℝ) = (⌈smoothCutoff x⌉₊ : ℝ) - 1 := by
      dsimp [yN]
      rw [Nat.cast_sub hceil_ge1, Nat.cast_one]
    linarith
  have hy_hi : y < smoothCutoff x := by
    have h1 : (⌈smoothCutoff x⌉₊ : ℝ) < smoothCutoff x + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : (yN : ℝ) = (⌈smoothCutoff x⌉₊ : ℝ) - 1 := by
      dsimp [yN]
      rw [Nat.cast_sub hceil_ge1, Nat.cast_one]
    linarith
  have hy_ge1000 : 1000 ≤ y := by linarith
  have hy_pos : 0 < y := by linarith
  have hy_ge_halfY : smoothCutoff x / 2 ≤ y := by linarith
  have hy_ge_exp2 : exp 2 ≤ y := by
    have h1 : exp 2 ≤ 10 := by
      have : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      nlinarith [exp_pos 1]
    linarith
  have hlogY : log (smoothCutoff x) = cutoffConstant * cutoffRoot x := log_exp _
  have hlogy_le : log y ≤ cutoffConstant * cutoffRoot x := by
    rw [← hlogY]; exact log_le_log hy_pos hy_hi.le
  have hlogy_ge : cutoffConstant * cutoffRoot x - 1 / y ≤ log y := by
    have h1 : log (smoothCutoff x / y) ≤ (smoothCutoff x - y) / y := by
      have := log_le_sub_one_of_pos (div_pos (by linarith : 0 < smoothCutoff x) hy_pos)
      have heq : smoothCutoff x / y - 1 = (smoothCutoff x - y) / y := by field_simp [hy_pos.ne']
      linarith
    have h2 : (smoothCutoff x - y) / y ≤ 1 / y := div_le_div_of_nonneg_right (by linarith) hy_pos.le
    rw [log_div (by linarith) hy_pos.ne', hlogY] at h1
    linarith
  have hct_ge8 : 8 ≤ cutoffConstant * cutoffRoot x := by
    have := log_le_log (exp_pos 8) hY_ge8
    rwa [log_exp, hlogY] at this
  have hlogy_half : cutoffConstant * cutoffRoot x / 2 ≤ log y := by
    have h1 : 1 / y ≤ 1 := (div_le_one hy_pos).mpr (by linarith)
    linarith
  have hlogy_pos : 0 < log y := by linarith
  have ht_pos : 0 < cutoffRoot x := by
    by_contra! hle
    have : cutoffConstant * cutoffRoot x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc_pos.le hle
    linarith
  have ht_ge1 : 1 ≤ cutoffRoot x := by
    have h1 : 10000 ≤ √(cutoffRoot x) := by linarith only [htbig, hK_ge]
    have h2 : (1 : ℝ) ^ 2 ≤ (√(cutoffRoot x)) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    rw [Real.sq_sqrt ht_pos.le] at h2
    linarith
  have hsq2_lt2 : √(2 : ℝ) < 2 := by
    have : (√(2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hlogy_quarter_t : cutoffRoot x / 4 ≤ log y := by
    have hc_ge : (1 / 2 : ℝ) ≤ cutoffConstant := by
      dsimp [cutoffConstant]
      rw [one_div, inv_le_inv₀ (by norm_num) (sqrt_pos.mpr (by norm_num))]
      exact hsq2_lt2.le
    nlinarith only [hlogy_half,
      mul_nonneg (sub_nonneg.mpr hc_ge) ht_pos.le]
  have hlogy_ge1000 : 1000 ≤ log y := by
    have h1 : 10000 ≤ √(cutoffRoot x) := by linarith only [htbig, hK_ge]
    have h2 : (10000 : ℝ) ^ 2 ≤ (√(cutoffRoot x)) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    rw [Real.sq_sqrt ht_pos.le] at h2
    linarith only [h2, hlogy_quarter_t]
  -- Define uy = cutoffLog x / log y
  set uy : ℝ := cutoffLog x / log y
  have hbu_eq : cutoffLog x / (cutoffConstant * cutoffRoot x) = smoothU x := by
    dsimp [smoothU, cutoffConstant, cutoffRoot]
    have hbp : 0 < cutoffLog x := by linarith only [hbbig]
    have hap : 0 < cutoffLogLog x := by linarith only [habig, hK_ge]
    have hsq2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
    have hsqba : 0 < √(cutoffLog x * cutoffLogLog x) := sqrt_pos.mpr (mul_pos hbp hap)
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow, mul_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (mul_nonneg hbp.le hap.le),
      Real.sq_sqrt (by positivity)]
    field_simp [hbp.ne', hap.ne'] <;> ring
  have huy_ge_u : smoothU x ≤ uy := by
    rw [← hbu_eq]
    exact div_le_div_of_nonneg_left (by linarith) hlogy_pos hlogy_le
  have huy_le_2u : uy ≤ 2 * smoothU x := by
    rw [← hbu_eq]
    calc
      cutoffLog x / log y ≤ cutoffLog x / (cutoffConstant * cutoffRoot x / 2) := div_le_div_of_nonneg_left (by linarith) (by linarith) hlogy_half
      _ = 2 * (cutoffLog x / (cutoffConstant * cutoffRoot x)) := by ring
  have huy_ge1 : 1 ≤ uy := by linarith
  -- Choose N = ⌈2 * uy⌉₊ so 1 + N / 2 ≥ uy
  set N : ℕ := ⌈2 * uy⌉₊
  have hN_ge : uy ≤ 1 + (N : ℝ) / 2 := by
    have : 2 * uy ≤ (N : ℝ) := Nat.le_ceil _
    linarith
  have hN_le : (N : ℝ) ≤ 5 * smoothU x := by
    have : (N : ℝ) < 2 * uy + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have h_u_div_t : smoothU x / cutoffRoot x = √2 / cutoffLogLog x := by
    dsimp [smoothU, cutoffRoot]
    have hbp : 0 < cutoffLog x := by linarith only [hbbig]
    have hap : 0 < cutoffLogLog x := by linarith only [habig, hK_ge]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (mul_nonneg hbp.le hap.le),
      Real.sq_sqrt (by norm_num)]
    field_simp [hbp.ne', hap.ne']
  have h_ua_eq : smoothU x * cutoffLogLog x = √2 * cutoffRoot x := by
    have hap : 0 < cutoffLogLog x := by linarith only [habig, hK_ge]
    have h1 := h_u_div_t
    rw [div_eq_div_iff ht_pos.ne' hap.ne'] at h1
    linarith
  have h_u_le_b : smoothU x ≤ cutoffLog x := by
    dsimp [smoothU]
    have hbp : 0 < cutoffLog x := by linarith only [hbbig]
    have hap : 2 ≤ cutoffLogLog x := by linarith only [habig, hK_ge]
    apply Real.sqrt_le_iff.mpr
    refine ⟨hbp.le, ?_⟩
    rw [div_le_iff₀ (by linarith only [hap])]
    have hb_sq : cutoffLog x ≤ (cutoffLog x) ^ 2 := by nlinarith only [hbbig, sq_nonneg (cutoffLog x - 50)]
    nlinarith only [hb_sq, mul_nonneg (sq_nonneg (cutoffLog x)) (sub_nonneg.mpr hap)]
  have hlogN_le_2a : log (1 + (N : ℝ) / 2 + 2) ≤ 2 * cutoffLogLog x := by
    have h1 : 1 + (N : ℝ) / 2 + 2 ≤ (cutoffLog x) ^ 2 := by
      nlinarith only [hN_le, h_u_le_b, hbbig, sq_nonneg (cutoffLog x - 50)]
    have h2 := log_le_log (by positivity : 0 < 1 + (N : ℝ) / 2 + 2) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    exact h2
  have hfrac_N : rhoRatio (1 + (N : ℝ) / 2) ≤ log y / 4 := by
    have h1 := rhoRatio_le_two_log (by linarith [Nat.cast_nonneg (α := ℝ) N] : 1 ≤ 1 + (N : ℝ) / 2)
    have h3 : 64 * cutoffLogLog x ≤ cutoffConstant * cutoffRoot x := by
      rw [div_lt_iff₀ ht_pos] at hadivt
      linarith
    have ha_pos : 0 < cutoffLogLog x := by linarith only [habig, hK_ge]
    linarith only [h1, h3, hlogy_half, hlogN_le_2a, ha_pos]
  have hsum_small := cutoffSmall hK_pos ht_pos ht_ge1
    (by linarith only [hK_ge, habig] : 0 < cutoffLogLog x) hN_le hlogN_le_2a h_u_div_t h_ua_eq
    hlogy_pos hlogy_quarter_t htbig habig
  obtain ⟨hAp_bd, hAm_bd⟩ := hildebrand_bootstrap hC₀ hCpp_pos hCpp hθ hy_ge_exp2 hfrac_N hsum_small
  have hAp_le : alphaPlus y (1 + (N : ℝ) / 2) ≤ 3 / 2 := by
    have hexp_le : exp (1 / 25 : ℝ) ≤ 3 / 2 := by
      have h1 : (24 / 25 : ℝ) ≤ exp (-(1 / 25 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 25 : ℝ))]
      rw [exp_neg] at h1
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 24 / 25) h1
      rw [inv_inv] at h2
      linarith
    exact hAp_bd.trans hexp_le
  have hAm_ge : (3 / 4 : ℝ) ≤ alphaMinus y (1 + (N : ℝ) / 2) := by
    have h1 : 1 / y ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hy_ge1000
    have h2 : 56 / log y ≤ 56 / 1000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogy_ge1000
    linarith only [h1, h2, hAm_bd]
  -- Compare rho (smoothU x) and rho uy
  have hrho_uy_le : rho uy ≤ rho (smoothU x) :=
    rho_antitone (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) huy_ge_u
  have hrho_u_le : rho (smoothU x) ≤ (4 / 3 : ℝ) * rho uy := by
    have h1 := rho_le_rho_mul_exp huy_ge1 huy_ge_u
    have hdiff : uy - smoothU x ≤ cutoffLog x / y := by
      rw [← hbu_eq]
      have heq : cutoffLog x / log y - cutoffLog x / (cutoffConstant * cutoffRoot x) = cutoffLog x * (cutoffConstant * cutoffRoot x - log y) / (log y * (cutoffConstant * cutoffRoot x)) := by
        field_simp [hlogy_pos.ne', show cutoffConstant * cutoffRoot x ≠ 0 by linarith]
      rw [heq]
      have hden1 : 1 ≤ log y * (cutoffConstant * cutoffRoot x) :=
        calc
          1 = 1 * 1 := by norm_num
          _ ≤ _ := mul_le_mul (by linarith only [hlogy_ge1000]) (by linarith only [hct_ge8])
            zero_le_one hlogy_pos.le
      calc
        cutoffLog x * (cutoffConstant * cutoffRoot x - log y) / (log y * (cutoffConstant * cutoffRoot x))
          ≤ cutoffLog x * (cutoffConstant * cutoffRoot x - log y) / 1 :=
            div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith)) zero_lt_one hden1
        _ ≤ cutoffLog x * (1 / y) := by
            rw [div_one]
            exact mul_le_mul_of_nonneg_left (by linarith only [hlogy_ge]) (by linarith only [hbbig])
        _ = cutoffLog x / y := by ring
    have hrr : rhoRatio uy ≤ 6 * cutoffLog x := by
      have h2 := rhoRatio_le_two_log huy_ge1
      have h3 : log (uy + 2) ≤ uy + 1 := by
        linarith [log_le_sub_one_of_pos (show 0 < uy + 2 by linarith)]
      have h4 : uy ≤ 2 * cutoffLog x := by linarith
      linarith
    have hprod_le : (uy - smoothU x) * rhoRatio uy ≤ 3 / 25 := by
      have h1' : (uy - smoothU x) * rhoRatio uy ≤ (cutoffLog x / y) * (6 * cutoffLog x) :=
        mul_le_mul hdiff hrr (rhoRatio_pos huy_ge1).le (div_nonneg (by linarith) hy_pos.le)
      have h2' : (cutoffLog x / y) * (6 * cutoffLog x) ≤ 3 / 25 := by
        rw [show (cutoffLog x / y) * (6 * cutoffLog x) = 6 * (cutoffLog x) ^ 2 / y by ring, div_le_iff₀ hy_pos]
        linarith
      exact h1'.trans h2'
    have hexp_le : exp ((uy - smoothU x) * rhoRatio uy) ≤ 4 / 3 := by
      have h2 : (22 / 25 : ℝ) ≤ exp (-(3 / 25 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(3 / 25 : ℝ))]
      rw [exp_neg] at h2
      have h3 := inv_anti₀ (by norm_num : (0 : ℝ) < 22 / 25) h2
      rw [inv_inv] at h3
      exact (exp_le_exp.mpr hprod_le).trans (by linarith)
    calc
      rho (smoothU x) ≤ rho uy * exp ((uy - smoothU x) * rhoRatio uy) := h1
      _ ≤ rho uy * (4 / 3) := mul_le_mul_of_nonneg_left hexp_le (rho_pos (by linarith)).le
      _ = (4 / 3) * rho uy := by ring
  -- Link smoothCount (x : ℝ) y to count
  have hcount_eq : ((Finset.Icc 1 x).filter
      (fun n => ∀ p : ℕ, p ∈ n.primeFactors → (p : ℝ) < smoothCutoff x)).card = smoothCount (x : ℝ) y :=
    smoothCount_strict_eq x (by linarith)
  rw [hcount_eq]
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hexp_uy : exp (uy * log y) = (x : ℝ) := by
    dsimp [uy, cutoffLog]
    rw [div_mul_cancel₀ _ hlogy_pos.ne', exp_log hx_pos]
  have huy_mem : uy ∈ Icc 1 (1 + (N : ℝ) / 2) := ⟨huy_ge1, hN_ge⟩
  have hlo_alp := alphaMinus_le_alpha (y := y) (by linarith [Nat.cast_nonneg (α := ℝ) N] : 1 ≤ 1 + (N : ℝ) / 2) huy_mem
  have hhi_alp := alpha_le_alphaPlus (y := y) (by linarith [Nat.cast_nonneg (α := ℝ) N] : 1 ≤ 1 + (N : ℝ) / 2) huy_mem
  unfold alpha at hlo_alp hhi_alp
  rw [hexp_uy] at hlo_alp hhi_alp
  have hru_uy_pos : 0 < (x : ℝ) * rho uy := mul_pos hx_pos (rho_pos (by linarith))
  have hsc_lo : alphaMinus y (1 + (N : ℝ) / 2) * ((x : ℝ) * rho uy) ≤ (smoothCount (x : ℝ) y : ℝ) :=
    (le_div_iff₀ hru_uy_pos).mp hlo_alp
  have hsc_hi : (smoothCount (x : ℝ) y : ℝ) ≤ alphaPlus y (1 + (N : ℝ) / 2) * ((x : ℝ) * rho uy) :=
    (div_le_iff₀ hru_uy_pos).mp hhi_alp
  constructor
  · have h1 : (x : ℝ) * rho (smoothU x) / 2 ≤ (3 / 4 : ℝ) * ((x : ℝ) * rho uy) := by
      nlinarith only [mul_le_mul_of_nonneg_left hrho_u_le hx_pos.le, hru_uy_pos]
    have h2 : (3 / 4 : ℝ) * ((x : ℝ) * rho uy) ≤ alphaMinus y (1 + (N : ℝ) / 2) * ((x : ℝ) * rho uy) :=
      mul_le_mul_of_nonneg_right hAm_ge hru_uy_pos.le
    exact h1.trans (h2.trans hsc_lo)
  · have h1 : alphaPlus y (1 + (N : ℝ) / 2) * ((x : ℝ) * rho uy) ≤ (3 / 2 : ℝ) * ((x : ℝ) * rho uy) :=
      mul_le_mul_of_nonneg_right hAp_le hru_uy_pos.le
    have h2 : (3 / 2 : ℝ) * ((x : ℝ) * rho uy) ≤ 2 * ((x : ℝ) * rho (smoothU x)) := by
      nlinarith only [mul_le_mul_of_nonneg_left hrho_uy_le hx_pos.le, hru_uy_pos]
    exact hsc_hi.trans (h1.trans h2)


theorem hildebrand_H1_of_theta_bound
    (hθ_exists : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ r : ℝ, 2 ≤ r → |θ r - r| ≤ C₀ * r / (log r) ^ 2) :
    ∃ ρ : ℝ → ℝ,
      (ContinuousOn ρ (Set.Ici 0) ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, ρ u = 1) ∧
        ∀ u : ℝ, 1 ≤ u → u * ρ u = ∫ z in (u - 1)..u, ρ z) ∧
      ∀ᶠ x : ℕ in atTop,
        let cutoffLog := log (x : ℝ)
        let smoothCutoff := exp ((√(2 : ℝ))⁻¹ * √(cutoffLog * log cutoffLog))
        let smoothU := √(2 * cutoffLog / log cutoffLog)
        let count := ((Finset.Icc 1 x).filter
          (fun n => ∀ p : ℕ, p ∈ n.primeFactors → (p : ℝ) < smoothCutoff)).card
        (x : ℝ) * ρ smoothU / 2 ≤ count ∧ (count : ℝ) ≤ 2 * ((x : ℝ) * ρ smoothU) := by
  obtain ⟨C₀, hC₀, hθ⟩ := hθ_exists
  obtain ⟨C_pp, hCpp_pos, hCpp⟩ := prime_pow_tail_bound
  refine ⟨rho, ⟨continuous_rho.continuousOn, fun u hu => rho_eq_one hu.2, fun u hu => rho_integral_eq hu⟩, ?_⟩
  have hb : Tendsto cutoffLog atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ha : Tendsto cutoffLogLog atTop atTop := tendsto_log_atTop.comp hb
  have ht : Tendsto cutoffRoot atTop atTop := tendsto_sqrt_atTop.comp (hb.atTop_mul_atTop₀ ha)
  have hc_pos : 0 < cutoffConstant := by unfold cutoffConstant; positivity
  have hY : Tendsto smoothCutoff atTop atTop := tendsto_exp_atTop.comp (ht.const_mul_atTop hc_pos)
  have hba_zero : Tendsto (fun x => cutoffLogLog x / cutoffLog x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hb
  have hu : Tendsto smoothU atTop atTop := by
    apply tendsto_sqrt_atTop.comp
    have hratio : Tendsto (fun x => cutoffLogLog x / cutoffLog x) atTop (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hba_zero, ?_⟩
      filter_upwards [hb.eventually_gt_atTop 0, ha.eventually_gt_atTop 0] with x h1 h2
      exact div_pos h2 h1
    have hba : Tendsto (fun x => cutoffLog x / cutoffLogLog x) atTop atTop := by
      simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hratio
    simpa [Function.comp_def, mul_div_assoc] using hba.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hlogb_div_t : Tendsto (fun x => cutoffLogLog x / cutoffRoot x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x => √(cutoffLogLog x / cutoffLog x)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using (continuous_sqrt.tendsto 0).comp hba_zero
    apply h1.congr'
    filter_upwards [hb.eventually_gt_atTop 0, ha.eventually_gt_atTop 0] with x h1 h2
    dsimp [cutoffRoot]
    have hsq : √(cutoffLogLog x / cutoffLog x) = √(cutoffLogLog x) / √(cutoffLog x) := Real.sqrt_div h2.le (cutoffLog x)
    have hsq2 : √(cutoffLog x * cutoffLogLog x) = √(cutoffLog x) * √(cutoffLogLog x) := Real.sqrt_mul h1.le (cutoffLogLog x)
    rw [hsq, hsq2]
    have hsqa : √(cutoffLogLog x) * √(cutoffLogLog x) = cutoffLogLog x := mul_self_sqrt h2.le
    have hsqa_ne : √(cutoffLogLog x) ≠ 0 := (sqrt_pos.mpr h2).ne'
    have hsqb_ne : √(cutoffLog x) ≠ 0 := (sqrt_pos.mpr h1).ne'
    field_simp [hsqa_ne, hsqb_ne]
    nlinarith
  have hK_pos : 0 < 10 * C₀ + C_pp + 2 := by positivity
  -- Collect all eventual conditions on x
  have hev_t_big : ∀ᶠ x : ℕ in atTop,
      10000 * (10 * C₀ + C_pp + 2) ≤ √(cutoffRoot x) :=
    (tendsto_sqrt_atTop.comp ht).eventually_ge_atTop _
  have hev_a_big : ∀ᶠ x : ℕ in atTop,
      100000 * (10 * C₀ + C_pp + 2) ≤ cutoffLogLog x := ha.eventually_ge_atTop _
  have hev_b_big : ∀ᶠ x : ℕ in atTop, 100 ≤ cutoffLog x := hb.eventually_ge_atTop 100
  have hev_Y_big : ∀ᶠ x : ℕ in atTop, max (exp 8) 2000 ≤ smoothCutoff x := hY.eventually_ge_atTop _
  have hev_u_big : ∀ᶠ x : ℕ in atTop, 4 ≤ smoothU x := hu.eventually_ge_atTop 4
  have hev_a_div_t : ∀ᶠ x : ℕ in atTop, cutoffLogLog x / cutoffRoot x < cutoffConstant / 64 :=
    hlogb_div_t.eventually (eventually_lt_nhds (by linarith [div_pos hc_pos (by norm_num : (0 : ℝ) < 64)]))
  have hev_b_le_Y : ∀ᶠ x : ℕ in atTop, 100 * cutoffLog x ^ 2 ≤ smoothCutoff x := by
    filter_upwards [hev_a_div_t, hb.eventually_ge_atTop 100, ha.eventually_gt_atTop 0,
      ht.eventually_gt_atTop 0] with x hrat hbx hax htx
    have h4a : 4 * cutoffLogLog x ≤ cutoffConstant * cutoffRoot x := by
      rw [div_lt_iff₀ htx] at hrat
      linarith
    have hb4 : (cutoffLog x) ^ 4 ≤ smoothCutoff x := by
      have h1 : (cutoffLog x) ^ 4 = exp (4 * cutoffLogLog x) := by
        dsimp [cutoffLogLog]
        rw [show (4 : ℝ) * log (cutoffLog x) = (4 : ℕ) * log (cutoffLog x) by norm_num, exp_nat_mul, exp_log (by linarith)]
      rw [h1]
      exact exp_le_exp.mpr h4a
    calc
      100 * (cutoffLog x) ^ 2 ≤ (cutoffLog x) ^ 2 * (cutoffLog x) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (by nlinarith only [hbx, sq_nonneg (cutoffLog x - 50)]) (sq_nonneg _)
      _ = (cutoffLog x) ^ 4 := by ring
      _ ≤ smoothCutoff x := hb4
  filter_upwards [hev_t_big, hev_a_big, hev_b_big, hev_Y_big, hev_u_big, hev_a_div_t, hev_b_le_Y,
    eventually_ge_atTop (2 : ℕ)] with x htbig habig hbbig hYbig hubig hadivt hbY hx2
  exact factorTwoAtCutoff hC₀ hCpp_pos hCpp hθ htbig habig hbbig hYbig hubig hadivt hbY hx2

end HildebrandBootstrap

/-!
The quantitative prime number theorem is adapted from proofs/Erdos454.erdos_454.R1.H1.lean.
That file ports PrimeNumberTheoremAnd by Alex Kontorovich, Terence Tao and contributors,
at commit 2c476fa6441c607096d93c8fc7ac0a227a655dae, and the quantitative prime-counting
bridge by Rivka Lipkovitz at commit 38d5164065e85d6ef02d1c39253389da1ca64fff.
Both are released under Apache License 2.0.
The port includes part of Auxiliary.lean, copyright (c) 2024 Michael Stoll.
-/

section PNT_Support

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function

end PNT_Support

section PNT_Basic

open Filter Real

theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end PNT_Basic

section PNT_Auxiliary

namespace Complex

lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt ofReal 1 x :=
  HasDerivAt.ofReal_comp <| hasDerivAt_id x

lemma differentiableAt_ofReal (x : ℝ) : DifferentiableAt ℝ ofReal x :=
  (hasDerivAt_ofReal x).differentiableAt

end Complex

lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt

lemma deriv.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    deriv (fun x : ℝ ↦ e x) z = deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv

lemma DifferentiableAt.ofReal_comp {z : ℝ} {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z :=
  hf.hasDerivAt.ofReal_comp.differentiableAt

open Complex ContinuousLinearMap in
lemma HasDerivAt.of_hasDerivAt_ofReal_comp {z : ℝ} {f : ℝ → ℝ} {u : ℂ}
    (hf : HasDerivAt (fun y ↦ (f y : ℂ)) u z) :
    ∃ u' : ℝ, u = u' ∧ HasDerivAt f u' z := by
  lift u to ℝ
  · have H := (imCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt.deriv
    simp only [Function.comp_def, imCLM_apply, ofReal_im, deriv_const] at H
    rwa [eq_comm, comp_apply, imCLM_apply, toSpanSingleton_apply_one] at H
  refine ⟨u, rfl, ?_⟩
  convert! (reCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt
  rw [comp_apply, toSpanSingleton_apply_one, reCLM_apply, ofReal_re]

lemma DifferentiableAt.ofReal_comp_iff {z : ℝ} {f : ℝ → ℝ} :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z ↔ DifferentiableAt ℝ f z := by
  refine ⟨fun H ↦ ?_, ofReal_comp⟩
  obtain ⟨u, _, hu₂⟩ := H.hasDerivAt.of_hasDerivAt_ofReal_comp
  exact HasDerivAt.differentiableAt hu₂

lemma Differentiable.ofReal_comp_iff {f : ℝ → ℝ} :
    Differentiable ℝ (fun (y : ℝ) ↦ (f y : ℂ)) ↔ Differentiable ℝ f :=
  forall_congr' fun _ ↦ DifferentiableAt.ofReal_comp_iff

lemma deriv.ofReal_comp {z : ℝ} {f : ℝ → ℝ} :
    deriv (fun (y : ℝ) ↦ (f y : ℂ)) z = deriv f z := by
  by_cases hf : DifferentiableAt ℝ f z
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · have hf' := mt DifferentiableAt.ofReal_comp_iff.mp hf
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hf',
      Complex.ofReal_zero]

end PNT_Auxiliary

section PNT_ZetaConj

open scoped Complex ComplexConjugate

theorem deriv_conj_conj' (f : ℂ → ℂ) (p : ℂ) :
    deriv (fun z ↦ conj (f (conj z))) (conj p) = conj (deriv f p) := by
  trans deriv (conj ∘ f ∘ conj) (conj p)
  · rfl
  simp

theorem deriv_riemannZeta_conj (s : ℂ) :
    deriv riemannZeta (conj s) = conj (deriv riemannZeta s) := by
  simp [← deriv_conj_conj']

theorem intervalIntegral_conj {f : ℝ → ℂ} {a b : ℝ} :
    ∫ (x : ℝ) in a..b, conj (f x) = conj (∫ (x : ℝ) in a..b, f x) := by
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_conj, ← RCLike.conj_smul,
    ← intervalIntegral.intervalIntegral_eq_integral_uIoc]

end PNT_ZetaConj

section PNT_EulerMaclaurin

open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  have := aestronglyMeasurable_B1
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring

end PNT_EulerMaclaurin

section PNT_Fourier

open Complex

@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

end PNT_Fourier

section PNT_Rectangle

open Complex Set Topology

open scoped Interval

def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]

theorem Set.left_not_mem_uIoo {a b : ℝ} : a ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))

theorem Set.right_not_mem_uIoo {a b : ℝ} : b ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))

theorem Set.ne_left_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)

theorem Set.ne_right_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)

lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩

lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩

lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]

lemma mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩

end PNT_Rectangle

section PNT_ResidueCalcOnRectangles

open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im

theorem ContinuousOn.rectangleBorder_integrable (hf : ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩

theorem ContinuousOn.rectangleBorderIntegrable (hf : ContinuousOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w :=
  ContinuousOn.rectangleBorder_integrable (hf.mono (rectangleBorder_subset_rectangle z w))

theorem ContinuousOn.rectangleBorderNoPIntegrable
    (hf : ContinuousOn f (Rectangle z w \ {p})) (pNotOnBorder : p ∉ RectangleBorder z w) :
    RectangleBorderIntegrable f z w := by
  refine ContinuousOn.rectangleBorder_integrable (hf.mono (Set.subset_sdiff.mpr ?_))
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

variable [NormedSpace ℂ E]

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w

noncomputable def VerticalIntegral (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)

noncomputable abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * π * I)) • VerticalIntegral f σ

lemma verticalIntegral_split_three (a b : ℝ)
    (hf : Integrable (fun t : ℝ ↦ f (σ + t * I))) :
    VerticalIntegral f σ =
      I • (∫ t in Iic a, f (σ + t * I)) + VIntegral f σ a b +
      I • ∫ t in Ici b, f (σ + t * I) := by
  simp_rw [VerticalIntegral, VIntegral, ← smul_add]
  congr
  rw [← integral_Iic_sub_Iic hf.restrict hf.restrict, add_sub_cancel,
    integral_Iic_eq_integral_Iio, integral_Iio_add_Ici hf.restrict hf.restrict]

abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s

theorem existsDifferentiableOn_of_bddAbove [CompleteSpace E]
    {s : Set ℂ} {c : ℂ} (hc : s ∈ nhds c)
    (hd : HolomorphicOn f (s \ {c}))
    (hb : BddAbove (norm ∘ f '' (s \ {c}))) :
    ∃ (g : ℂ → E),
      HolomorphicOn g s ∧ Set.EqOn f g (s \ {c}) :=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove hc hd hb,
    fun z hz ↦ if h : z = c then (hz.2 h).elim
      else by simp [h]⟩

theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)

theorem RectangleIntegral_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_ <;> refine integral_congr fun t ht ↦ h ?_
  exacts [mapsTo_rectangleBorder_left_im z w ht, mapsTo_rectangleBorder_right_im z w ht,
    mapsTo_rectangleBorder_right_re z w ht, mapsTo_rectangleBorder_left_re z w ht]

theorem RectangleIntegral'_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleIntegral_congr h]

theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module

theorem HolomorphicOn.rectangleBorderIntegrable'
    (hf : HolomorphicOn f (Rectangle z w \ {p})) (hp : Rectangle z w ∈ nhds p) :
    RectangleBorderIntegrable f z w :=
  hf.continuousOn.rectangleBorderNoPIntegrable (not_mem_rectangleBorder_of_rectangle_mem_nhds hp)

theorem HolomorphicOn.rectangleBorderIntegrable (hf : HolomorphicOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w := hf.continuousOn.rectangleBorderIntegrable

theorem RectangleIntegral.translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]

theorem RectangleIntegral.translate' (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', RectangleIntegral.translate]

lemma Complex.inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring

lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]

lemma continuous_self_div_sq_add_sq (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)

lemma integral_self_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)

lemma integral_const_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring

lemma integral_const_div_self_add_im (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]

lemma integral_const_div_re_add_self (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]

lemma ResidueTheoremAtOrigin' {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * π * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf

theorem ResidueTheoremInRectangle
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate', RectangleIntegral']
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]

lemma ResidueTheoremOnRectangleWithSimplePole {f g : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (gHolo : HolomorphicOn g (Rectangle z w))
    (principalPart : Set.EqOn (f - fun s ↦ A / (s - p)) g (Rectangle z w \ {p})) :
    RectangleIntegral' f z w = A := by
  have hp := not_mem_rectangleBorder_of_rectangle_mem_nhds pInRectInterior
  have : Set.EqOn f (g + fun s ↦ A / (s - p)) (RectangleBorder z w) := fun s hs ↦ by
    rw [Pi.add_apply, ← principalPart ⟨rectangleBorder_subset_rectangle z w hs, by
      rintro rfl; exact hp hs⟩, Pi.sub_apply, sub_add_cancel]
  have t : HolomorphicOn (fun s ↦ A / (s - p)) (Rectangle z w \ {p}) := fun s hs ↦
    ((differentiableAt_const A).div (differentiableAt_id.sub_const p)
      (sub_ne_zero.mpr hs.2)).differentiableWithinAt
  rw [RectangleIntegral'_congr this, RectangleIntegral', RectangleBorderIntegrable.add
    gHolo.rectangleBorderIntegrable (t.rectangleBorderIntegrable' pInRectInterior), smul_add,
    gHolo.vanishesOnRectangle subset_rfl, smul_zero, zero_add]
  exact ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm pInRectInterior

lemma IsBigO_to_BddAbove {f : ℂ → ℂ} {p : ℂ}
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  obtain ⟨c, hc⟩ := f_near_p.bound
  obtain ⟨U, hU, hpU, h⟩ := mem_nhdsWithin.mp hc
  refine ⟨U, hU.mem_nhds hpU, c, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa using h hx

theorem BddAbove_on_rectangle_of_bdd_near {z w p : ℂ} {f : ℂ → ℂ}
    (f_cont : ContinuousOn f (Rectangle z w \ {p}))
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    BddAbove (norm ∘ f '' (Rectangle z w \ {p})) := by
  obtain ⟨V, hV, hb⟩ := IsBigO_to_BddAbove f_near_p
  obtain ⟨W, hWV, hW, hpW⟩ := mem_nhds_iff.mp hV
  have hK : IsCompact (Rectangle z w \ W) := (isCompact_uIcc.reProdIm isCompact_uIcc).diff hW
  refine ((hK.bddAbove_image (f_cont.norm.mono fun x hx ↦ ⟨hx.1, by rintro rfl; exact hx.2 hpW⟩)).union
    hb).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  by_cases h : x ∈ W
  exacts [Or.inr ⟨x, ⟨hWV h, hx.2⟩, rfl⟩, Or.inl ⟨x, ⟨hx.1, h⟩, rfl⟩]

theorem ResidueTheoremOnRectangleWithSimplePole' {f : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p}))
    (near_p : (f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = A := by
  have gHolo : HolomorphicOn (f - fun s ↦ A / (s - p)) (Rectangle z w \ {p}) :=
    fHolo.sub fun s hs ↦ DifferentiableWithinAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.mpr hs.2)
  obtain ⟨h, hHolo, hEq⟩ := existsDifferentiableOn_of_bddAbove pInRectInterior gHolo
    (BddAbove_on_rectangle_of_bdd_near gHolo.continuousOn near_p)
  exact ResidueTheoremOnRectangleWithSimplePole zRe_le_wRe zIm_le_wIm pInRectInterior hHolo hEq

end PNT_ResidueCalcOnRectangles
section PNT_ZetaBounds
open Complex Topology Filter Interval Set Asymptotics MeasureTheory
lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]
lemma one_div_cpow_eq_cpow_neg (x s : ℂ) : 1 / x ^ s = x ^ (-s) := by
  convert div_cpow_eq_cpow_neg 1 x s using 1; simp
lemma div_rpow_eq_rpow_neg (a x s : ℝ) (hx : 0 ≤ x) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, Real.rpow_neg hx]
lemma div_rpow_neg_eq_rpow_div {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (-s) / y ^ (-s) = (y / x) ^ s := by
  rw [div_eq_mul_inv, Real.rpow_neg hx, Real.rpow_neg hy, Real.div_rpow hy hx]; field_simp
lemma div_rpow_eq_rpow_div_neg {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ s / y ^ s = (y / x) ^ (-s) := by
  convert div_rpow_neg_eq_rpow_div (s := -s) hx hy using 1; simp only [neg_neg]
theorem analyticAt_riemannZeta {s : ℂ} (s_ne_one : s ≠ 1) :
  AnalyticAt ℂ riemannZeta s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [eventually_ne_nhds s_ne_one] with z hz using differentiableAt_riemannZeta hz
theorem differentiableAt_deriv_riemannZeta {s : ℂ} (s_ne_one : s ≠ 1) :
    DifferentiableAt ℂ (deriv riemannZeta) s := by
  exact (analyticAt_riemannZeta s_ne_one).deriv.differentiableAt
theorem ResidueMult {f g : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (g_holc : HolomorphicOn g U) (U_in_nhds : U ∈ 𝓝 p) {A : ℂ}
    (f_near_p : (f - (fun s ↦ A * (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    (f * g - (fun s ↦ A * g p * (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have : (f * g - fun s ↦ A * g p * (s - p)⁻¹)
      = (f - A • fun s ↦ (s - p)⁻¹) * g + fun s ↦ (A * (g s - g p) / (s - p)) := by
    ext; simp; ring
  rw[this]
  have p_in_U : p ∈ U := mem_of_mem_nhds U_in_nhds
  refine Asymptotics.IsBigO.add ?_ ?_
  · rw[← mul_one (1 : ℂ → ℂ)]
    refine Asymptotics.IsBigO.mul f_near_p ?_
    have g_cont : ContinuousAt g p := by
      exact (g_holc.continuousOn.continuousWithinAt p_in_U).continuousAt U_in_nhds
    have := g_cont.norm.isBoundedUnder_le.isBigO_one ℂ
    exact IsBigO.mono this inf_le_left
  ·
    suffices (fun s ↦ A * ((s - p)⁻¹ * (g s - g p))) =O[𝓝[≠] p] 1 by
      convert! this using 2
      rw[div_eq_mul_inv]
      ring
    apply Asymptotics.IsBigO.const_mul_left
    have g_diff : HasDerivAt g (deriv g p) p :=
        (DifferentiableOn.differentiableAt g_holc U_in_nhds).hasDerivAt
    rw [hasDerivAt_iff_isLittleO] at g_diff
    apply Asymptotics.IsLittleO.isBigO at g_diff
    have : (fun x' ↦ deriv g p * (x' - p)) =O[𝓝 p] fun x' ↦ x' - p := by
      apply Asymptotics.IsBigO.const_mul_left
      exact Asymptotics.isBigO_refl (fun x ↦ x - p) (𝓝 p)
    have h1 := g_diff.add this
    have h2 : (fun x ↦ g x - g p) =O[𝓝 p] fun x' ↦ x' - p := by
      convert! h1 using 2
      simp
      ring
    refine (Asymptotics.isBigO_mul_iff_isBigO_div ?_).mpr ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [mem_compl_iff, mem_singleton_iff] at hx
      exact inv_ne_zero (sub_ne_zero.mpr hx)
    · simp only [div_inv_eq_mul]
      refine Asymptotics.IsBigO.mono ?_ inf_le_left
      simpa
lemma zetaExt : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 = 1 ∧
    ∀ s, s ≠ 1 → riemannZeta s = g s / (s - 1) := by
  classical
  set g := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1
  have hd (w : ℂ) (hw : w ≠ 1) : DifferentiableAt ℂ g w :=
    ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw)).congr_of_eventuallyEq
      (by filter_upwards [eventually_ne_nhds hw] with x hx; simp [g, hx])
  refine ⟨g, fun w ↦ ?_, by simp [g], fun s hs ↦ ?_⟩
  · rcases eq_or_ne w 1 with rfl | hw
    · exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        (eventually_nhdsWithin_of_forall hd) (continuousAt_update_same.mpr riemannZeta_residue_one)).differentiableAt
    · exact hd w hw
  · simp [g, hs, sub_ne_zero.mpr hs]
theorem riemannZetaLogDerivResidueBigO :
    (-deriv riemannZeta / riemannZeta - fun z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
  obtain ⟨g, hg, g1, hζ⟩ := zetaExt
  have h0 : g 1 ≠ 0 := by simp [g1]
  refine (((((hg.analyticAt 1).deriv.continuousAt.div (hg 1).continuousAt h0).neg).norm.isBoundedUnder_le.isBigO_one ℂ).mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hg 1).continuousAt.eventually_ne h0)] with z hz hgz
  have hz : z ≠ 1 := hz
  have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have e : riemannZeta =ᶠ[𝓝 z] g / fun w ↦ w - 1 := by
    filter_upwards [eventually_ne_nhds hz] with w hw using hζ w hw
  simp only [Pi.sub_apply, Pi.div_apply, Pi.neg_apply, e.deriv_eq, hζ z hz]
  rw [((hg z).hasDerivAt.div ((hasDerivAt_id' z).sub_const 1) hz').deriv]
  field_simp
  ring
noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)
lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : riemannZeta0 N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring
lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])
lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]
lemma sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring
lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]
lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx
lemma ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])
lemma ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf
lemma ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx
lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
  convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf
lemma ZetaSum_aux1_1' {a b x : ℝ} (apos : 0 < a) (hx : x ∈ Icc a b) : 0 < x :=
  lt_of_lt_of_le apos hx.1
lemma ZetaSum_aux1_1 {a b x : ℝ} (apos : 0 < a) (a_lt_b : a < b) (hx : x ∈ [[a, b]]) : 0 < x :=
  lt_of_lt_of_le apos (uIcc_of_le a_lt_b.le ▸ hx).1
lemma ZetaSum_aux1_2 {a b : ℝ} {c : ℝ} (apos : 0 < a) (a_lt_b : a < b)
    (h : c ≠ 0 ∧ 0 ∉ [[a, b]]) :
    ∫ (x : ℝ) in a..b, 1 / x ^ (c+1) = (a ^ (-c) - b ^ (-c)) / c := by
  rw [(by ring : (a ^ (-c) - b ^ (-c)) / c = (b ^ (-c) - a ^ (-c)) / (-c))]
  have := integral_rpow (a := a) (b := b) (r := -c-1) (Or.inr ⟨by simp [h.1], h.2⟩)
  simp only [sub_add_cancel] at this
  rw [← this]
  apply intervalIntegral.integral_congr
  intro x hx
  have : 0 ≤ x := (ZetaSum_aux1_1 apos a_lt_b hx).le
  simp [div_rpow_eq_rpow_neg _ _ _ this, sub_eq_add_neg, add_comm]
lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩
lemma ZetaSum_aux1_4' (x : ℝ) (hx : 0 < x) (s : ℂ) :
      ‖(⌊x⌋ + 1 / 2 - (x : ℝ)) / (x : ℂ) ^ (s + 1)‖ =
      ‖⌊x⌋ + 1 / 2 - x‖ / x ^ ((s + 1).re) := by
  simp_rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← norm_real]
  simp
lemma ZetaSum_aux1_4 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} :
  ∫ (x : ℝ) in a..b, ‖(↑⌊x⌋ + (1 : ℝ) / 2 - ↑x) / (x : ℂ) ^ (s + 1)‖ =
    ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s + 1).re := by
  apply intervalIntegral.integral_congr
  exact fun x hx ↦ ZetaSum_aux1_4' x (ZetaSum_aux1_1 apos a_lt_b hx) s
lemma ZetaSum_aux1_5a {a b : ℝ} (apos : 0 < a) {s : ℂ} (x : ℝ)
  (h : x ∈ Icc a b) : |↑⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤ 1 / x ^ (s.re + 1) := by
  apply div_le_div_of_nonneg_right _ _
  · exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
  · apply Real.rpow_nonneg <| le_of_lt (ZetaSum_aux1_1' apos h)
lemma ZetaSum_aux1_5b {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ 1 / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  refine continuousOn_const.div ?_ ?_ |>.intervalIntegrable_of_Icc (le_of_lt a_lt_b)
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt <| ZetaSum_aux1_1' apos hx)
  · exact fun x hx h ↦ by rw [Real.rpow_eq_zero] at h <;> linarith [ZetaSum_aux1_1' apos hx]
lemma measurable_floor_add_half_sub : Measurable fun (u : ℝ) ↦ ↑⌊u⌋ + 1 / 2 - u := by
  refine Measurable.add ?_ measurable_const |>.sub measurable_id
  exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor
lemma ZetaSum_aux1_5c {a b : ℝ} {s : ℂ} :
    let g : ℝ → ℝ := fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1);
    AEStronglyMeasurable g
      (Measure.restrict volume (Ι a b)) := by
  intro
  refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
  exact _root_.continuous_abs.measurable.comp measurable_floor_add_half_sub
lemma ZetaSum_aux1_5d {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  set g : ℝ → ℝ := (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1))
  apply ZetaSum_aux1_5b apos a_lt_b σpos |>.mono_fun ZetaSum_aux1_5c ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, one_div, norm_inv, abs_div, _root_.abs_abs]
  conv => rw [div_eq_mul_inv, ← one_div]; rhs; rw [← one_mul |x ^ (s.re + 1)|⁻¹]
  refine mul_le_mul ?_ (le_refl _) (by simp) <| by norm_num
  exact le_trans (ZetaSum_aux1_3 x) <| by norm_num
lemma ZetaSum_aux1_5 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤
    ∫ (x : ℝ) in a..b, 1 / x ^ (s.re + 1) := by
  apply intervalIntegral.integral_mono_on (le_of_lt a_lt_b) ?_ ?_
  · exact ZetaSum_aux1_5a apos
  · exact ZetaSum_aux1_5d apos a_lt_b σpos
  · exact ZetaSum_aux1_5b apos a_lt_b σpos
lemma ZetaBnd_aux1a {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
    ∫ x in a..b, ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤
      (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
  calc
    _ = ∫ x in a..b, |(⌊x⌋ + 1 / 2 - x)| / x ^ (s+1).re := ZetaSum_aux1_4 apos a_lt_b
    _ ≤ ∫ x in a..b, 1 / x ^ (s.re + 1) := ZetaSum_aux1_5 apos a_lt_b σpos
    _ = (a ^ (-s.re) - b ^ (-s.re)) / s.re := ?_
  refine ZetaSum_aux1_2 (c := s.re) apos a_lt_b ⟨ne_of_gt σpos, ?_⟩
  exact fun h ↦ (lt_self_iff_false 0).mp <| ZetaSum_aux1_1 apos a_lt_b h
lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega
lemma Finset.Icc_eq_Ico (M N : ℕ) : Finset.Icc N M = Finset.Ico N (M + 1) := by
  ext a; simp only [Finset.mem_Icc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega
lemma finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith
lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]
lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3
lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]
lemma integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor
lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop
lemma ZetaBnd_aux1b (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (σpos : 0 < σ) :
    ‖∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ N ^ (-σ) / σ := by
  apply le_trans (by apply norm_integral_le_integral_norm)
  apply le_of_tendsto (x := atTop (α := ℝ)) (f := fun (t : ℝ) ↦ ∫ (x : ℝ) in N..t,
    ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) ?_ ?_
  · apply intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id)
      (f := fun (x : ℝ) ↦ ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) N ?_ ?_ |>.congr' ?_
    · filter_upwards [Filter.mem_atTop ((N : ℝ))]
      intro u hu
      simp only [id_eq, intervalIntegral.integral_of_le hu, norm_div]
      apply setIntegral_congr_fun (by simp)
      intro x hx; beta_reduce
      iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
      simp
    · apply IntegrableOn.integrable ?_ |>.norm
      convert! integrableOn_of_Zeta0_fun (s := σ + t * I) Npos (by simp [σpos]) using 1
      simp_rw [div_eq_mul_inv, cpow_neg]
    · exact fun ⦃_⦄ a ↦ a
  · filter_upwards [mem_atTop (N + 1 : ℝ)] with t ht
    have : (N ^ (-σ) - t ^ (-σ)) / σ ≤ N ^ (-σ) / σ :=
      div_le_div_iff_of_pos_right σpos |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
    apply le_trans ?_ this
    convert! ZetaBnd_aux1a (a := N) (b := t) (by positivity) (by linarith) ?_ <;> simp [σpos]
lemma ZetaBnd_aux1 (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (hσ : σ ∈ Ioc 0 2) (ht : 2 ≤ |t|) :
    ‖(σ + t * I) * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ 2 * |t| * N ^ (-σ) / σ := by
  rw [norm_mul, mul_div_assoc]
  rw [Set.mem_Ioc] at hσ
  apply mul_le_mul ?_ (ZetaBnd_aux1b N Npos hσ.1) (norm_nonneg _) (by positivity)
  refine le_trans (by apply norm_add_le) ?_
  simp only [Complex.norm_of_nonneg hσ.1.le, Complex.norm_mul, norm_real, Real.norm_eq_abs, norm_I,
    mul_one]
  linarith [hσ.2]
lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)
lemma integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1
lemma integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x; simp only [← Complex.norm_real]; simp
lemma hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_ofPred_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring_nf
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf
noncomputable def ζ₀' (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))
lemma HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]
lemma HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * Real.log N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero
lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt (riemannZeta0 N) (ζ₀' N s) s := by
  unfold riemannZeta0 ζ₀'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1
lemma HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
    HolomorphicOn (riemannZeta0 N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt
lemma HolomorphicOn_riemannZeta :
    HolomorphicOn riemannZeta {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_ofPred_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt
lemma Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    riemannZeta0 N s = riemannZeta s := by
  let f := riemannZeta
  let g := riemannZeta0 N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, ofPred_subset_ofPred, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    have e : U = {z : ℂ | 1 < z.re} ∪ {z | 0 < z.re} ∩ {z | 0 < z.im} ∪ {z | 0 < z.re} ∩ {z | z.im < 0}
        ∪ {z | 0 < z.re} ∩ {z | z.re < 1} := by
      ext z
      simp only [U, mem_union, mem_inter_iff, mem_ofPred_eq, ne_eq, Complex.ext_iff, one_re, one_im]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy z.re 1 with h | h | h
        · exact Or.inr ⟨h2, h⟩
        · rcases lt_trichotomy z.im 0 with h' | h' | h'
          · exact Or.inl (Or.inr ⟨h2, h'⟩)
          · exact absurd ⟨h, h'⟩ h1
          · exact Or.inl (Or.inl (Or.inr ⟨h2, h'⟩))
        · exact Or.inl (Or.inl (Or.inl h))
      · rintro (((h | h) | h) | h)
        · exact ⟨fun e ↦ by linarith [e.1], by linarith⟩
        · exact ⟨fun e ↦ by linarith [e.2, h.2], h.1⟩
        · exact ⟨fun e ↦ by linarith [e.2, h.2], h.1⟩
        · exact ⟨fun e ↦ by linarith [e.1, h.2], h.1⟩
    rw [e]
    exact (((convex_halfSpace_re_gt 1).isPreconnected.union (2 + I) (by norm_num) (by norm_num)
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected).union (2 - I)
      (by norm_num) (by norm_num) ((convex_halfSpace_re_gt 0).inter
      (convex_halfSpace_im_lt 0)).isPreconnected).union (1 / 2 + I) (by norm_num) (by norm_num)
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [ofPred_subset_ofPred, imp_self, forall_const, mem_ofPred_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast
lemma DerivZeta0EqDerivZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re)
    (s_ne_one : s ≠ 1) :
    deriv (riemannZeta0 N) s = deriv riemannZeta s := by
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have {x : ℂ} (hx : x ∈ U) : riemannZeta0 N x = riemannZeta x := by
    simp only [mem_ofPred_eq, U] at hx; exact Zeta0EqZeta (N := N) N_pos hx.2 hx.1
  refine deriv_eqOn isOpen_aux ?_ (by simp [s_ne_one, reS_pos])
  intro x hx
  have hζ := HolomorphicOn_riemannZeta.mono (by aesop)|>.hasDerivAt (s := U) <|
    isOpen_aux.mem_nhds hx
  exact hζ.hasDerivWithinAt.congr (fun y hy ↦ this hy) (this hx)
lemma le_trans₄ {α : Type*} [Preorder α] {a b c d : α} : a ≤ b → b ≤ c → c ≤ d → a ≤ d :=
  fun hab hbc hcd ↦ le_trans (le_trans hab hbc) hcd
lemma lt_trans₄ {α : Type*} [Preorder α] {a b c d : α} : a < b → b < c → c < d → a < d :=
  fun hab hbc hcd ↦ lt_trans (lt_trans hab hbc) hcd
lemma norm_add₅_le {E : Type*} [SeminormedAddGroup E] (a : E) (b : E) (c : E) (d : E) (e : E) :
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  apply le_trans <| norm_add_le (a + b + c + d) e
  simp only [add_le_add_iff_right]; apply norm_add₄_le
lemma norm_add₆_le {E : Type*} [SeminormedAddGroup E] (a : E) (b : E) (c : E) (d : E) (e : E)
    (f : E) :
    ‖a + b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  apply le_trans <| norm_add_le (a + b + c + d + e) f
  simp only [add_le_add_iff_right]; apply norm_add₅_le
lemma mul_le_mul₃ {α : Type*} {a b c d e f : α} [MulZeroClass α] [Preorder α] [PosMulMono α]
    [MulPosMono α] (h₁ : a ≤ b) (h₂ : c ≤ d) (h₃ : e ≤ f) (c0 : 0 ≤ c) (b0 : 0 ≤ b)
    (e0 : 0 ≤ e) : a * c * e ≤ b * d * f := by
  apply mul_le_mul (mul_le_mul h₁ h₂ c0 b0) h₃ e0 <| mul_nonneg b0 <| le_trans c0 h₂
lemma ZetaBnd_aux2 {n : ℕ} {t A σ : ℝ} (Apos : 0 < A) (σpos : 0 < σ) (n_le_t : n ≤ |t|)
    (σ_ge : (1 : ℝ) - A / Real.log |t| ≤ σ) :
    ‖(n : ℂ) ^ (-(σ + t * I))‖ ≤ (n : ℝ)⁻¹ * Real.exp A := by
  set s := σ + t * I
  by_cases n0 : n = 0
  · simp_rw [n0, CharP.cast_eq_zero, inv_zero, zero_mul]
    rw [Complex.zero_cpow ?_]
    · simp
    · exact fun h ↦ σpos.ne' <| zero_eq_neg.mp <| zero_re ▸ h ▸ (by simp [s])
  have n_gt_0 : 0 < n := Nat.pos_of_ne_zero n0
  have n_gt_0' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n_gt_0
  have n_ge_1 : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr <| Nat.succ_le_of_lt n_gt_0
  calc
    _ = |((n : ℝ) ^ (-σ))| := ?_
    _ ≤ Real.exp (Real.log n * -σ) := Real.abs_rpow_le_exp_log_mul (n : ℝ) (-σ)
    _ ≤ Real.exp (Real.log n *  -(1 - A / Real.log t)) := ?_
    _ ≤ Real.exp (- Real.log n + A) := Real.exp_le_exp_of_le ?_
    _ ≤ _ := by rw [Real.exp_add, Real.exp_neg, Real.exp_log n_gt_0']
  · have : ‖(n : ℂ) ^ (-s)‖ = n ^ (-s.re) := norm_cpow_eq_rpow_re_of_pos n_gt_0' (-s)
    rw [this, abs_eq_self.mpr <| Real.rpow_nonneg n_gt_0'.le _]; simp [s]
  · apply Real.exp_le_exp_of_le <| mul_le_mul_of_nonneg_left _ <| Real.log_nonneg n_ge_1
    rw [neg_sub, neg_le_sub_iff_le_add, add_comm, ← Real.log_abs]; linarith
  · simp only [neg_sub, le_neg_add_iff_add_le]
    ring_nf
    conv => rw [mul_comm, ← mul_assoc, ← Real.log_abs]; rhs; rw [← one_mul A]
    gcongr
    by_cases ht1 : |t| = 1
    · simp [ht1]
    apply (inv_mul_le_iff₀ ?_).mpr
    · convert! Real.log_le_log n_gt_0' n_le_t using 1; rw [mul_one]
    · exact Real.log_pos <| lt_of_le_of_ne (le_trans n_ge_1 n_le_t) <| fun t ↦ ht1 (t.symm)
lemma logt_gt_one {t : ℝ} (t_ge : 3 ≤ t) : 1 < Real.log t :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
lemma UpperBnd_aux {A σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) (t_gt : 3 < |t|)
    (σ_ge : 1 - A / Real.log |t| ≤ σ) :
    let N := ⌊|t|⌋₊;
    0 < N ∧ N ≤ |t| ∧ 1 < Real.log |t| ∧ 1 - A < σ ∧ 0 < σ ∧ σ + t * I ≠ 1 := by
  intro N
  have Npos : 0 < N := Nat.floor_pos.mpr (by linarith)
  have N_le_t : N ≤ |t| := Nat.floor_le <| abs_nonneg _
  have logt_gt := logt_gt_one t_gt.le
  have σ_gt : 1 - A < σ := by
    apply lt_of_lt_of_le ((sub_lt_sub_iff_left (a := 1)).mpr ?_) σ_ge
    exact (div_lt_iff₀ (by linarith)).mpr <| lt_mul_right hA.1 logt_gt
  refine ⟨Npos, N_le_t, logt_gt, σ_gt, by linarith [hA.2], ?_⟩
  contrapose! t_gt
  simp only [Complex.ext_iff, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, one_re, add_im, mul_im, zero_add, one_im] at t_gt
  norm_num [t_gt.2]
lemma UpperBnd_aux2 {A σ t : ℝ} (t_ge : 3 < |t|) (σ_ge : 1 - A / Real.log |t| ≤ σ) :
      |t| ^ (1 - σ) ≤ Real.exp A := by
  have : |t| ^ (1 - σ) ≤ |t| ^ (A / Real.log |t|) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  apply le_trans this ?_
  conv => lhs; lhs; rw [← Real.exp_log (by linarith : 0 < |t|)]
  rw [div_eq_mul_inv, Real.rpow_mul (by positivity), ← Real.exp_mul, ← Real.exp_mul, mul_comm,
    ← mul_assoc, inv_mul_cancel₀, one_mul]
  apply Real.log_ne_zero.mpr; split_ands <;> linarith
lemma riemannZeta0_zero_aux (N : ℕ) (Npos : 0 < N) :
    ∑ x ∈ Finset.Ico 0 N, ((x : ℝ))⁻¹ = ∑ x ∈ Finset.Ico 1 N, ((x : ℝ))⁻¹ := by
  have : Finset.Ico 1 N ⊆ Finset.Ico 0 N := by
    intro x hx
    simp only [Finset.mem_Ico, Nat.Ico_zero_eq_range, Finset.mem_range] at hx ⊢
    exact hx.2
  rw [← Finset.sum_sdiff (s₁ := Finset.Ico 1 N) (s₂ := Finset.Ico 0 N) this]
  have : Finset.Ico 0 N \ Finset.Ico 1 N = Finset.range 1 := by
    ext a
    simp only [Nat.Ico_zero_eq_range, Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico, not_and,
      not_lt, Finset.range_one, Finset.mem_singleton]
    exact ⟨fun _ ↦ by omega, fun ha ↦ ⟨by simp [ha, Npos], by omega⟩⟩
  rw [this]; simp
lemma UpperBnd_aux3 {A C σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2))
    (σ_ge : 1 - A / Real.log |t| ≤ σ) (t_gt : 3 < |t|) (hC : 2 ≤ C) : let N := ⌊|t|⌋₊;
    ‖∑ n ∈ Finset.range (N + 1), (n : ℂ) ^ (-(σ + t * I))‖ ≤
      Real.exp A * C * Real.log |t| := by
  intro N
  obtain ⟨Npos, N_le_t, _, _, σPos, _⟩ := UpperBnd_aux hA t_gt σ_ge
  have logt_gt := logt_gt_one t_gt.le
  have (n : ℕ) (hn : n ∈ Finset.range (N + 1)) := ZetaBnd_aux2 (n := n) hA.1 σPos ?_ σ_ge
  · replace := norm_sum_le_of_le (Finset.range (N + 1)) this
    rw [← Finset.sum_mul, mul_comm _ (Real.exp A)] at this
    rw [mul_assoc]
    apply le_trans this <| (mul_le_mul_iff_right₀ A.exp_pos).mpr ?_
    have : 1 + Real.log (N : ℝ) ≤ C * Real.log |t| := by
      by_cases hN : N = 1
      · simp only [hN, Nat.cast_one, Real.log_one, add_zero]
        have : 2 * 1 ≤ C * Real.log |t| := mul_le_mul hC logt_gt.le (by linarith) (by linarith)
        linarith
      · rw [(by ring : C * Real.log |t| = Real.log |t| + (C - 1) * Real.log |t|),
          ← one_mul <| Real.log (N: ℝ)]
        apply add_le_add logt_gt.le
        refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
        exact Real.log_le_log (by positivity) N_le_t
    refine le_trans ?_ this
    convert! harmonic_eq_sum_Icc ▸ harmonic_le_one_add_log N
    · simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.range_eq_Ico]
      rw [riemannZeta0_zero_aux (N + 1) (by linarith)]; congr! 1
  · simp only [Finset.mem_range] at hn
    linarith [(by exact_mod_cast (by omega : n ≤ N) : (n : ℝ) ≤ N)]
lemma Nat.self_div_floor_bound {t : ℝ} (t_ge : 1 ≤ |t|) : let N := ⌊|t|⌋₊;
    (|t| / N) ∈ Icc 1 2 := by
  intro N
  have Npos : 0 < N := Nat.floor_pos.mpr (by linarith)
  have N_le_t : N ≤ |t| := Nat.floor_le <| abs_nonneg _
  constructor
  · apply le_div_iff₀ (by simp [Npos]) |>.mpr; simp [N_le_t]
  · apply div_le_iff₀ (by positivity) |>.mpr
    suffices |t| < N + 1 by linarith [(by exact_mod_cast (by omega) : 1 ≤ (N : ℝ))]
    apply Nat.lt_floor_add_one
lemma UpperBnd_aux5 {σ t : ℝ} (t_ge : 3 < |t|) (σ_le : σ ≤ 2) : (|t| / ⌊|t|⌋₊) ^ σ ≤ 4 := by
  obtain ⟨h₁, h₂⟩ := Nat.self_div_floor_bound (by linarith)
  calc _ ≤ ((|t| / ↑⌊|t|⌋₊) ^ (2 : ℝ)) := by gcongr
       _ ≤ (2 : ℝ) ^ (2 : ℝ) := by gcongr
       _ = 4 := by norm_num
lemma UpperBnd_aux6 {σ t : ℝ} (t_ge : 3 < |t|) (hσ : σ ∈ Ioc (1 / 2) 2)
    (neOne : σ + t * I ≠ 1) (Npos : 0 < ⌊|t|⌋₊) (N_le_t : ⌊|t|⌋₊ ≤ |t|) :
    ⌊|t|⌋₊ ^ (1 - σ) / ‖1 - (σ + t * I)‖ ≤ |t| ^ (1 - σ) * 2 ∧
    ⌊|t|⌋₊ ^ (-σ) / 2 ≤ |t| ^ (1 - σ) ∧ ⌊|t|⌋₊ ^ (-σ) / σ ≤ 8 * |t| ^ (-σ) := by
  have bnd := UpperBnd_aux5 t_ge hσ.2
  have bnd' : (|t| / ⌊|t|⌋₊) ^ σ ≤ 2 * |t| := by linarith
  split_ands
  · apply (div_le_iff₀ <| norm_pos_iff.mpr <| sub_ne_zero_of_ne neOne.symm).mpr
    conv => rw [mul_assoc]; rhs; rw [mul_comm]
    apply (div_le_iff₀ <| Real.rpow_pos_of_pos (by linarith) _).mp
    rw [div_rpow_eq_rpow_div_neg (by positivity) (by positivity), neg_sub]
    refine le_trans₄ ?_ bnd' ?_
    · exact Real.rpow_le_rpow_of_exponent_le (one_le_div (by positivity) |>.mpr N_le_t) (by simp)
    · apply (mul_le_mul_iff_right₀ (by norm_num)).mpr; simpa using abs_im_le_norm (1 - (σ + t * I))
  · apply div_le_iff₀ (by norm_num) |>.mpr
    rw [Real.rpow_sub (by linarith), Real.rpow_one, div_mul_eq_mul_div, mul_comm]
    apply div_le_iff₀ (by positivity) |>.mp
    convert! bnd' using 1
    rw [← Real.rpow_neg (by linarith), div_rpow_neg_eq_rpow_div (by positivity) (by positivity)]
  · apply div_le_iff₀ (by linarith [hσ.1]) |>.mpr
    rw [mul_assoc, mul_comm, mul_assoc]
    apply div_le_iff₀' (by positivity) |>.mp
    apply le_trans ?_ (by linarith [hσ.1] : 4 ≤ σ * 8)
    convert! bnd using 1; exact div_rpow_neg_eq_rpow_div (by positivity) (by positivity)
lemma ZetaUpperBnd' {A σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) (t_gt : 3 < |t|)
    (hσ : σ ∈ Icc (1 - A / Real.log |t|) 2) :
    let C := Real.exp A * (5 + 8 * 2);
    let N := ⌊|t|⌋₊;
    let s := σ + t * I;
    ‖∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s‖ + ‖(N : ℂ) ^ (1 - s) / (1 - s)‖
    + ‖(N : ℂ) ^ (-s) / 2‖
    + ‖s * ∫ (x : ℝ) in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖
    ≤ C * Real.log |t| := by
  intros C N s
  obtain ⟨Npos, N_le_t, logt_gt, σ_gt, σPos, neOne⟩ := UpperBnd_aux hA t_gt hσ.1
  replace σ_gt : 1 / 2 < σ := by linarith [hA.2]
  calc
    _ ≤ Real.exp A * 2 * Real.log |t| + ‖N ^ (1 - s) / (1 - s)‖ + ‖(N : ℂ) ^ (-s) / 2‖ +
      ‖s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ := ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + ‖N ^ (1 - s) / (1 - s)‖ + ‖(N : ℂ) ^ (-s) / 2‖ +
      2 * |t| * N ^ (-σ) / σ  := ?_
    _ = Real.exp A * 2 * Real.log |t| + N ^ (1 - σ) / ‖(1 - s)‖ + N ^ (-σ) / 2 +
      2 * |t| * N ^ (-σ) / σ  := ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + |t| ^ (1 - σ) * 2 +
        |t| ^ (1 - σ) + 2 * |t| * (8 * |t| ^ (-σ)) := ?_
    _ = Real.exp A * 2 * Real.log |t| + (3 + 8 * 2) * |t| ^ (1 - σ) := ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + (3 + 8 * 2) * Real.exp A * 1 := ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + (3 + 8 * 2) * Real.exp A * Real.log |t| := ?_
    _ = _ := by ring
  · simp only [add_le_add_iff_right, one_div_cpow_eq_cpow_neg]
    convert UpperBnd_aux3 (C := 2) hA hσ.1 t_gt le_rfl using 1
  · simp only [add_le_add_iff_left]; exact ZetaBnd_aux1 N (by linarith) ⟨σPos, hσ.2⟩ (by linarith)
  · simp only [norm_div, RCLike.norm_ofNat, s]
    congr <;> (convert norm_natCast_cpow_of_pos Npos _; simp)
  · have ⟨h₁, h₂, h₃⟩ := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t
    gcongr
    rw [mul_div_assoc]
    gcongr
  · ring_nf; conv => lhs; rhs; lhs; rw [mul_comm |t|]
    rw [← Real.rpow_add_one (by positivity)]; ring_nf
  · simp only [Real.log_abs, add_le_add_iff_left, mul_one]
    exact mul_le_mul_iff_right₀ (by positivity) |>.mpr <| UpperBnd_aux2 t_gt hσ.1
  · simp only [add_le_add_iff_left]
    apply mul_le_mul_iff_right₀ (by norm_num [Real.exp_pos]) |>.mpr <| logt_gt.le
lemma ZetaUpperBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Icc (1 - A / Real.log |t|) 2), ‖riemannZeta (σ + t * I)‖ ≤ C * Real.log |t| := by
  let A := (1 / 2 : ℝ)
  let C := Real.exp A * (5 + 8 * 2)
  refine ⟨A, ⟨by norm_num, by norm_num⟩, C, (by positivity), ?_⟩
  intro σ t t_gt ⟨σ_ge, σ_le⟩
  obtain ⟨Npos, _, _, _, σPos, neOne⟩ := UpperBnd_aux ⟨by norm_num, by norm_num⟩ t_gt σ_ge
  rw [← Zeta0EqZeta Npos (by simp [σPos]) neOne]
  apply le_trans (by apply norm_add₄_le) ?_
  convert! ZetaUpperBnd' ⟨by norm_num, le_rfl⟩ t_gt ⟨σ_ge, σ_le⟩ using 1; simp
lemma norm_complex_log_ofNat (n : ℕ) : ‖(n : ℂ).log‖ = (n : ℝ).log := by
  have := Complex.ofReal_log (x := (n : ℝ)) (Nat.cast_nonneg n)
  rw [(by simp : ((n : ℝ) : ℂ) = (n : ℂ))] at this
  rw [← this, Complex.norm_of_nonneg]
  exact Real.log_natCast_nonneg n
lemma Finset.Icc0_eq (N : ℕ) : Finset.Icc 0 N = {0} ∪ Finset.Icc 1 N := by
  refine Finset.ext_iff.mpr ?_
  intro a
  cases a
  · simp only [Finset.mem_Icc, le_refl, zero_le, and_self, Finset.mem_union, Finset.mem_singleton,
    nonpos_iff_eq_zero, one_ne_zero, and_true, or_false]
  · simp only [Finset.mem_Icc, le_add_iff_nonneg_left, zero_le, true_and, Finset.mem_union,
    Finset.mem_singleton, add_eq_zero, one_ne_zero, and_false, false_or]
lemma harmonic_eq_sum_Icc0_aux (N : ℕ) :
    ∑ i ∈ Finset.Icc 0 N, (i : ℝ)⁻¹ = ∑ i ∈ Finset.Icc 1 N, (i : ℝ)⁻¹ := by
  rw [Finset.Icc0_eq, Finset.sum_union]
  · simp only [Finset.sum_singleton, CharP.cast_eq_zero, inv_zero, zero_add]
  · simp only [Finset.disjoint_singleton_left, Finset.mem_Icc, nonpos_iff_eq_zero, one_ne_zero,
    zero_le, and_true, not_false_eq_true]
lemma harmonic_eq_sum_Icc0 (N : ℕ) : ∑ i ∈ Finset.Icc 0 N, (i : ℝ)⁻¹ = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc0_aux, harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
lemma DerivUpperBnd_aux1 {A C σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2))
    (σ_ge : 1 - A / Real.log |t| ≤ σ) (t_gt : 3 < |t|) (hC : 2 ≤ C) : let N := ⌊|t|⌋₊;
    ‖∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ (σ + t * I) * (Real.log n)‖
      ≤ Real.exp A * C * (Real.log |t|) ^ 2 := by
  intro N
  obtain ⟨Npos, N_le_t, _, _, σPos, _⟩ := UpperBnd_aux hA t_gt σ_ge
  have logt_gt := logt_gt_one t_gt.le
  have logN_pos : 0 ≤ Real.log N := Real.log_nonneg (by norm_cast)
  have fact0 {n : ℕ} (hn : n ≤ N) : n ≤ |t| := by linarith [(by exact_mod_cast hn : (n : ℝ) ≤ N)]
  have fact1 {n : ℕ} (hn : n ≤ N) :
    ‖(n : ℂ) ^ (-(σ + t * I))‖ ≤ (n : ℝ)⁻¹ * A.exp := ZetaBnd_aux2 hA.1 σPos (fact0 hn) σ_ge
  have fact2 {n : ℕ} (hn : n ≤ N) : Real.log n ≤ Real.log |t| := by
    cases n
    · simp only [CharP.cast_eq_zero, Real.log_zero]; linarith
    · exact Real.log_le_log (by exact_mod_cast Nat.add_one_pos _) (fact0 hn)
  have fact3 (n : ℕ) (hn : n ≤ N) :
    ‖-1 / (n : ℂ) ^ (σ + t * I) * (Real.log n)‖ ≤ (n : ℝ)⁻¹ * Real.exp A * (Real.log |t|) := by
    convert! mul_le_mul (fact1 hn) (fact2 hn) (Real.log_natCast_nonneg n) (by positivity)
    simp only [norm_mul, norm_div, norm_neg, norm_one, one_div, natCast_log, ← norm_inv, cpow_neg]
    congr; exact norm_complex_log_ofNat n
  have := norm_sum_le_of_le (Finset.range (N + 1))
    (by simp only [Finset.mem_range, Nat.lt_succ_iff]; exact fact3)
  rw [← Finset.sum_mul, ← Finset.sum_mul, mul_comm _ A.exp, mul_assoc] at this
  rw [mul_assoc]
  apply le_trans this <| (mul_le_mul_iff_right₀ A.exp_pos).mpr ?_
  rw [pow_two, ← mul_assoc, Finset.range_eq_Ico, ← Finset.Icc_eq_Ico, harmonic_eq_sum_Icc0]
  apply le_trans (mul_le_mul (h₁ := harmonic_le_one_add_log (n := N)) (le_refl (Real.log |t|))
    (by linarith) (by linarith))
  apply (mul_le_mul_iff_left₀ (by linarith)).mpr
  rw [(by ring : C * Real.log |t| = Real.log |t| + (C - 1) * Real.log |t|),
      ← one_mul <| Real.log (N: ℝ)]
  refine add_le_add logt_gt.le <| mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
  exact Real.log_le_log (by positivity) N_le_t
lemma DerivUpperBnd_aux2 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 →
    1 / 2 < σ → ‖-↑N ^ (1 - s) / (1 - s) ^ 2‖ ≤ A.exp * 2 * (1 / 3) := by
  intro N s Npos N_le_t neOne σ_gt
  dsimp only [s]
  simp_rw [norm_div, norm_neg, norm_pow, norm_natCast_cpow_of_pos Npos _,
    sub_re, one_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero]
  have h := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t |>.1
  rw [(by ring_nf : N ^ (1 - σ) / ‖1 - (↑σ + ↑t * I)‖ ^ 2 =
          N ^ (1 - σ) / ‖1 - (↑σ + ↑t * I)‖ * 1 / ‖1 - (↑σ + ↑t * I)‖)]
  apply mul_le_mul ?_ ?_ (inv_nonneg.mpr <| norm_nonneg _) ?_
  · rw [mul_one]; exact le_trans h (by gcongr; exact UpperBnd_aux2 t_gt hσ.1)
  · rw [inv_eq_one_div, div_le_iff₀ <| norm_pos_iff.mpr <| sub_ne_zero_of_ne neOne.symm,
        mul_comm, ← mul_div_assoc, mul_one, le_div_iff₀ (by norm_num), one_mul]
    apply le_trans t_gt.le ?_
    rw [← abs_neg]; convert! abs_im_le_norm (1 - (σ + t * I)); simp
  · exact mul_nonneg (Real.exp_nonneg _) (by norm_num)
theorem DerivUpperBnd_aux3 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 → 1 / 2 < σ →
    ‖↑(N : ℝ).log * ↑N ^ (1 - s) / (1 - s)‖ ≤ A.exp * 2 * |t|.log := by
  intro N s Npos N_le_t neOne σ_gt
  rw [norm_div, norm_mul, mul_div_assoc, mul_comm]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · have h := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t |>.1
    convert le_trans h ?_ using 1
    · simp [s, norm_natCast_cpow_of_pos Npos _, N]
    · gcongr; exact UpperBnd_aux2 t_gt hσ.1
  · rw [natCast_log, norm_complex_log_ofNat]
    exact Real.log_le_log (by positivity) N_le_t
theorem DerivUpperBnd_aux4 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 → 1 / 2 < σ →
    ‖↑(N : ℝ).log * (N : ℂ) ^ (-s) / 2‖ ≤ A.exp * |t|.log := by
  intro N s Npos N_le_t neOne σ_gt
  rw [norm_div, norm_mul, mul_div_assoc, mul_comm, RCLike.norm_ofNat]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · have h := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t |>.2.1
    convert le_trans h (UpperBnd_aux2 t_gt hσ.1) using 1
    simp [s, norm_natCast_cpow_of_pos Npos _, N]
  · rw [natCast_log, norm_complex_log_ofNat]
    exact Real.log_le_log (by positivity) N_le_t
theorem DerivUpperBnd_aux5 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → 1 / 2 < σ →
    ‖1 * ∫ (x : ℝ) in Ioi (N : ℝ), (↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1)‖ ≤
    1 / 3 * (2 * |t| * ↑N ^ (-σ) / σ) := by
  intro N s Npos σ_gt
  have neZero : s ≠ 0 := by
    contrapose! σ_gt
    simp only [Complex.ext_iff, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, zero_re, add_im, mul_im, zero_add, zero_im, s] at σ_gt
    linarith
  have : 1 = 1 / s * s := by field_simp
  nth_rewrite 1 [this]
  rw [mul_assoc, norm_mul]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · simp only [s, norm_div, norm_one]
    apply one_div_le_one_div (norm_pos_iff.mpr neZero) (by norm_num) |>.mpr
    apply le_trans t_gt.le ?_
    convert! abs_im_le_norm (σ + t * I); simp
  · have hσ : σ ∈ Ioc 0 2 := ⟨(by linarith), hσ.2⟩
    simp only [s]
    have := ZetaBnd_aux1 N (by omega) hσ (by linarith)
    simp only [div_cpow_eq_cpow_neg] at this
    convert! this using 1; congr; funext x; ring_nf
theorem DerivUpperBnd_aux6 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    0 < N → ↑N ≤ |t| → ↑σ + ↑t * I ≠ 1 → 1 / 2 < σ →
    2 * |t| * ↑N ^ (-σ) / σ ≤ 2 * (8 * A.exp) := by
  intro N Npos N_le_t neOne σ_gt
  rw [mul_div_assoc, mul_assoc]
  apply mul_le_mul_iff_right₀ (by norm_num) |>.mpr
  have h := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t |>.2.2
  apply le_trans (mul_le_mul_iff_right₀ (a := |t|) (by positivity) |>.mpr h) ?_
  rw [← mul_assoc, mul_comm _ 8, mul_assoc]
  gcongr
  convert! UpperBnd_aux2 t_gt hσ.1 using 1
  rw [mul_comm, ← Real.rpow_add_one (by positivity)]; ring_nf
lemma DerivUpperBnd_aux7_1 {x σ t : ℝ} (hx : 1 ≤ x) :
    let s := ↑σ + ↑t * I;
    ‖(↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1) * -↑x.log‖ = |(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log := by
  have xpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have : ‖(x.log : ℂ)‖ = x.log := Complex.norm_of_nonneg <| Real.log_nonneg hx
  simp [← norm_real, this, Complex.norm_cpow_eq_rpow_re_of_pos xpos, ← Real.norm_eq_abs, ← ofReal_ofNat,
    ← ofReal_inv, ← ofReal_add, ← ofReal_sub, ← ofReal_intCast, one_div]
lemma DerivUpperBnd_aux7_2 {x σ : ℝ} (hx : 1 ≤ x) :
    |(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log ≤ x ^ (-σ - 1) * x.log := by
  rw [← one_mul (x ^ (-σ - 1) * Real.log x), mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by bound)
  exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
lemma DerivUpperBnd_aux7_3 {x σ : ℝ} (xpos : 0 < x) (σnz : σ ≠ 0) :
    HasDerivAt (fun t ↦ -(1 / σ ^ 2 * t ^ (-σ) + 1 / σ * t ^ (-σ) * Real.log t))
      (x ^ (-σ - 1) * Real.log x) x := by
  have h1 := Real.hasDerivAt_rpow_const (p := -σ) (Or.inl xpos.ne.symm)
  have h2 := h1.const_mul (1 / σ^2)
  have cancel : 1 / σ^2 * σ = 1 / σ := by field_simp
  rw [neg_mul, mul_neg, ← mul_assoc, cancel] at h2
  have h3 := Real.hasDerivAt_log xpos.ne.symm
  have h4 := HasDerivAt.mul (h1.const_mul (1 / σ)) h3
  have cancel := Real.rpow_add xpos (-σ) (-1)
  have : -σ + -1 = -σ - 1 := by rfl
  rw [← Real.rpow_neg_one x, mul_assoc (1 / σ) (x ^ (-σ)), ← cancel, this] at h4
  convert! h2.add h4 |>.neg using 1
  field_simp; ring
lemma DerivUpperBnd_aux7_3' {a σ : ℝ} (apos : 0 < a) (σnz : σ ≠ 0) :
    ∀ x ∈ Ici a, HasDerivAt (fun t ↦ -(1 / σ ^ 2 * t ^ (-σ) + 1 / σ * t ^ (-σ) * Real.log t))
      (x ^ (-σ - 1) * Real.log x) x := by
  intro x hx
  simp at hx
  exact DerivUpperBnd_aux7_3 (by linarith) σnz
lemma DerivUpperBnd_aux7_nonneg {a σ : ℝ} (ha : 1 ≤ a) :
    ∀ x ∈ Ioi a, 0 ≤ x ^ (-σ - 1) * Real.log x := by
  intro x hx
  simp at hx
  bound
lemma DerivUpperBnd_aux7_tendsto {σ : ℝ} (σpos : 0 < σ) :
    Tendsto (fun t ↦ -(1 / σ ^ 2 * t ^ (-σ) + 1 / σ * t ^ (-σ) * Real.log t)) atTop (nhds 0) := by
  have h1 := tendsto_rpow_neg_atTop σpos
  have h2 := h1.const_mul (1 / σ^2)
  have h3 : Tendsto (fun t : ℝ ↦ t ^ (-σ) * Real.log t) atTop (nhds 0) := by
    have := Real.tendsto_pow_log_div_pow_atTop σ 1 σpos
    simp only [Real.rpow_one] at this
    apply Tendsto.congr' _ this
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [mul_comm]
    apply div_rpow_eq_rpow_neg _ _ _ hx
  have h4 := h3.const_mul (1 / σ)
  have h5 := (h2.add h4).neg
  convert h5 using 1
  · ext; ring
  simp
lemma DerivUpperBnd_aux7_4 {a σ : ℝ} (σpos : 0 < σ) (ha : 1 ≤ a) :
    IntegrableOn (fun x ↦ x ^ (-σ - 1) * Real.log x) (Ioi a) volume := by
  apply integrableOn_Ioi_deriv_of_nonneg' (l := 0)
  · exact DerivUpperBnd_aux7_3' (by linarith) (by linarith)
  · exact DerivUpperBnd_aux7_nonneg ha
  · exact DerivUpperBnd_aux7_tendsto σpos
lemma DerivUpperBnd_aux7_5 {a σ : ℝ} (σpos : 0 < σ) (ha : 1 ≤ a) :
    IntegrableOn (fun x ↦ |(↑⌊x⌋ + (1 : ℝ) / 2 - x)| * x ^ (-σ - 1) * Real.log x)
      (Ioi a) volume := by
  simp_rw [mul_assoc]
  apply Integrable.bdd_mul (c := 1 / 2) <| DerivUpperBnd_aux7_4 σpos ha
  · exact Measurable.aestronglyMeasurable <| Measurable.abs measurable_floor_add_half_sub
  apply ae_of_all
  intro x
  simp only [Real.norm_eq_abs, _root_.abs_abs]
  exact  ZetaSum_aux1_3 x
lemma DerivUpperBnd_aux7_integral_eq {a σ : ℝ} (ha : 1 ≤ a) (σpos : 0 < σ) :
    ∫ (x : ℝ) in Ioi a, x ^ (-σ - 1) * Real.log x =
      1 / σ^2 * a ^ (-σ) + 1 / σ * a ^ (-σ) * Real.log a := by
  convert integral_Ioi_of_hasDerivAt_of_nonneg'
    (DerivUpperBnd_aux7_3' (by linarith) (by linarith))
    (DerivUpperBnd_aux7_nonneg ha) (DerivUpperBnd_aux7_tendsto σpos) using 1
  ring
theorem DerivUpperBnd_aux7 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 → 1 / 2 < σ →
    ‖s * ∫ (x : ℝ) in Ioi (N : ℝ), (↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1) * -↑x.log‖ ≤
      6 * |t| * ↑N ^ (-σ) / σ * |t|.log := by
  intro N s Npos N_le_t neOne σ_gt
  have σpos : 0 < σ := lt_trans (by norm_num) σ_gt
  rw [norm_mul, (by ring : 6 * |t| * ↑N ^ (-σ) / σ * Real.log |t| = (2 * |t|) * (3 * ↑N ^ (-σ) / σ * Real.log |t|))]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply le_trans (by apply norm_add_le)
    simp [abs_of_pos σpos]
    linarith [hσ.2]
  apply le_trans (by apply norm_integral_le_integral_norm)
  calc ∫ (x : ℝ) in Ioi (N : ℝ), ‖(↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1) * -↑x.log‖
    _ = ∫ (x : ℝ) in Ioi (N : ℝ), |(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log := by
      apply setIntegral_congr_fun (by measurability)
      intro x hx
      simp only [mem_Ioi] at hx
      exact DerivUpperBnd_aux7_1 (lt_of_le_of_lt (mod_cast Npos) hx).le
    _ ≤ ∫ (x : ℝ) in Ioi (N : ℝ), x ^ (-σ - 1) * x.log := by
      apply setIntegral_mono_on _ _ (by measurability)
      · intro x hx
        exact DerivUpperBnd_aux7_2 (lt_of_le_of_lt (mod_cast Npos) hx).le
      · apply DerivUpperBnd_aux7_5 σpos (mod_cast Npos)
      apply DerivUpperBnd_aux7_4 σpos (mod_cast Npos)
    _ = 1 / σ^2 * N ^ (-σ) + 1 / σ * N ^ (-σ) * Real.log N :=
      DerivUpperBnd_aux7_integral_eq (mod_cast Npos) σpos
    _ ≤ 3 * ↑N ^ (-σ) / σ * |t|.log := by
      have h2 : 1 / σ * ↑N ^ (-σ) * Real.log ↑N ≤ ↑N ^ (-σ) / σ * Real.log |t| := calc
        _ = ↑N ^ (-σ) / σ * Real.log N := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.log_le_log (mod_cast Npos) N_le_t
      have : 2 ≤ 2 * Real.log |t| := by
        nth_rewrite 1  [← mul_one 2]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact logt_gt_one t_gt.le |>.le
      have h1 : 1 / σ^2 * ↑N ^ (-σ) ≤ 2 * ↑N ^ (-σ) / σ * Real.log |t| := calc
        1 / σ^2 * ↑N ^ (-σ) = (↑N ^ (-σ) / σ) * (1 / σ) := by ring
        _ ≤ ↑N ^ (-σ) / σ * (2 * Real.log |t|):= by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply le_trans _ this
          exact (one_div_le σpos (by norm_num)).mpr σ_gt.le
        _ = _ := by ring
      convert! add_le_add h1 h2 using 1
      ring
lemma ZetaDerivUpperBnd' {A σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) (t_gt : 3 < |t|)
    (hσ : σ ∈ Icc (1 - A / Real.log |t|) 2) :
    let C := Real.exp A * 59;
    let N := ⌊|t|⌋₊;
    let s := σ + t * I;
    ‖∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * (Real.log n)‖ +
      ‖-(N : ℂ) ^ (1 - s) / (1 - s) ^ 2‖ +
      ‖(Real.log N) * (N : ℂ) ^ (1 - s) / (1 - s)‖ +
      ‖(Real.log N) * (N : ℂ) ^ (-s) / 2‖ +
      ‖(1 * ∫ (x : ℝ) in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x : ℝ) in Ioi (N : ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * -(Real.log x)‖
        ≤ C * Real.log |t| ^ 2 := by
  dsimp only
  obtain ⟨Npos, N_le_t, logt_gt, σ_gt, _, neOne⟩ := UpperBnd_aux hA t_gt hσ.1
  replace σ_gt : 1 / 2 < σ := by linarith [hA.2]
  have h6 := DerivUpperBnd_aux6 t_gt hσ Npos N_le_t neOne σ_gt
  have e0 := Real.exp_pos A
  have := mul_le_mul_of_nonneg_right (by linarith [show 6 * |t| * ↑⌊|t|⌋₊ ^ (-σ) / σ =
    3 * (2 * |t| * ↑⌊|t|⌋₊ ^ (-σ) / σ) by ring] : 6 * |t| * ↑⌊|t|⌋₊ ^ (-σ) / σ ≤ 48 * Real.exp A)
    (by linarith : 0 ≤ Real.log |t|)
  have := mul_le_mul_of_nonneg_left (by nlinarith : Real.log |t| ≤ Real.log |t| ^ 2) e0.le
  have := mul_le_mul_of_nonneg_left (by nlinarith : 1 ≤ Real.log |t| ^ 2) e0.le
  linarith [DerivUpperBnd_aux1 hA hσ.1 t_gt le_rfl, DerivUpperBnd_aux2 t_gt hσ Npos N_le_t neOne σ_gt,
    DerivUpperBnd_aux3 t_gt hσ Npos N_le_t neOne σ_gt, DerivUpperBnd_aux4 t_gt hσ Npos N_le_t neOne σ_gt,
    DerivUpperBnd_aux5 t_gt hσ Npos σ_gt, DerivUpperBnd_aux7 t_gt hσ Npos N_le_t neOne σ_gt]
lemma ZetaDerivUpperBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Icc (1 - A / Real.log |t|) 2),
    ‖deriv riemannZeta (σ + t * I)‖ ≤ C * Real.log |t| ^ 2 := by
  obtain ⟨A, hA, _, _, _⟩ := ZetaUpperBnd
  let C := Real.exp A * 59
  refine ⟨A, hA, C, by positivity, ?_⟩
  intro σ t t_gt ⟨σ_ge, σ_le⟩
  obtain ⟨Npos, N_le_t, _, _, σPos, neOne⟩ := UpperBnd_aux hA t_gt σ_ge
  rw [← DerivZeta0EqDerivZeta Npos (by simp [σPos]) neOne]
  set N : ℕ := ⌊|t|⌋₊
  rw [(HasDerivAtZeta0 Npos (s := σ + t * I) (by simp [σPos]) neOne).deriv]
  dsimp only [ζ₀']
  rw [← add_assoc]
  set aa := ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ (σ + t * I) * (Real.log n)
  set bb := -(N : ℂ) ^ (1 - (σ + t * I)) / (1 - (σ + t * I)) ^ 2
  set cc := (Real.log N) * (N : ℂ) ^ (1 - (σ + t * I)) / (1 - (σ + t * I))
  set dd := (Real.log N) * (N : ℂ) ^ (-(σ + t * I)) / 2
  set ee := 1 * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(σ + t * I) - 1)
  set ff := (σ + t * I) * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(σ + t * I) - 1) * -(Real.log x)
  rw [(by ring : aa + (bb + cc) + dd + ee + ff = aa + bb + cc + dd + ee + ff)]
  apply le_trans (by apply norm_add₆_le) ?_
  convert ZetaDerivUpperBnd' hA t_gt ⟨σ_ge, σ_le⟩
lemma ZetaNear1BndExact :
    ∃ (c : ℝ) (_ : 0 < c), ∀ (σ : ℝ) (_ : σ ∈ Ioc 1 2), ‖riemannZeta σ‖ ≤ c / (σ - 1) := by
  obtain ⟨g, hg, -, hζ⟩ := zetaExt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hg.continuous.comp continuous_ofReal).continuousOn
  refine ⟨max C 1, by positivity, fun σ hσ ↦ ?_⟩
  have h1 : (0:ℝ) < σ - 1 := by linarith [hσ.1]
  rw [hζ σ (by exact_mod_cast hσ.1.ne'), norm_div, ← ofReal_one, ← ofReal_sub, norm_real,
    Real.norm_of_nonneg h1.le]
  exact div_le_div_of_nonneg_right ((hC σ (Ioc_subset_Icc_self hσ)).trans (le_max_left _ _)) h1.le
lemma norm_zeta_product_ge_one {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖riemannZeta (1 + x) ^ 3 * riemannZeta (1 + x + I * y) ^ 4 * riemannZeta (1 + x + 2 * I * y)‖ ≥ 1 := by
  have h₀ : 1 < ( 1 + x : ℂ).re := by simp[hx]
  have h₁ : 1 < (1 + x + I * y).re := by simp [hx]
  have h₂ : 1 < (1 + x + 2 * I * y).re := by simp [hx]
  simpa only [one_pow, norm_mul, norm_pow, DirichletCharacter.LSeries_modOne_eq,
    LSeries_one_eq_riemannZeta, h₀, h₁, h₂] using
    DirichletCharacter.norm_LSeries_product_ge_one (1 : DirichletCharacter ℂ 1) hx y
lemma ZetaInvBound1 {σ t : ℝ} (σ_gt : 1 < σ) :
    1 / ‖riemannZeta (σ + t * I)‖ ≤ ‖riemannZeta σ‖ ^ ((3 : ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) := by
  apply (div_le_iff₀ ?_).mpr
  · apply (Real.rpow_le_rpow_iff (z := 4) (by norm_num) ?_ (by norm_num)).mp
    · simp only [Real.one_rpow]
      rw [Real.mul_rpow, Real.mul_rpow, ← Real.rpow_mul, ← Real.rpow_mul]
      · simp only [isUnit_iff_ne_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          IsUnit.div_mul_cancel, Real.rpow_one]
        conv => rw [mul_assoc]; rhs; rhs; rw [mul_comm]
        rw [← mul_assoc]
        have := norm_zeta_product_ge_one (x := σ - 1) (by linarith) t
        simp_rw [ge_iff_le, norm_mul, norm_pow, ofReal_sub, ofReal_one, add_sub_cancel, ← Real.rpow_natCast] at this
        convert this using 3 <;> ring_nf
      any_goals ring_nf
      any_goals apply norm_nonneg
      any_goals apply Real.rpow_nonneg <| norm_nonneg _
      apply mul_nonneg <;> apply Real.rpow_nonneg <| norm_nonneg _
    · refine mul_nonneg (mul_nonneg ?_ ?_) ?_ <;> simp [Real.rpow_nonneg]
  · have s_ne_one : σ + t * I ≠ 1 := by
      contrapose! σ_gt; apply le_of_eq; apply And.left; simpa [Complex.ext_iff] using σ_gt
    simpa using riemannZeta_ne_zero_of_one_le_re (by simp [σ_gt.le])
lemma ZetaInvBound2 :
    ∃ C > 0, ∀ {σ : ℝ} (_ : σ ∈ Ioc 1 2) (t : ℝ) (_ : 3 < |t|),
    1 / ‖riemannZeta (σ + t * I)‖ ≤ C * (σ - 1) ^ (-(3 : ℝ) / 4) * (Real.log |t|) ^ ((1 : ℝ) / 4) := by
  obtain ⟨A, ha, C, hC, h⟩ := ZetaUpperBnd
  obtain ⟨c, hc, h_inv⟩ := ZetaNear1BndExact
  refine ⟨(2 * C) ^ ((1 : ℝ)/ 4) * c ^ ((3 : ℝ)/ 4), by positivity, fun {σ} hσ t ht ↦ ?_⟩
  have h1 : 0 < σ - 1 := by linarith [hσ.1]
  have hL := logt_gt_one ht.le
  have h2t : 3 < |2 * t| := by rw [abs_mul, abs_two]; linarith
  have h2 : Real.log |2 * t| ≤ 2 * Real.log |t| := by
    rw [abs_mul, abs_two, Real.log_mul two_ne_zero (by linarith : (0:ℝ) < |t|).ne']
    linarith [Real.log_two_lt_d9]
  have h0 : 0 ≤ A / Real.log |2 * t| := div_nonneg ha.1.le (Real.log_nonneg (by linarith))
  have h3 := h σ (2 * t) h2t ⟨by linarith [hσ.1], hσ.2⟩
  push_cast at h3
  calc _ ≤ _ := ZetaInvBound1 hσ.1
    _ ≤ (c / (σ - 1)) ^ ((3 : ℝ) / 4) * (2 * C * Real.log |t|) ^ ((1 : ℝ) / 4) :=
      mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (h_inv σ hσ) (by norm_num))
        (Real.rpow_le_rpow (norm_nonneg _) (by linarith [mul_le_mul_of_nonneg_left h2 hC.le])
        (by norm_num)) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.div_rpow hc.le h1.le, Real.mul_rpow (by positivity) (by linarith), neg_div,
        Real.rpow_neg h1.le]
      ring
lemma ZetaLowerBound3 :
    ∃ c > 0, ∀ {σ : ℝ} (_ : σ ∈ Ioc 1 2) (t : ℝ) (_ : 3 < |t|),
    c * (σ - 1) ^ ((3 : ℝ) / 4) / (Real.log |t|) ^ ((1 : ℝ) / 4) ≤ ‖riemannZeta (σ + t * I)‖ := by
  obtain ⟨C, hC, h⟩ := ZetaInvBound2
  refine ⟨C⁻¹, inv_pos.mpr hC, fun {σ} hσ t ht ↦ ?_⟩
  have h1 : 0 < σ - 1 := by linarith [hσ.1]
  have ha := Real.rpow_pos_of_pos h1 ((3 : ℝ) / 4)
  have hL := Real.rpow_pos_of_pos (by linarith [logt_gt_one ht.le] : 0 < Real.log |t|) ((1 : ℝ) / 4)
  have := h hσ t ht
  rw [neg_div, Real.rpow_neg h1.le] at this
  calc _ = 1 / (C * ((σ - 1) ^ ((3 : ℝ) / 4))⁻¹ * Real.log |t| ^ ((1 : ℝ) / 4)) := by
        field_simp [ha.ne', hL.ne', hC.ne']
    _ ≤ _ := (one_div_le (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ.1)))
      (mul_pos (mul_pos hC (inv_pos.mpr ha)) hL)).mp this
lemma deriv_fun_re {t : ℝ} {f : ℂ → ℂ} (diff : ∀ (σ : ℝ), DifferentiableAt ℂ f (↑σ + ↑t * I)) :
    (deriv fun {σ₂ : ℝ} ↦ f (σ₂ + t * I)) = fun (σ : ℝ) ↦ deriv f (σ + t * I) := by
  ext σ
  have := deriv_comp (h := fun (σ : ℝ) ↦ σ + t * I) (h₂ := f) σ (diff σ) ?_
  · simp only [deriv_add_const', _root_.deriv_ofReal, mul_one] at this
    exact this
  · apply DifferentiableAt.add_const _ <| differentiableAt_ofReal σ
lemma Zeta_eq_int_derivZeta {σ₁ σ₂ t : ℝ} (t_ne_zero : t ≠ 0) :
    (∫ σ in σ₁..σ₂, deriv riemannZeta (σ + t * I)) = riemannZeta (σ₂ + t * I) - riemannZeta (σ₁ + t * I) := by
  have diff : ∀ (σ : ℝ), DifferentiableAt ℂ riemannZeta (σ + t * I) := by
    intro σ
    refine differentiableAt_riemannZeta ?_
    contrapose! t_ne_zero; apply And.right; simpa [Complex.ext_iff] using t_ne_zero
  apply intervalIntegral.integral_deriv_eq_sub'
  · exact deriv_fun_re diff
  · intro s _
    apply DifferentiableAt.comp
    · exact (diff s).restrictScalars ℝ
    · exact DifferentiableAt.add_const (c := t * I) <| differentiableAt_ofReal _
  · apply ContinuousOn.comp (g := deriv riemannZeta) ?_ ?_ (mapsTo_image _ _)
    · apply HasDerivAt.continuousOn (f' := deriv <| deriv riemannZeta)
      intro x hx
      apply hasDerivAt_deriv_iff.mpr
      replace hx : x ≠ 1 := by
        contrapose! hx
        simp only [hx, mem_image, Complex.ext_iff, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
          I_im, mul_one, sub_self, add_zero, one_re, add_im, mul_im, zero_add, one_im, not_exists,
          not_and]
        exact fun _ _ _ ↦ t_ne_zero
      exact differentiableAt_deriv_riemannZeta hx
    · exact continuous_ofReal.continuousOn.add continuousOn_const
lemma Zeta_diff_Bnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ₁ σ₂ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : 1 - A / Real.log |t| ≤ σ₁) (_ : σ₂ ≤ 2) (_ : σ₁ < σ₂),
    ‖riemannZeta (σ₂ + t * I) - riemannZeta (σ₁ + t * I)‖ ≤  C * Real.log |t| ^ 2 * (σ₂ - σ₁) := by
  obtain ⟨A, hA, C, Cpos, hC⟩ := ZetaDerivUpperBnd
  refine ⟨A, hA, C, Cpos, ?_⟩
  intro σ₁ σ₂ t t_gt σ₁_ge σ₂_le σ₁_lt_σ₂
  have t_ne_zero : t ≠ 0 := by contrapose! t_gt; simp only [t_gt, abs_zero, Nat.ofNat_nonneg]
  rw [← Zeta_eq_int_derivZeta t_ne_zero]
  convert intervalIntegral.norm_integral_le_of_norm_le_const ?_ using 1
  · congr; rw [_root_.abs_of_nonneg (by linarith)]
  · intro σ hσ; rw [uIoc_of_le σ₁_lt_σ₂.le, mem_Ioc] at hσ
    exact hC σ t t_gt ⟨le_trans σ₁_ge hσ.1.le, le_trans hσ.2 σ₂_le⟩
lemma ZetaInvBnd_aux' {t : ℝ} (logt_gt_one : 1 < Real.log |t|) : Real.log |t| < Real.log |t| ^ (9 : ℝ) := by
  nth_rewrite 1 [← Real.rpow_one <| Real.log |t|]
  exact mod_cast Real.rpow_lt_rpow_left_iff (y := 1) (z := 9) logt_gt_one |>.mpr (by norm_num)
lemma ZetaInvBnd_aux {t : ℝ} (logt_gt_one : 1 < Real.log |t|) : Real.log |t| ≤ Real.log |t| ^ (9 : ℝ) :=
    ZetaInvBnd_aux' logt_gt_one |>.le
lemma ZetaInvBnd_aux2 {A C₁ C₂ : ℝ} (Apos : 0 < A) (C₁pos : 0 < C₁) (C₂pos : 0 < C₂)
    (hA : A ≤ 1 / 2 * (C₁ / (C₂ * 2)) ^ (4 : ℝ)) :
    0 < (C₁ * A ^ (3 / 4 : ℝ) - C₂ * 2 * A)⁻¹ := by
  simp only [inv_pos, sub_pos]
  apply div_lt_iff₀ (by positivity) |>.mp
  rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), mul_assoc]
  apply lt_div_iff₀' (by positivity) |>.mp
  nth_rewrite 1 [← Real.rpow_one A]
  rw [← Real.rpow_add (by positivity)]
  norm_num
  apply Real.rpow_lt_rpow_iff (z := 4) (by positivity) (by positivity) (by positivity) |>.mp
  rw [← Real.rpow_mul (by positivity)]
  norm_num
  apply lt_of_le_of_lt hA
  rw [div_mul_comm, mul_one, Real.rpow_ofNat]
  apply half_lt_self
  positivity
lemma ZetaLowerBndIco :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (c : ℝ) (_ : 0 < c), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ico (1 - A / (Real.log |t|) ^ (9 : ℝ)) (1 + A / (Real.log |t|) ^ (9 : ℝ))),
    c / (Real.log |t|) ^ (7 : ℝ) ≤ ‖riemannZeta (σ + t * I)‖ := by
  obtain ⟨C', C'pos, hC₁⟩ := ZetaInvBound2
  obtain ⟨A', hA', C₂, C₂pos, hC₂⟩ := Zeta_diff_Bnd
  set C₁ := 1 / C'
  let A := min A' <| (1 / 2 : ℝ) * (C₁ / (C₂ * 2)) ^ (4 : ℝ)
  have Apos : 0 < A := by have := hA'.1; positivity
  have Ale : A ≤ 1 / 2 := by dsimp only [A]; apply min_le_iff.mpr; left; exact hA'.2
  set C := (C₁ * A ^ (3 / 4 : ℝ) - C₂ * 2 * A)⁻¹
  have Cpos : 0 < C := by
    refine ZetaInvBnd_aux2 (by positivity) (by positivity) (by positivity) ?_
    apply min_le_right
  refine ⟨A, ⟨Apos, by linarith [hA'.2]⟩ , C⁻¹, inv_pos.mpr Cpos, ?_⟩
  intro σ t t_gt hσ
  have logt_gt_one := logt_gt_one t_gt.le
  have σ_ge : 1 - A / Real.log |t| ≤ σ := by
    apply le_trans ?_ hσ.1
    suffices A / Real.log |t| ^ (9 : ℝ) ≤ A / Real.log |t| by linarith
    exact div_le_div₀ Apos.le (by rfl) (by positivity) <| ZetaInvBnd_aux logt_gt_one
  obtain ⟨_, _, neOne⟩ := UpperBnd_aux ⟨Apos, Ale⟩ t_gt σ_ge
  set σ' := 1 + A / Real.log |t| ^ (9 : ℝ)
  have σ'_gt : 1 < σ' := by simp only [σ', lt_add_iff_pos_right]; positivity
  have σ'_le : σ' ≤ 2 := by
    simp only [σ']
    suffices A / Real.log |t| ^ (9 : ℝ) < 1 by linarith
    apply div_lt_one (by positivity) |>.mpr
    exact lt_trans₄ (by linarith) logt_gt_one <| ZetaInvBnd_aux' logt_gt_one
  set s := σ + t * I
  set s' := σ' + t * I
  have e : C⁻¹ / Real.log |t| ^ (7 : ℝ) = 1 / (C * Real.log |t| ^ (7 : ℝ)) := by
    rw [div_mul_eq_div_div, one_div]
  rw [e]
  have pos_aux : 0 < (σ' - 1) := by linarith
  calc
    _ ≥ ‖riemannZeta s'‖ - ‖riemannZeta s - riemannZeta s'‖ := ?_
    _ ≥ C₁ * (σ' - 1) ^ ((3 : ℝ)/ 4) * Real.log |t|  ^ ((-1 : ℝ)/ 4) - C₂ * Real.log |t| ^ 2 * (σ' - σ) := ?_
    _ ≥ C₁ * (A / Real.log |t| ^ (9 : ℝ)) ^ ((3 : ℝ)/ 4) * Real.log |t| ^ ((-1 : ℝ)/ 4) - C₂ * Real.log |t| ^ (2 : ℝ) * 2 * A / Real.log |t| ^ (9 : ℝ) := ?_
    _ ≥ C₁ * A ^ ((3 : ℝ)/ 4) * Real.log |t| ^ (-7 : ℝ) - C₂ * 2 * A * Real.log |t| ^ (-7 : ℝ) := ?_
    _ = (C₁ * A ^ ((3 : ℝ)/ 4) - C₂ * 2 * A) * Real.log |t| ^ (-7 : ℝ) := by ring
    _ ≥ _ := ?_
  · apply ge_iff_le.mpr
    convert norm_sub_norm_le (a := riemannZeta s') (b := riemannZeta s' - riemannZeta s) using 1
    · rw [(by simp : riemannZeta s' - riemannZeta s = -(riemannZeta s - riemannZeta s'))]; simp only [norm_neg]
    · simp
  · apply sub_le_sub
    · have := one_div_le ?_ (by positivity) |>.mp <| hC₁ ⟨σ'_gt, σ'_le⟩ t t_gt
      · convert this using 1
        rw [one_div, mul_inv_rev, mul_comm, mul_inv_rev, mul_comm _ C'⁻¹]
        simp only [one_div C', C₁]
        congr <;> (rw [← Real.rpow_neg (by linarith), neg_div]); rw [neg_neg]
      · apply norm_pos_iff.mpr <| riemannZeta_ne_zero_of_one_lt_re (by simp [σ'_gt])
    · rw [(by simp : riemannZeta s - riemannZeta s' = -(riemannZeta s' - riemannZeta s)), norm_neg]
      refine hC₂ σ σ' t t_gt ?_ σ'_le <| by rw [Set.mem_Ico] at hσ; exact hσ.2
      apply le_trans ?_ hσ.1
      rw [tsub_le_iff_right, ← add_sub_right_comm, le_sub_iff_add_le, add_le_add_iff_left]
      exact div_le_div₀ hA'.1.le (by simp [A]) (by positivity) <| ZetaInvBnd_aux logt_gt_one
  · apply sub_le_sub (by simp only [add_sub_cancel_left, σ']; exact_mod_cast le_rfl) ?_
    rw [mul_div_assoc, mul_assoc _ 2 _]
    apply mul_le_mul (by exact_mod_cast le_rfl) ?_ (by linarith [hσ.2]) (by positivity)
    suffices h : σ' + (1 - A / Real.log |t| ^ (9 : ℝ)) ≤ (1 + A / Real.log |t| ^ (9 : ℝ)) + σ by
      simp only [tsub_le_iff_right]
      convert! le_sub_right_of_add_le h using 1; ring_nf
    exact add_le_add (by linarith) (by linarith [hσ.1])
  · simp_rw [tsub_le_iff_right, div_eq_mul_inv _ (Real.log |t| ^ (9 : ℝ))]
    rw [← Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_mul (by positivity)]
    ring_nf
    conv => rhs; lhs; rw [mul_assoc, ← Real.rpow_add (by positivity)]
    rw [(by ring : C₂ * Real.log |t| ^ (2 : ℝ) * A * Real.log |t| ^ (-9 : ℝ) * 2 = C₂ * (Real.log |t| ^ (2 : ℝ) * Real.log |t| ^ (-9 : ℝ) ) * A * 2)]
    rw [← Real.rpow_add (by positivity)]; norm_num; group; exact le_rfl
  · apply div_le_iff₀ (by positivity) |>.mpr
    conv => rw [mul_assoc]; rhs; rhs; rw [mul_comm C, ← mul_assoc, ← Real.rpow_add (by positivity)]
    have := inv_inv C ▸ mul_inv_cancel₀ (a := C⁻¹) (by positivity) |>.symm.le
    simpa [C] using this
lemma ZetaInvBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ico (1 - A / (Real.log |t|) ^ (9 : ℝ)) (1 + A / (Real.log |t|) ^ (9 : ℝ))),
    1 / ‖riemannZeta (σ + t * I)‖ ≤ C * (Real.log |t|) ^ (7 : ℝ) := by
  obtain ⟨A, hA, c, hc, h⟩ := ZetaLowerBndIco
  refine ⟨A, hA, c⁻¹, inv_pos.mpr hc, fun σ t ht hσ ↦ ?_⟩
  have hL := Real.rpow_pos_of_pos (one_pos.trans (logt_gt_one ht.le)) (7 : ℝ)
  have := h σ t ht hσ
  rw [one_div_le ((div_pos hc hL).trans_le this) (mul_pos (inv_pos.mpr hc) hL)]
  calc 1 / (c⁻¹ * Real.log |t| ^ (7 : ℝ)) = c / Real.log |t| ^ (7 : ℝ) := by
        rw [one_div, mul_inv, inv_inv, div_eq_mul_inv]
    _ ≤ _ := this
lemma ZetaLowerBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (c : ℝ) (_ : 0 < c),
    ∀ (σ : ℝ)
    (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ico (1 - A / (Real.log |t|) ^ (9 : ℝ)) 1),
    c / (Real.log |t|) ^ (7 : ℝ) ≤ ‖riemannZeta (σ + t * I)‖ := by
  obtain ⟨A, hA, c, hc, h⟩ := ZetaLowerBndIco
  exact ⟨A, hA, c, hc, fun σ t ht hσ ↦ h σ t ht ⟨hσ.1, hσ.2.trans_le (le_add_of_nonneg_right
    (div_nonneg hA.1.le (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)))⟩⟩
def ZetaZeroFreeGenProp (n : ℝ) : Prop := ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)),
    ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|) (_ : σ ∈ Ico (1 - A / (Real.log |t|) ^ n) 1),
    riemannZeta (σ + t * I) ≠ 0
lemma ZetaZeroFree9 : ZetaZeroFreeGenProp 9 := by
  obtain ⟨A, hA, c, hc, h_lower⟩ := ZetaLowerBnd
  refine ⟨A, hA, ?_⟩
  intro σ t ht hσ h_zero
  have := h_lower σ t ht hσ
  rw [h_zero, norm_zero] at this
  have pos_bound : 0 < c / (Real.log |t|) ^ (7 : ℝ) := by
    apply div_pos hc
    apply Real.rpow_pos_of_pos
    apply Real.log_pos
    linarith
  linarith
lemma LogDerivZetaBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ico (1 - A / Real.log |t| ^ (9 : ℝ)) (1 + A / Real.log |t| ^ (9 : ℝ))),
      ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤ C * Real.log |t| ^ (9 : ℝ) := by
  obtain ⟨A, hA, C, hC, h⟩ := ZetaInvBnd
  obtain ⟨A', hA', C', hC', h'⟩ := ZetaDerivUpperBnd
  use min A A', ⟨lt_min hA.1 hA'.1, min_le_of_right_le hA'.2⟩, C * C', mul_pos hC hC'
  intro σ t t_gt ⟨σ_ge, σ_lt⟩
  have logt_gt : (1 : ℝ) < Real.log |t| := logt_gt_one t_gt.le
  have σ_ge' : 1 - A / Real.log |t| ^ (9 : ℝ) ≤ σ := by
    apply le_trans (tsub_le_tsub_left ?_ 1) σ_ge
    apply div_le_div_of_nonneg_right (min_le_left A A')
    apply Real.rpow_nonneg
    linarith
  have σ_ge'' : 1 - A' / Real.log |t| ≤ σ := by
    apply le_trans (tsub_le_tsub_left ?_ 1) σ_ge
    apply div_le_div₀ hA'.1.le (min_le_right A A') (lt_trans (by norm_num) logt_gt) ?_
    rw [← Real.rpow_one (Real.log |t|), ← Real.rpow_mul (by linarith), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le logt_gt.le Nat.one_le_ofNat
  replace h := h σ t t_gt ⟨σ_ge', by calc
    σ < 1 + min A A' / Real.log |t| ^ (9 : ℝ) := σ_lt
    _ ≤ 1 + A / Real.log |t| ^ (9 : ℝ) := by gcongr; simp⟩
  replace h' := h' σ t t_gt ⟨σ_ge'', by
   calc
    σ ≤ 1 + min A A' / Real.log |t| ^ (9 : ℝ) := by linarith [σ_lt]
    _ ≤ 1 + (1/2) / Real.log |t| ^ (9 : ℝ) := by gcongr; simp [Set.mem_Ioc] at hA' hA ⊢ ; simp [hA.2]
    _ ≤ 1 + (1/2) / 1 := by
          gcongr
          calc
            1 ≤ Real.log |t| := by linarith
            _ ≤ (Real.log |t|) ^ (9 : ℝ) := Real.self_le_rpow_of_one_le (by linarith) (by linarith)
    _ ≤ 2 := by linarith
    ⟩
  simp only [norm_div]
  convert! mul_le_mul h h' (by simp) ?_ using 1 <;> (norm_cast; ring_nf); positivity
lemma ZetaNoZerosInBox (T : ℝ) :
    ∃ (σ : ℝ) (_ : σ < 1), ∀ (t : ℝ) (_ : |t| ≤ T)
    (σ' : ℝ) (_ : σ' ≥ σ), riemannZeta (σ' + t * I) ≠ 0 := by
  obtain ⟨g, hg, g1, hζ⟩ := zetaExt
  have hK : (fun t : ℝ ↦ 1 + t * I) '' Icc (-T) T ⊆ g ⁻¹' {0}ᶜ := by
    rintro _ ⟨t, -, rfl⟩
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
    rcases eq_or_ne t 0 with rfl | h0
    · simp [g1]
    · intro e
      exact riemannZeta_ne_zero_of_one_le_re (s := 1 + t * I) (by simp)
        (by rw [hζ _ (by simpa using h0), e, zero_div])
  obtain ⟨δ, δ0, hδ⟩ := (isCompact_Icc.image (by fun_prop)).exists_thickening_subset_open
    (isOpen_compl_singleton.preimage hg.continuous) hK
  refine ⟨1 - δ / 2, by linarith, fun t ht σ' hσ' ↦ ?_⟩
  rcases le_or_gt 1 σ' with h | h
  · exact riemannZeta_ne_zero_of_one_le_re (by simpa using h)
  have hs : (σ' : ℂ) + t * I - 1 ≠ 0 := fun e ↦ h.ne (by simpa [sub_eq_zero] using congrArg re e)
  rw [hζ _ (sub_ne_zero.mp hs)]
  refine div_ne_zero (hδ (Metric.mem_thickening_iff.mpr ⟨1 + t * I, ⟨t, abs_le.mp ht, rfl⟩, ?_⟩)) hs
  rw [Complex.dist_eq, add_sub_add_right_eq_sub, ← ofReal_one, ← ofReal_sub, norm_real,
    Real.norm_eq_abs, abs_of_neg (by linarith)]
  linarith
lemma LogDerivZetaHoloOn {S : Set ℂ} (s_ne_one : 1 ∉ S)
    (nonzero : ∀ s ∈ S, riemannZeta s ≠ 0) :
    HolomorphicOn (fun s ↦ deriv riemannZeta s / riemannZeta s) S := by
  apply DifferentiableOn.div _ _ nonzero <;> intro s hs <;> apply DifferentiableAt.differentiableWithinAt
  · apply differentiableAt_deriv_riemannZeta
    exact ne_of_mem_of_not_mem hs s_ne_one
  · apply differentiableAt_riemannZeta
    exact ne_of_mem_of_not_mem hs s_ne_one
theorem LogDerivZetaHolcSmallT :
    ∃ (σ₂ : ℝ) (_ : σ₂ < 1), HolomorphicOn (fun (s : ℂ) ↦ deriv riemannZeta s / (riemannZeta s))
      (( [[ σ₂, 2 ]] ×ℂ [[ -3, 3 ]]) \ {1}) := by
  obtain ⟨σ₂, hσ₂_lt_one, hζ_ne_zero⟩ := ZetaNoZerosInBox 3
  refine ⟨σ₂, hσ₂_lt_one, ?_⟩
  let U := ([[σ₂, 2]] ×ℂ [[-3, 3]]) \ {1}
  have s_in_U_im_le3 : ∀ s ∈ U, |s.im| ≤ 3 := by
    intro s hs
    rw [Set.mem_sdiff_singleton] at hs
    rcases hs with ⟨hbox, _hne⟩
    rcases hbox with ⟨hre, him⟩
    simp only [Set.mem_preimage] at him
    obtain ⟨him_lower, him_upper⟩ := him
    apply abs_le.2
    simp only [neg_le_self_iff, Nat.ofNat_nonneg, inf_of_le_left] at him_lower
    simp only [neg_le_self_iff, Nat.ofNat_nonneg, sup_of_le_right] at him_upper
    exact ⟨him_lower, him_upper⟩
  have s_in_U_re_ges2 : ∀ s ∈ U, σ₂ ≤ s.re := by
    intro s hs
    rw [Set.mem_sdiff_singleton] at hs
    rcases hs with ⟨hbox, _hne⟩
    rcases hbox with ⟨hre, _him⟩
    simp only [Set.mem_preimage] at hre
    obtain ⟨hre_lower, hre_upper⟩ := hre
    have : min σ₂ 2 = σ₂ := by
      apply min_eq_left
      linarith [hσ₂_lt_one]
    rwa [← this]
  apply LogDerivZetaHoloOn
  · exact Set.notMem_sdiff_of_mem rfl
  · intro s hs
    rw[← re_add_im s]
    apply hζ_ne_zero
    · apply s_in_U_im_le3 _ hs
    · apply s_in_U_re_ges2 _ hs
lemma LogDerivZetaHolcSmallT' : ∃ (σ₂ : ℝ)
  (_ : σ₂ ∈ Ioo 0 1), HolomorphicOn (fun (s : ℂ) ↦ deriv riemannZeta s / (riemannZeta s))
    (( [[ σ₂, 2 ]] ×ℂ [[ -3, 3 ]]) \ {1}) := by
  obtain ⟨σ₂', σ₂'_lt_one, holo2'⟩ := LogDerivZetaHolcSmallT
  let σ₂ : ℝ := max σ₂' (1 / 2)
  have σ₂_pos : 0 < σ₂ := by bound
  have σ₂_lt_one : σ₂ < 1 := by bound
  refine ⟨σ₂, ⟨σ₂_pos, σ₂_lt_one⟩, holo2'.mono (fun s hs ↦ ?_)⟩
  simp only [neg_le_self_iff, Nat.ofNat_nonneg, uIcc_of_le, Set.mem_sdiff, mem_reProdIm, mem_Icc,
    mem_singleton_iff] at hs ⊢
  refine ⟨?_, hs.2⟩
  refine ⟨?_, hs.1.2⟩
  rcases hs.1.1 with ⟨left, right⟩
  constructor
  · apply le_trans _ left
    apply min_le_min_right
    apply le_max_left
  · rw [max_eq_right (by linarith)] at right ⊢
    exact right
def LogDerivZetaHolcLargeTGenProp (n : ℝ) : Prop := ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)),
    ∀ (T : ℝ) (_ : 3 ≤ T),
    HolomorphicOn (fun (s : ℂ) ↦ deriv riemannZeta s / (riemannZeta s))
      (( (Icc ((1 : ℝ) - A / Real.log T ^ n) 2)  ×ℂ (Icc (-T) T) ) \ {1})
lemma LogDerivZetaHolcLargeTGen {n : ℝ} (ZetaZeroFree : ZetaZeroFreeGenProp n) (n_pos : 0 < n) :
  LogDerivZetaHolcLargeTGenProp n := by
  obtain ⟨A, A_inter, restOfZetaZeroFree⟩ := ZetaZeroFree
  obtain ⟨σ₁, σ₁_lt_one, noZerosInBox⟩ := ZetaNoZerosInBox 3
  let A₀ := min A ((1 - σ₁) * Real.log 3 ^ n)
  refine ⟨A₀, ?_, ?_⟩
  · constructor
    · apply lt_min A_inter.1
      bound
    · exact le_trans (min_le_left _ _) A_inter.2
  intro T hT
  apply LogDerivZetaHoloOn
  · exact Set.notMem_sdiff_of_mem rfl
  intro s hs
  rcases le_or_gt 1 s.re with one_le|lt_one
  · exact riemannZeta_ne_zero_of_one_le_re one_le
  rw [← re_add_im s]
  have := Complex.mem_reProdIm.mp hs.1
  rcases lt_or_ge 3 |s.im| with gt3|le3
  · apply restOfZetaZeroFree _ _ gt3
    refine ⟨?_, lt_one⟩
    calc
      _ ≤ 1 - A₀ / Real.log T ^ n := by
        gcongr
        · exact A_inter.1.le
        · bound
        · bound
        · bound
        · exact abs_le.mpr ⟨this.2.1, this.2.2⟩
      _ ≤ _:= by exact this.1.1
  · apply noZerosInBox _ le3
    calc
      _ ≥ 1 - A₀ / Real.log T ^ n := by exact this.1.1
      _ ≥ 1 - A₀ / Real.log 3 ^ n := by
        gcongr
        apply le_min A_inter.1.le
        bound
      _ ≥ 1 - (((1 - σ₁) * Real.log 3 ^ n)) / Real.log 3 ^ n := by
        gcongr
        apply min_le_right
      _ = _ := by field_simp; simp
theorem LogDerivZetaHolcLargeT9 : LogDerivZetaHolcLargeTGenProp 9 := by
  apply LogDerivZetaHolcLargeTGen ZetaZeroFree9 Nat.ofNat_pos'
theorem summable_complex_then_summable_real_part (f : ℕ → ℂ)
    (h : Summable f) : Summable (fun n ↦ (f n).re) := by
  rcases h with ⟨s, hs⟩
  exact ⟨s.re,  hasSum_re hs⟩
open ArithmeticFunction (vonMangoldt)
open scoped ComplexOrder in
theorem dlog_riemannZeta_bdd_on_vertical_lines_generalized
    (σ₀ σ₁ t : ℝ) (σ₀_gt_one : 1 < σ₀) (σ₀_lt_σ₁ : σ₀ ≤ σ₁) :
    ‖(- deriv riemannZeta (σ₁ + t * I) / riemannZeta (σ₁ + t * I))‖ ≤ ‖deriv riemannZeta σ₀ / riemannZeta σ₀‖ := by
  let s₁ := σ₁ + t * I
  have s₁_re_eq_sigma : s₁.re = σ₁ := by
    rw [add_re, ofReal_re, mul_I_re, ofReal_im]
    ring
  have s₀_re_eq_sigma : (↑σ₀ : ℂ).re = σ₀ := by
    rw [ofReal_re]
  let s₀ := σ₀
  have σ₁_gt_one : 1 < σ₁ := by exact lt_of_le_of_lt' σ₀_lt_σ₁ σ₀_gt_one
  have s₀_gt_one : 1 < (↑σ₀ : ℂ).re := by exact σ₀_gt_one
  have s₁_re_geq_one : 1 < s₁.re := by exact lt_of_lt_of_eq σ₁_gt_one (id (Eq.symm s₁_re_eq_sigma))
  rw [← (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₁_re_geq_one)]
  unfold LSeries
  have summable_von_mangoldt_at_σ₀ : Summable (fun i ↦ LSeries.term (fun n ↦ ↑(vonMangoldt n)) σ₀ i) := by
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt σ₀_gt_one
  have summable_re_von_mangoldt_at_σ₀ :
      Summable (fun i ↦ (LSeries.term (fun n ↦ ↑(vonMangoldt n)) σ₀ i).re) := by
    exact summable_complex_then_summable_real_part (LSeries.term (fun n ↦ ↑(vonMangoldt n)) σ₀)
      summable_von_mangoldt_at_σ₀
  have summable_abs_value : Summable (fun i ↦ ‖LSeries.term (fun n ↦ ↑(vonMangoldt n)) s₁ i‖) := by
    rw [summable_norm_iff]
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt s₁_re_geq_one
  apply le_trans <| norm_tsum_le_tsum_norm summable_abs_value
  rw [← norm_neg, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₀_gt_one]
  unfold LSeries
  rw [← re_eq_norm.mpr, re_tsum summable_von_mangoldt_at_σ₀]
  · apply Summable.tsum_mono summable_abs_value summable_re_von_mangoldt_at_σ₀
    intro n
    beta_reduce
    apply le_trans <| LSeries.norm_term_le_of_re_le_re (s := σ₀) _ _ _
    · rw [re_eq_norm.mpr]
      apply LSeries.term_nonneg
      exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
    · rwa [s₁_re_eq_sigma, s₀_re_eq_sigma]
  · apply tsum_nonneg
    intro n
    apply LSeries.term_nonneg
    exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
theorem triv_bound_zeta :  ∃C ≥ 0, ∀(σ₀ t : ℝ), 1 < σ₀ →
    ‖- deriv riemannZeta (σ₀ + t * I) / riemannZeta (σ₀ + t * I)‖ ≤ (σ₀ - 1)⁻¹ + C := by
  obtain ⟨c, hc⟩ := riemannZetaLogDerivResidueBigO.bound
  obtain ⟨ε, ε0, h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hc)
  have key (σ : ℝ) (h1 : 1 < σ) (h2 : σ < 1 + ε) :
      ‖deriv riemannZeta σ / riemannZeta σ‖ ≤ (σ - 1)⁻¹ + c := by
    have e : ‖((σ : ℂ) - 1)⁻¹‖ = (σ - 1)⁻¹ := by
      rw [norm_inv, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
    have := @h σ (by rw [Complex.dist_eq, ← ofReal_one, ← ofReal_sub, norm_real,
      Real.norm_of_nonneg (by linarith)]; linarith) (by simpa using h1.ne')
    simp only [Pi.sub_apply, Pi.div_apply, Pi.neg_apply, Pi.one_apply, norm_one, mul_one] at this
    have h3 := norm_sub_norm_le (-deriv riemannZeta σ / riemannZeta σ) ((σ : ℂ) - 1)⁻¹
    rw [neg_div] at this h3
    rw [norm_neg, e] at h3
    linarith
  refine ⟨(ε / 2)⁻¹ + |c|, by positivity, fun σ₀ t hσ ↦ ?_⟩
  have := le_abs_self c
  rcases le_or_gt σ₀ (1 + ε / 2) with h' | h'
  · linarith [dlog_riemannZeta_bdd_on_vertical_lines_generalized σ₀ σ₀ t hσ le_rfl, key σ₀ hσ (by linarith),
      inv_nonneg.mpr (by linarith : 0 ≤ ε / 2)]
  · have := key (1 + ε / 2) (by linarith) (by linarith)
    rw [add_sub_cancel_left] at this
    linarith [dlog_riemannZeta_bdd_on_vertical_lines_generalized (1 + ε / 2) σ₀ t (by linarith) h'.le,
      inv_nonneg.mpr (by linarith : 0 ≤ σ₀ - 1)]
def LogDerivZetaBndUnifGenProp (n₁ n₂ : ℝ) : Prop := ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2))
  (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ici (1 - A / Real.log |t| ^ n₁)), ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤
      C * Real.log |t| ^ n₂
lemma LogDerivZetaBndUnif99 : LogDerivZetaBndUnifGenProp 9 9 := by
  obtain ⟨A, hA, C, hC, h₁⟩ := LogDerivZetaBnd
  obtain ⟨D, hD, h₂⟩ := triv_bound_zeta
  refine ⟨A, hA, (1 + C + D) * A⁻¹, by have := hA.1; positivity, fun σ t ht hσ ↦ ?_⟩
  have hL : 0 < Real.log |t| ^ (9 : ℝ) :=
    one_pos.trans ((logt_gt_one ht.le).trans_le (ZetaInvBnd_aux (logt_gt_one ht.le)))
  have hA1 : 1 ≤ A⁻¹ := (one_le_inv₀ hA.1).mpr (by linarith [hA.2])
  have hAL : 1 ≤ A⁻¹ * Real.log |t| ^ (9 : ℝ) := by
    nlinarith [(logt_gt_one ht.le).trans_le (ZetaInvBnd_aux (logt_gt_one ht.le))]
  have h5 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hL.le hA1) hC.le
  have h6 := le_mul_of_one_le_right hD hAL
  rcases lt_or_ge σ (1 + A / Real.log |t| ^ (9 : ℝ)) with h | h
  · linarith [h₁ σ t ht ⟨hσ, h⟩]
  have h3 := h₂ σ t (by linarith [div_pos hA.1 hL])
  rw [neg_div, norm_neg] at h3
  have h4 : (σ - 1)⁻¹ ≤ A⁻¹ * Real.log |t| ^ (9 : ℝ) := by
    rw [← div_eq_inv_mul, ← inv_div]; exact inv_anti₀ (div_pos hA.1 hL) (by linarith)
  linarith [mul_pos hC (one_pos.trans_le hAL)]
end PNT_ZetaBounds
section PNT_SmoothExistence

open MeasureTheory Set Real

open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]

lemma SmoothExistence :
    ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
    ν.support ⊆ Icc (1 / 2) 2 ∧ ∫ x in Ici 0, ν x / x = 1 := by
  suffices h : ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
      ν.support ⊆ Set.Icc (1 / 2) 2 ∧ 0 < ∫ x in Set.Ici 0, ν x / x by
    obtain ⟨ν, hν, hνnonneg, hνsupp, hνpos⟩ := h
    let c := (∫ x in Ici 0, ν x / x)
    use fun y ↦ ν y / c
    refine ⟨hν.div_const c, fun y ↦ div_nonneg (hνnonneg y) (le_of_lt hνpos), ?_, ?_⟩
    · rw [Function.support_div, Function.support_const (ne_of_lt hνpos).symm, inter_univ]
      convert hνsupp
    · simp only [div_right_comm _ c _, integral_div c, div_self <| ne_of_gt hνpos, c]
  have := smooth_urysohn_support_Ioo (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 2)
    (by linarith) (by linarith)
  obtain ⟨ν, hνContDiff, _, hν0, hν1, hνSupport⟩ := this
  use ν, hνContDiff
  unfold indicator at hν0 hν1
  simp only [mem_Icc, Pi.one_apply, Pi.le_def, mem_Ioo] at hν0 hν1
  simp only [hνSupport, subset_def, mem_Ioo, mem_Icc, and_imp]
  split_ands
  · exact fun x ↦ le_trans (by simp [apply_ite]) (hν0 x)
  · exact fun y hy hy' ↦ ⟨by linarith, by linarith⟩
  · rw [integral_pos_iff_support_of_nonneg]
    · simp only [Function.support_div, measurableSet_Ici, Measure.restrict_apply',
        hνSupport, Function.support_id']
      have : (Ioo (1 / 2 : ℝ) 2 ∩ {0}ᶜ ∩ Ici 0) = Ioo (1 / 2) 2 := by
        ext x
        simp only [one_div, mem_inter_iff, mem_Ioo, mem_compl_iff, mem_singleton_iff, mem_Ici]
        bound
      simp only [this, volume_Ioo, ENNReal.ofReal_pos, sub_pos, gt_iff_lt]
      linarith
    · simp_rw [Pi.le_def, Pi.zero_apply]
      intro y
      by_cases h : y ∈ Function.support ν
      · apply div_nonneg <| le_trans (by simp [apply_ite]) (hν0 y)
        rw [hνSupport, mem_Ioo] at h
        linarith [h.left]
      · simp only [Function.mem_support, ne_eq, not_not] at h
        simp [h]
    · have : (fun x ↦ ν x / x).support ⊆ Icc (1 / 2) 2 := by
        rw [Function.support_div, hνSupport]
        exact (inter_subset_left).trans Ioo_subset_Icc_self
      apply (integrableOn_iff_integrable_of_support_subset this).mp
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply hνContDiff.continuous.continuousOn.div continuousOn_id ?_
      simp only [mem_Icc, ne_eq, and_imp, id_eq]
      intros; linarith

end PNT_SmoothExistence

section PNT_MellinCalculus

open scoped ContDiff

theorem MeasureTheory.setIntegral_integral_swap {α : Type*} {β : Type*} {E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : MeasureTheory.Measure α}
    {ν : MeasureTheory.Measure β} [NormedAddCommGroup E]
    [MeasureTheory.SigmaFinite ν] [NormedSpace ℝ E] [MeasureTheory.SigmaFinite μ]
    (f : α → β → E) {s : Set α} {t : Set β}
    (hf : IntegrableOn (f.uncurry) (s ×ˢ t) (μ.prod ν)) :
    (∫ (x : α) in s, ∫ (y : β) in t, f x y ∂ν ∂μ)
      = ∫ (y : β) in t, ∫ (x : α) in s, f x y ∂μ ∂ν := by
  apply integral_integral_swap
  convert hf.integrable
  exact Measure.prod_restrict s t

open Complex Topology Filter Real MeasureTheory Set

variable {𝕂 : Type*} [RCLike 𝕂]

lemma MeasureTheory.integral_comp_mul_right_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (y * a) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  have := integral_comp_mul_right_Ioi (fun y ↦ f y / y) 0 ha
  simp only [RCLike.ofReal_mul, zero_mul, eq_inv_smul_iff₀ (ne_of_gt ha)] at this
  rw [← integral_smul] at this
  rw [← this, setIntegral_congr_fun (by simp)]
  intro _ _
  simp only [RCLike.real_smul_eq_coe_mul]
  rw [mul_comm (a : 𝕂), div_mul, mul_div_assoc, div_self ?_, mul_one]
  exact (RCLike.ofReal_ne_zero).mpr <| ne_of_gt ha

lemma MeasureTheory.integral_comp_mul_left_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (a * y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  convert integral_comp_mul_right_I0i_haar f ha using 5; ring

lemma MeasureTheory.integral_comp_rpow_I0i_haar_real (f : ℝ → ℝ) {p : ℝ} (hp : p ≠ 0) :
    ∫ (y : ℝ) in Ioi 0, |p| * f (y ^ p) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  rw [← integral_comp_rpow_Ioi (fun y ↦ f y / y) hp, setIntegral_congr_fun (by simp)]
  intro y hy
  have ypos : 0 < y := mem_Ioi.mp hy
  simp only [rpow_sub_one ypos.ne', smul_eq_mul]
  field_simp

lemma MeasureTheory.integral_comp_inv_I0i_haar (f : ℝ → 𝕂) :
    ∫ (y : ℝ) in Ioi 0, f (1 / y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  have := integral_comp_rpow_Ioi (fun y ↦ f y / y) (p := -1) (by simp)
  rw [← this, setIntegral_congr_fun (by simp)]
  intro y hy
  have : (y : 𝕂) ≠ 0 := (RCLike.ofReal_ne_zero).mpr <| LT.lt.ne' hy
  simp only [abs_neg, abs_one, rpow_neg_one, map_inv₀, div_inv_eq_mul,
    RCLike.real_smul_eq_coe_mul, RCLike.algebraMap_eq_ofReal]
  ring_nf
  simp [field]

lemma MeasureTheory.integral_comp_div_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (a / y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  calc
    _ = ∫ (y : ℝ) in Ioi 0, f (a * y) / y := ?_
    _ = _ := integral_comp_mul_left_I0i_haar f ha
  convert (integral_comp_inv_I0i_haar fun y ↦ f (a * (1 / y))).symm using 4
  · rw [mul_one_div]
  · rw [one_div_one_div]

@[simp]
lemma Function.support_abs {α : Type*} (f : α → 𝕂) :
    (fun x ↦ ‖f x‖).support = f.support := by
  simp only [support, ne_eq]; simp_rw [norm_ne_zero_iff]

@[simp]
lemma Function.support_ofReal {f : ℝ → ℝ} :
    (fun x ↦ ((f x) : ℂ)).support = f.support := by
  apply Function.support_comp_eq (g := ofReal); simp

lemma Function.support_mul_subset_of_subset {s : Set ℝ} {f g : ℝ → 𝕂}
    (fSupp : f.support ⊆ s) : (f * g).support ⊆ s := by
  simp_rw [support_mul', inter_subset, subset_union_of_subset_right fSupp]

lemma Function.support_deriv_subset_Icc {a b : ℝ} {f : ℝ → 𝕂}
    (fSupp : f.support ⊆ Set.Icc a b) :
    (deriv f).support ⊆ Set.Icc a b := by
    have := support_deriv_subset (f := fun x ↦ f x)
    dsimp [tsupport] at this
    have := subset_trans this <| closure_mono fSupp
    rwa [closure_Icc] at this

lemma SetIntegral.integral_eq_integral_inter_of_support_subset {μ : Measure ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Set ℝ} {f : ℝ → E} (h : f.support ⊆ t) (ht : MeasurableSet t) :
    ∫ x in s, f x ∂μ = ∫ x in s ∩ t, f x ∂μ := by
  rw [← setIntegral_indicator ht, indicator_eq_self.2 h]

lemma SetIntegral.integral_eq_integral_inter_of_support_subset_Icc {a b} {μ : Measure ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {f : ℝ → E} (h : f.support ⊆ Icc a b) (hs : Icc a b ⊆ s) :
    ∫ x in s, f x ∂μ = ∫ x in Icc a b, f x ∂μ := by
  rw [SetIntegral.integral_eq_integral_inter_of_support_subset h measurableSet_Icc,
      inter_eq_self_of_subset_right hs]

lemma intervalIntegral.norm_integral_le_of_norm_le_const' {a b C : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hab : a ≤ b) (h : ∀ x ∈ (Icc a b), ‖f x‖ ≤ C) :
    ‖∫ x in a..b, f x‖ ≤ C * |b - a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  exact fun x hx ↦ h x <| mem_Icc_of_Ioc <| uIoc_of_le hab ▸ hx

lemma Filter.TendstoAtZero_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂) (ha : 0 < a)
    (fSupp : f.support ⊆ Set.Icc a b) :
    Tendsto f (𝓝[>]0) (𝓝 0) := by
  apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
  filter_upwards [Ioo_mem_nhdsGT ha] with c hc; replace hc := (mem_Ioo.mp hc).2
  have h : c ∉ Icc a b := fun h ↦ by linarith [mem_Icc.mp h]
  convert mt (Function.support_subset_iff.mp fSupp c) h; simp

lemma Filter.TendstoAtTop_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂)
    (fSupp : f.support ⊆ Set.Icc a b) :
    Tendsto f atTop (𝓝 0) := by
  apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
  filter_upwards [Ioi_mem_atTop b] with c hc; rw [mem_Ioi] at hc
  have h : c ∉ Icc a b := fun h ↦ by linarith [mem_Icc.mp h]
  convert mt (Function.support_subset_iff.mp fSupp c) h; simp

lemma Filter.BigO_zero_atZero_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂) (ha : 0 < a)
    (fSupp : f.support ⊆ Set.Icc a b) :
    f =O[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
  refine Eventually.isBigO ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < a)] with c hc
  refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
  exact fun h ↦ by linarith [mem_Icc.mp h, (mem_Ioo.mp hc).2]

lemma Filter.BigO_zero_atTop_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂)
    (fSupp : f.support ⊆ Set.Icc a b) :
    f =O[atTop] fun _ ↦ (0 : ℝ) := by
  refine Eventually.isBigO ?_
  filter_upwards [Ioi_mem_atTop b] with c hc; replace hc := mem_Ioi.mp hc
  refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
  exact fun h ↦ by linarith [mem_Icc.mp h]

lemma deriv.ofReal_comp' {f : ℝ → ℝ} :
    deriv (fun x : ℝ ↦ (f x : ℂ)) = (fun x ↦ ((deriv f) x : ℂ)) :=
  funext fun _ ↦ deriv.ofReal_comp

lemma PartialIntegration (f g : ℝ → ℂ)
    (fDiff : DifferentiableOn ℝ f (Ioi 0))
    (gDiff : DifferentiableOn ℝ g (Ioi 0))
    (fDerivgInt : IntegrableOn (f * deriv g) (Ioi 0))
    (gDerivfInt : IntegrableOn (deriv f * g) (Ioi 0))
    (lim_at_zero : Tendsto (f * g) (𝓝[>] 0) (𝓝 0))
    (lim_at_inf : Tendsto (f * g) atTop (𝓝 0)) :
    ∫ x in Ioi 0, f x * deriv g x = -∫ x in Ioi 0, deriv f x * g x := by
  simpa using integral_Ioi_mul_deriv_eq_deriv_mul
    (fun x hx ↦ fDiff.hasDerivAt (Ioi_mem_nhds hx))
    (fun x hx ↦ gDiff.hasDerivAt (Ioi_mem_nhds hx))
    fDerivgInt gDerivfInt lim_at_zero lim_at_inf

lemma PartialIntegration_of_support_in_Icc {a b : ℝ} (f g : ℝ → ℂ) (ha : 0 < a)
    (h : a ≤ b)
    (fSupp : f.support ⊆ Set.Icc a b)
    (fDiff : DifferentiableOn ℝ f (Ioi 0))
    (gDiff : DifferentiableOn ℝ g (Ioi 0))
    (fderivCont : ContinuousOn (deriv f) (Ioi 0))
    (gderivCont : ContinuousOn (deriv g) (Ioi 0)) :
    ∫ x in Ioi 0, f x * deriv g x = -∫ x in Ioi 0, deriv f x * g x := by
  have Icc_sub : Icc a b ⊆ Ioi 0 := (Icc_subset_Ioi_iff h).mpr ha
  have fderivSupp := Function.support_deriv_subset_Icc fSupp
  have fgSupp : (f * g).support ⊆ Icc a b := Function.support_mul_subset_of_subset fSupp
  have fDerivgInt : IntegrableOn (f * deriv g) (Ioi 0) := by
    apply (integrableOn_iff_integrable_of_support_subset <|
           Function.support_mul_subset_of_subset fSupp).mp
    exact fDiff.continuousOn.mono Icc_sub |>.mul (gderivCont.mono Icc_sub) |>.integrableOn_Icc
  have gDerivfInt : IntegrableOn (deriv f * g) (Ioi 0) := by
    apply (integrableOn_iff_integrable_of_support_subset <|
           Function.support_mul_subset_of_subset fderivSupp).mp
    exact fderivCont.mono Icc_sub |>.mul (gDiff.continuousOn.mono Icc_sub) |>.integrableOn_Icc
  have lim_at_zero : Tendsto (f * g) (𝓝[>]0) (𝓝 0) :=
    TendstoAtZero_of_support_in_Icc (f * g) ha fgSupp
  have lim_at_inf : Tendsto (f * g) atTop (𝓝 0) := TendstoAtTop_of_support_in_Icc (f * g) fgSupp
  apply PartialIntegration f g fDiff gDiff fDerivgInt gDerivfInt lim_at_zero lim_at_inf

noncomputable def MellinConvolution (f g : ℝ → 𝕂) (x : ℝ) : 𝕂 :=
  ∫ y in Ioi 0, f y * g (x / y) / y

lemma MellinConvolutionSymmetric (f g : ℝ → 𝕂) {x : ℝ} (xpos : 0 < x) :
    MellinConvolution f g x = MellinConvolution g f x := by
  unfold MellinConvolution
  calc
    _ = ∫ y in Ioi 0, f (y * x) * g (1 / y) / y := ?_
    _ = _ := ?_
  · rw [← integral_comp_mul_right_I0i_haar (fun y ↦ f y * g (x / y)) xpos]
    simp [div_mul_cancel_right₀ <| ne_of_gt xpos]
  · convert (integral_comp_inv_I0i_haar fun y ↦ f (y * x) * g (1 / y)).symm using 3
    rw [one_div_one_div, mul_comm, mul_comm_div, one_mul]

lemma MellinConvolutionTransform (f g : ℝ → ℂ) (s : ℂ)
    (hf : IntegrableOn (fun x y ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)).uncurry
      (Ioi 0 ×ˢ Ioi 0)) :
    mellin (MellinConvolution f g) s = mellin f s * mellin g s := by
  dsimp [mellin, MellinConvolution]
  set f₁ : ℝ × ℝ → ℂ :=
    fun ⟨x, y⟩ ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)
  calc
    _ = ∫ (x : ℝ) in Ioi 0, ∫ (y : ℝ) in Ioi 0, f₁ (x, y) := ?_
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0, f₁ (x, y) :=
        setIntegral_integral_swap _ hf
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * g (x / y) / ↑y * ↑x ^ (s - 1) := rfl
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * g (x * y / y) / ↑y * ↑(x * y) ^ (s - 1) * y := ?_
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * ↑y ^ (s - 1) * (g x * ↑x ^ (s - 1)) := ?_
    _ = ∫ (y : ℝ) in Ioi 0,
        f y * ↑y ^ (s - 1) * ∫ (x : ℝ) in Ioi 0, g x * ↑x ^ (s - 1) := ?_
    _ = _ := integral_mul_const _ _
  <;> try (rw [setIntegral_congr_fun (by simp)]; intro y hy; simp only [ofReal_mul])
  · simp only [integral_mul_const, f₁, mul_comm]
  · simp only [integral_mul_const]
    have := integral_comp_mul_right_Ioi
      (fun x ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)) 0 hy
    have y_ne_zeroℂ : (y : ℂ) ≠ 0 := slitPlane_ne_zero (Or.inl hy)
    field_simp at this ⊢
    simp only [ofReal_mul, one_div, mul_zero, real_smul, ofReal_inv, field] at this ⊢
    rw [← this]
    field_simp
    congr with x
    ring_nf
  · rw [setIntegral_congr_fun (by simp)]
    intro x hx
    have y_ne_zeroℝ : y ≠ 0 := ne_of_gt (mem_Ioi.mp hy)
    have y_ne_zeroℂ : (y : ℂ) ≠ 0 := by exact_mod_cast y_ne_zeroℝ
    field_simp
    rw [mul_cpow_ofReal_nonneg hy.le hx.le]
    ring
  · apply integral_const_mul
  · congr <;> ext <;> ring

lemma MellinOfPsi_aux {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2)
    {s : ℂ} (hs : s ≠ 0) :
    ∫ (x : ℝ) in Ioi 0, (ν x) * (x : ℂ) ^ (s - 1) =
    - (1 / s) * ∫ (x : ℝ) in Ioi 0, (deriv ν x) * (x : ℂ) ^ s := by
  let g (s : ℂ) := fun (x : ℝ)  ↦ x ^ s / s
  have gderiv {s : ℂ} (hs : s ≠ 0) {x: ℝ} (hx : x ∈ Ioi 0) :
      deriv (g s) x = x ^ (s - 1) := by
    have := HasDerivAt.cpow_const (c := s) (hasDerivAt_id (x : ℂ)) (Or.inl hx)
    simp_rw [mul_one, id_eq] at this
    rw [deriv_div_const, deriv.comp_ofReal (e := fun x ↦ x ^ s)]
    · rw [this.deriv, mul_div_right_comm, div_self hs, one_mul]
    · apply hasDerivAt_deriv_iff.mp
      simp only [this.deriv, this]
  calc
    _ =  ∫ (x : ℝ) in Ioi 0, ↑(ν x) * deriv (@g s) x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv (fun x ↦ ↑(ν x)) x * @g s x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv ν x * @g s x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv ν x * x ^ s / s := by simp only [mul_div, g]
    _ = _ := ?_
  · rw [setIntegral_congr_fun (by simp)]
    intro _ hx
    simp only [gderiv hs hx]
  · apply PartialIntegration_of_support_in_Icc (ν ·) (g s)
      (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
    · simpa only [Function.support_subset_iff, ne_eq, ofReal_eq_zero]
    · exact (Differentiable.ofReal_comp_iff.mpr
        (diffν.differentiable (by norm_num))).differentiableOn
    · refine DifferentiableOn.div_const ?_ s
      intro a ha
      refine DifferentiableAt.comp_ofReal (e := fun x ↦ x ^ s) ?_ |>.differentiableWithinAt
      apply differentiableAt_fun_id.cpow (differentiableAt_const s) <| by exact Or.inl ha
    · simp only [deriv.ofReal_comp']
      exact continuous_ofReal.comp (diffν.continuous_deriv (by norm_num)) |>.continuousOn
    · apply ContinuousOn.congr (f := fun (x : ℝ) ↦ (x : ℂ) ^ (s - 1)) ?_
        fun x hx ↦ gderiv hs hx
      exact Continuous.continuousOn (by continuity) |>.cpow continuousOn_const (by simp)
  · congr; funext; congr
    apply (hasDerivAt_deriv_iff.mpr ?_).ofReal_comp.deriv
    exact diffν.contDiffAt.differentiableAt (by norm_num)
  · simp only [neg_mul, neg_inj]
    conv => lhs; rhs; intro; rw [← mul_one_div, mul_comm]
    rw [integral_const_mul]

lemma MellinOfPsi {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2) :
    ∃ C > 0, ∀ (σ₁ : ℝ) (_ : 0 < σ₁) (s : ℂ) (_ : σ₁ ≤ s.re) (_ : s.re ≤ 2),
    ‖mellin (fun x ↦ (ν x : ℂ)) s‖ ≤ C * ‖s‖⁻¹ := by
  let f := fun (x : ℝ) ↦ ‖deriv ν x‖
  have cont : ContinuousOn f (Icc (1 / 2) 2) :=
    (Continuous.comp (by continuity) <| diffν.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨a, _, max⟩ := isCompact_Icc.exists_isMaxOn (f := f) (by norm_num) cont
  let σ₂ : ℝ := 2
  let C : ℝ := f a * 2 ^ σ₂ * (3 / 2)
  have mainBnd : ∀ (σ₁ : ℝ), 0 < σ₁ → ∀ (s : ℂ), σ₁ ≤ s.re → s.re ≤ 2 →
      ‖mellin (fun x ↦ (ν x : ℂ)) s‖ ≤ C * ‖s‖⁻¹ := by
    intro σ₁ σ₁pos s hs₁ hs₂
    have s_ne_zero: s ≠ 0 := fun h ↦ by linarith [zero_re ▸ h ▸ hs₁]
    simp only [mellin, f, MellinOfPsi_aux diffν suppν s_ne_zero, norm_mul, smul_eq_mul, mul_comm]
    gcongr
    · simp
    calc
      _ ≤ ∫ (x : ℝ) in Ioi 0, ‖(deriv ν x * (x : ℂ) ^ s)‖ := ?_
      _ = ∫ (x : ℝ) in Icc (1 / 2) 2, ‖(deriv ν x * (x : ℂ) ^ s)‖ := ?_
      _ ≤ ‖∫ (x : ℝ) in Icc (1 / 2) 2, ‖(deriv ν x * (x : ℂ) ^ s)‖‖ :=
          le_abs_self _
      _ ≤ _ := ?_
    · simp_rw [norm_integral_le_integral_norm]
    · apply SetIntegral.integral_eq_integral_inter_of_support_subset_Icc
      · simp only [Function.support_abs, Function.support_mul, Function.support_ofReal]
        apply subset_trans (by apply inter_subset_left) <| Function.support_deriv_subset_Icc suppν
      · exact (Icc_subset_Ioi_iff (by norm_num)).mpr (by norm_num)
    · have := intervalIntegral.norm_integral_le_of_norm_le_const' (C := f a * 2 ^ σ₂)
        (f := fun x ↦ f x * ‖(x : ℂ) ^ s‖) (a := (1 / 2 : ℝ)) ( b := 2) (by norm_num) ?_
      · simp only [Real.norm_eq_abs, norm_real, norm_mul] at this ⊢
        rwa [(by norm_num: |(2 : ℝ) - 1 / 2| = 3 / 2),
            intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at this
      · intro x hx;
        have f_bound := isMaxOn_iff.mp max x hx
        have pow_bound : ‖(x : ℂ) ^ s‖ ≤ 2 ^ σ₂ := by
          rw [norm_cpow_eq_rpow_re_of_pos (by linarith [mem_Icc.mp hx])]
          have xpos : 0 ≤ x := by linarith [(mem_Icc.mp hx).1]
          have h := rpow_le_rpow xpos (mem_Icc.mp hx).2 (by linarith : 0 ≤ s.re)
          exact le_trans h <| rpow_le_rpow_of_exponent_le (by norm_num) hs₂
        convert! mul_le_mul f_bound pow_bound (norm_nonneg _) ?_ using 1 <;> simp [f]
  have Cnonneg : 0 ≤ C := by
    have hh := mainBnd 1 (by norm_num) ((3 : ℂ) / 2) (by norm_num) (by norm_num)
    have hhh : 0 ≤ ‖mellin (fun x ↦ (ν x : ℂ)) ((3 : ℂ) / 2)‖ := by positivity
    have hhhh : 0 < ‖(3 : ℂ) / 2‖⁻¹ := by norm_num
    have := hhh.trans hh
    exact (mul_nonneg_iff_of_pos_right hhhh).mp this
  by_cases CeqZero : C = 0
  · refine ⟨1, by linarith, ?_⟩
    intro ε εpos s hs₁ hs₂
    have := mainBnd ε εpos s hs₁ hs₂
    rw [CeqZero, zero_mul] at this
    have : 0 ≤ 1 * ‖s‖⁻¹ := by positivity
    linarith
  · exact ⟨C, lt_of_le_of_ne Cnonneg fun a ↦ CeqZero (id (Eq.symm a)), mainBnd⟩

noncomputable def DeltaSpike (ν : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ :=
  fun x ↦ ν (x ^ (1 / ε)) / ε

lemma DeltaSpikeMass {ν : ℝ → ℝ} (mass_one : ∫ x in Ioi 0, ν x / x = 1) {ε : ℝ}
    (εpos : 0 < ε) : ∫ x in Ioi 0, ((DeltaSpike ν ε) x) / x = 1 :=
  calc
    _ = ∫ (x : ℝ) in Ioi 0, (|1/ε| * x ^ (1 / ε - 1)) •
      ((fun z ↦ (ν z) / z) (x ^ (1 / ε))) := by
      apply setIntegral_congr_ae measurableSet_Ioi
      filter_upwards with x hx
      simp only [smul_eq_mul, abs_of_pos (one_div_pos.mpr εpos)]
      symm; calc
        _ = (ν (x ^ (1 / ε)) / x ^ (1 / ε)) * x ^ (1 / ε - 1) * (1 / ε) := by ring
        _ = _ := by rw [rpow_sub hx, rpow_one]
        _ = (ν (x ^ (1 / ε)) / x ^ (1 / ε) * x ^ (1 / ε) / x) * (1/ ε) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ (ne_of_gt (rpow_pos_of_pos hx (1/ε)))]
        _ = (ν (x ^ (1 / ε)) / ε / x) := by ring
    _ = 1 := by
      rw [integral_comp_rpow_Ioi (fun z ↦ (ν z) / z), ← mass_one]
      simp only [ne_eq, div_eq_zero_iff, one_ne_zero, εpos.ne', or_self, not_false_eq_true]

lemma DeltaSpikeSupport_aux {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    (fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x).support ⊆ Icc (2 ^ (-ε)) (2 ^ ε) := by
  unfold DeltaSpike
  simp only [one_div, Function.support_subset_iff, ne_eq, ite_eq_left_iff, not_lt, div_eq_zero_iff,
    not_forall, exists_prop, mem_Icc, and_imp]
  intro x hx h; push Not at h
  have := suppν <| Function.mem_support.mpr h.1
  simp only [one_div, mem_Icc] at this
  have hl := (le_rpow_inv_iff_of_pos (by norm_num) hx εpos).mp this.1
  rw [inv_rpow (by norm_num) ε, ← rpow_neg (by norm_num)] at hl
  refine ⟨hl, (rpow_inv_le_iff_of_pos ?_ (by norm_num) εpos).mp this.2⟩
  linarith [(by apply rpow_nonneg (by norm_num) : 0 ≤ (2 : ℝ) ^ (-ε))]

lemma DeltaSpikeSupport' {ν : ℝ → ℝ} {ε x : ℝ} (εpos : 0 < ε) (xnonneg : 0 ≤ x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    DeltaSpike ν ε x ≠ 0 → x ∈ Icc (2 ^ (-ε)) (2 ^ ε) := by
  intro h
  have : (fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x) x = DeltaSpike ν ε x := by
    simp [xnonneg]
  rw [← this] at h
  exact (Function.support_subset_iff.mp <| DeltaSpikeSupport_aux εpos suppν) _ h

lemma DeltaSpikeSupport {ν : ℝ → ℝ} {ε x : ℝ} (εpos : 0 < ε) (xnonneg : 0 ≤ x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    x ∉ Icc (2 ^ (-ε)) (2 ^ ε) → DeltaSpike ν ε x = 0 := by
  contrapose!; exact DeltaSpikeSupport' εpos xnonneg suppν

lemma DeltaSpikeContinuous {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (diffν : ContDiff ℝ 1 ν) : Continuous (fun x ↦ DeltaSpike ν ε x) := by
  apply diffν.continuous.comp (g := ν) _ |>.div_const
  exact continuous_id.rpow_const fun _ ↦ Or.inr <| div_nonneg (by norm_num) εpos.le

lemma DeltaSpikeOfRealContinuous {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (diffν : ContDiff ℝ 1 ν) : Continuous (fun x ↦ (DeltaSpike ν ε x : ℂ)) :=
  continuous_ofReal.comp <| DeltaSpikeContinuous εpos diffν

theorem MellinOfDeltaSpike (ν : ℝ → ℝ) {ε : ℝ} (εpos : ε > 0) (s : ℂ) :
    mellin (fun x ↦ (DeltaSpike ν ε x : ℂ)) s = mellin (fun x ↦ (ν x : ℂ)) (ε * s) := by
  unfold DeltaSpike
  push_cast
  rw [mellin_div_const, mellin_comp_rpow (fun x ↦ (ν x : ℂ)), abs_of_nonneg (by positivity)]
  simp only [one_div, inv_inv, ofReal_inv, div_inv_eq_mul, real_smul]
  rw [mul_div_cancel_left₀ _ (ne_zero_of_re_pos εpos)]
  ring_nf

lemma MellinOfDeltaSpikeAt1_asymp {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2)
    (mass_one : ∫ x in Set.Ioi 0, ν x / x = 1) :
    (fun (ε : ℝ) ↦ (mellin (fun x ↦ (ν x : ℂ)) ε) - 1) =O[𝓝[>]0] id := by
  have diff : DifferentiableWithinAt ℝ
      (fun (ε : ℝ) ↦ mellin (fun x ↦ (ν x : ℂ)) ε - 1) (Ioi 0) 0 := by
    apply DifferentiableAt.differentiableWithinAt
    simp only [(differentiableAt_const _).fun_sub_iff_left]
    refine DifferentiableAt.comp_ofReal ?_
    refine mellin_differentiableAt_of_isBigO_rpow (a := 1) (b := -1) ?_ ?_ (by simp) ?_ (by simp)
    · apply (Continuous.continuousOn ?_).locallyIntegrableOn (by simp)
      have := diffν.continuous; continuity
    · apply Asymptotics.IsBigO.trans_le (g' := fun _ ↦ (0 : ℝ)) ?_ (by simp)
      apply BigO_zero_atTop_of_support_in_Icc (a := 1 / 2) (b := 2)
      rwa [ν.support_ofReal]
    · apply Asymptotics.IsBigO.trans_le (g' := fun _ ↦ (0 : ℝ)) ?_ (by simp)
      apply BigO_zero_atZero_of_support_in_Icc (a := 1 / 2) (b := 2) (ha := (by norm_num))
      rwa [ν.support_ofReal]
  have := ofReal_zero ▸ diff.isBigO_sub
  simp only [sub_sub_sub_cancel_right, sub_zero] at this
  convert! this using 1
  simp only [mellin, zero_sub, cpow_neg_one, smul_eq_mul]
  funext ε
  congr 1
  symm
  calc (∫ (t : ℝ) in Ioi 0, (↑t)⁻¹ * ↑(ν t) : ℂ)
      = ∫ (t : ℝ) in Ioi 0, ((ν t / t : ℝ) : ℂ) :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => by push_cast; ring)
    _ = ((∫ t in Ioi 0, ν t / t : ℝ) : ℂ) := integral_ofReal
    _ = 1 := by rw [mass_one, ofReal_one]

lemma MellinOf1 (s : ℂ) (h : s.re > 0) :
    mellin ((fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0)) s = 1 / s := by
  convert (hasMellin_one_Ioc h).right
  congr
  simp [indicator]

noncomputable def Smooth1 (ν : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ :=
  MellinConvolution (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) (DeltaSpike ν ε)

lemma Smooth1Properties_estimate {ε : ℝ} (εpos : 0 < ε) :
    (1 - 2 ^ (-ε)) / ε < Real.log 2 := by
  apply (div_lt_iff₀' εpos).mpr
  have : 1 - 1 / (2 : ℝ) ^ ε = ((2 : ℝ) ^ ε - 1) / (2 : ℝ) ^ ε := by
    rw [sub_div, div_self (by positivity)]
  rw [← Real.log_rpow (by norm_num), rpow_neg (by norm_num), inv_eq_one_div (2 ^ ε), this]
  set c := (2 : ℝ) ^ ε
  have hc : 1 < c := by
    rw [← rpow_zero (2 : ℝ)]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num) εpos
  apply (div_lt_iff₀' (by positivity)).mpr <| lt_sub_iff_add_lt'.mp ?_
  let f := (fun x ↦ x * Real.log x - x)
  rw [(by simp [f] : -1 = f 1), (by simp [f] : c * Real.log c - c = f c)]
  have mono: StrictMonoOn f <| Ici 1 := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    · apply continuousOn_id.mul (continuousOn_id.log ?_) |>.sub continuousOn_id
      intro x hx; simp only [mem_Ici] at hx; simp only [id_eq, ne_eq]; linarith
    · intro x hx; simp only [nonempty_Iio, interior_Ici', mem_Ioi] at hx
      dsimp only [f]
      rw [deriv_fun_sub, deriv_fun_mul, Real.deriv_log, deriv_id'', one_mul, mul_inv_cancel₀]
      · simp [log_pos hx]
      · linarith
      · simp only [differentiableAt_fun_id]
      · simp only [differentiableAt_log_iff, ne_eq]; linarith
      · exact differentiableAt_fun_id.mul <| differentiableAt_fun_id.log (by linarith)
      · simp only [differentiableAt_fun_id]
  exact mono (by rw [mem_Ici]) (mem_Ici.mpr <| le_of_lt hc) hc

lemma Smooth1Properties_below_aux {x ε : ℝ} (hx : x ≤ 1 - Real.log 2 * ε) (εpos : 0 < ε) :
    x < 2 ^ (-ε) := by
  calc
    x ≤ 1 - Real.log 2 * ε := hx
    _ < 2 ^ (-ε) := ?_
  rw [sub_lt_iff_lt_add, add_comm, ← sub_lt_iff_lt_add]
  exact (div_lt_iff₀ εpos).mp <| Smooth1Properties_estimate εpos

lemma Smooth1Properties_below {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    ∃ (c : ℝ), 0 < c ∧ c = Real.log 2 ∧
      ∀ (ε x) (_ : 0 < ε), 0 < x → x ≤ 1 - c * ε → Smooth1 ν ε x = 1 := by
  set c := Real.log 2; use c
  refine ⟨log_pos (by norm_num), rfl, ?_⟩
  intro ε x εpos xpos hx
  have hx2 := Smooth1Properties_below_aux hx εpos
  rewrite [← DeltaSpikeMass mass_one εpos]
  unfold Smooth1 MellinConvolution
  calc
    _ = ∫ (y : ℝ) in Ioi 0,
        indicator (Ioc 0 1) (fun y ↦ DeltaSpike ν ε (x / y) / ↑y) y := ?_
    _ = ∫ (y : ℝ) in Ioi 0, DeltaSpike ν ε (x / y) / y := ?_
    _ = _ := integral_comp_div_I0i_haar (fun y ↦ DeltaSpike ν ε y) xpos
  · rw [setIntegral_congr_fun (by simp)]
    intro y hy
    by_cases h : y ≤ 1 <;> simp [indicator, mem_Ioi.mp hy, h]
  · rw [setIntegral_congr_fun (by simp)]
    intro y hy
    have : y ≠ 0 := by
      rintro rfl
      simp at hy
    simp only [indicator_apply_eq_self, mem_Ioc, not_and, not_le, div_eq_zero_iff, this, or_false]
    intro hy2; replace hy2 := hy2 <| mem_Ioi.mp hy
    apply DeltaSpikeSupport εpos ?_ suppν
    · simp only [mem_Icc, not_and, not_le]; intro
      linarith [(by apply (div_lt_iff₀ (by linarith)).mpr; nlinarith : x / y < 2 ^ (-ε))]
    · rw [le_div_iff₀ (by linarith), zero_mul]; exact xpos.le

lemma Smooth1Properties_above_aux {x ε : ℝ} (hx : 1 + (2 * Real.log 2) * ε ≤ x)
    (hε : ε ∈ Ioo 0 1) :
    2 ^ ε < x := by
  calc
    x ≥ 1 + (2 * Real.log 2) * ε := hx
    _ > 2 ^ ε := ?_
  refine lt_add_of_sub_left_lt <| (div_lt_iff₀ hε.1).mp ?_
  calc
    2 * Real.log 2 > 2 * (1 - 2 ^ (-ε)) / ε := ?_
    _ > 2 ^ ε * (1 - 2 ^ (-ε)) / ε := ?_
    _ = (2 ^ ε - 1) / ε := ?_
  · field_simp
    exact Smooth1Properties_estimate hε.1
  · have : (2 : ℝ) ^ ε < 2 := by
      have h := rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hε.2
      rwa [Real.rpow_one] at h
    have pos: 0 < (1 - 2 ^ (-ε)) / ε := by
      refine div_pos ?_ hε.1
      rw [sub_pos]
      have h := rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) (neg_lt_zero.mpr hε.1)
      rwa [Real.rpow_zero] at h
    have := (mul_lt_mul_iff_left₀ pos).mpr this
    ring_nf at this ⊢
    exact this
  · have : (2 : ℝ) ^ ε * (2 : ℝ) ^ (-ε) = (2 : ℝ) ^ (ε - ε) := by
      rw [← rpow_add (by norm_num), add_neg_cancel, sub_self]
    conv => lhs; lhs; ring_nf; rhs; simp [this]

lemma Smooth1Properties_above_aux2 {x y ε : ℝ} (hε : ε ∈ Ioo 0 1) (hy : y ∈ Ioc 0 1)
  (hx2 : 2 ^ ε < x) :
    2 < (x / y) ^ (1 / ε) := by
  obtain ⟨εpos, ε1⟩ := hε
  obtain ⟨ypos, y1⟩ := hy
  calc
    _ > (2 ^ ε / y) ^ (1 / ε) := ?_
    _ = 2 / y ^ (1 / ε) := ?_
    _ ≥ 2 / y := ?_
    _ ≥ 2 := ?_
  · rw [gt_iff_lt, div_rpow, div_rpow, lt_div_iff₀, mul_comm_div, div_self, mul_one]
    <;> try positivity
    · exact rpow_lt_rpow (by positivity) hx2 (by positivity)
    · exact LT.lt.le <| lt_trans (by positivity) hx2
  · rw [div_rpow, ← rpow_mul, mul_div_cancel₀ 1 <| ne_of_gt εpos, rpow_one] <;> positivity
  · have : y ^ (1 / ε) ≤ y := by
      nth_rewrite 2 [← rpow_one y]
      exact rpow_le_rpow_of_exponent_ge ypos y1 (by linarith [one_lt_one_div εpos ε1])
    have pos : 0 < y ^ (1 / ε) := rpow_pos_of_pos ypos _
    rw [ge_iff_le, div_le_iff₀, div_mul_eq_mul_div, le_div_iff₀', mul_comm] <;> try linarith
  · rw [ge_iff_le, le_div_iff₀ <| ypos]; exact (mul_le_iff_le_one_right zero_lt_two).mpr y1

lemma Smooth1Properties_above {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    ∃ (c : ℝ), 0 < c ∧ c = 2 * Real.log 2 ∧
      ∀ (ε x) (_ : ε ∈ Ioo 0 1), 1 + c * ε ≤ x → Smooth1 ν ε x = 0 := by
  set c := 2 * Real.log 2; use c
  constructor
  · simp only [c, zero_lt_two, mul_pos_iff_of_pos_left]; exact log_pos (by norm_num)
  constructor
  · rfl
  intro ε x hε hx
  have hx2 := Smooth1Properties_above_aux hx hε
  unfold Smooth1 MellinConvolution
  simp only [ite_mul, one_mul, zero_mul, RCLike.ofReal_real_eq_id, id_eq]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have ypos := mem_Ioi.mp hy
  by_cases y1 : y ≤ 1
  swap
  · simp [ypos, y1]
  simp only [mem_Ioi.mp hy, y1, and_self, ↓reduceIte, div_eq_zero_iff]; left
  apply DeltaSpikeSupport hε.1 ?_ suppν
  on_goal 1 =>
    simp only [mem_Icc, not_and, not_le]
  on_goal 2 =>
    suffices h : 2 ^ ε < x / y by
      linarith [(by apply rpow_pos_of_pos (by norm_num) : 0 < (2 : ℝ) ^ ε)]
  all_goals
  try intro
  have : x / y = ((x / y) ^ (1 / ε)) ^ ε := by
    rw [← rpow_mul]
    simp only [one_div, inv_mul_cancel₀ (ne_of_gt hε.1), rpow_one]
    apply div_nonneg_iff.mpr; left;
    exact ⟨(le_trans (rpow_pos_of_pos (by norm_num) ε).le) hx2.le, ypos.le⟩
  rw [this]
  refine rpow_lt_rpow (by norm_num) ?_ hε.1
  exact Smooth1Properties_above_aux2 hε ⟨ypos, y1⟩ hx2

lemma DeltaSpikeNonNeg_of_NonNeg {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x)
     {x ε : ℝ} (xpos : 0 < x) (εpos : 0 < ε) :
    0 ≤ DeltaSpike ν ε x := by
  dsimp [DeltaSpike]
  have : 0 < x ^ (1 / ε) := by positivity
  have : 0 ≤ ν (x ^ (1 / ε)) := νnonneg _ this
  positivity

lemma MellinConvNonNeg_of_NonNeg {f g : ℝ → ℝ} (f_nonneg : ∀ x > 0, 0 ≤ f x)
    (g_nonneg : ∀ x > 0, 0 ≤ g x) {x : ℝ} (xpos : 0 < x) :
    0 ≤ MellinConvolution f g x := by
  dsimp [MellinConvolution]
  apply MeasureTheory.setIntegral_nonneg
  · exact measurableSet_Ioi
  · intro y ypos; simp only [mem_Ioi] at ypos
    have : 0 ≤ f y := f_nonneg _ ypos
    have : 0 < x / y := by positivity
    have : 0 ≤ g (x / y) := g_nonneg _ this
    positivity

lemma Smooth1Nonneg {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x) {ε x : ℝ}
    (xpos : 0 < x) (εpos : 0 < ε) : 0 ≤ Smooth1 ν ε x := by
  dsimp [Smooth1]
  apply MellinConvNonNeg_of_NonNeg ?_ ?_ xpos
  · intro y hy; by_cases h : y ≤ 1 <;> simp [h, hy]
  · intro y ypos; exact DeltaSpikeNonNeg_of_NonNeg νnonneg ypos εpos

lemma Smooth1LeOne_aux {x ε : ℝ} {ν : ℝ → ℝ} (xpos : 0 < x) (εpos : 0 < ε)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    ∫ (y : ℝ) in Ioi 0, ν ((x / y) ^ (1 / ε)) / ε / y = 1 := by
    calc
      _ = ∫ (y : ℝ) in Ioi 0, (ν (y ^ (1 / ε)) / ε) / y := ?_
      _ = ∫ (y : ℝ) in Ioi 0, ν y / y := ?_
      _ = 1 := mass_one
    · have := integral_comp_div_I0i_haar (fun y ↦ ν ((x / y) ^ (1 / ε)) / ε) xpos
      convert! this.symm using 1
      congr; funext y; congr; field_simp [mul_comm]
    · have := integral_comp_rpow_I0i_haar_real (fun y ↦ ν y) (one_div_ne_zero εpos.ne')
      rw [← this, abs_of_pos <| one_div_pos.mpr εpos]
      field_simp

lemma Smooth1LeOne {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) {ε : ℝ} (εpos : 0 < ε) {x : ℝ} (xpos : 0 < x) :
    Smooth1 ν ε x ≤ 1 := by
  unfold Smooth1 MellinConvolution DeltaSpike
  have := Smooth1LeOne_aux xpos εpos mass_one
  calc
    _ = ∫ (y : ℝ) in Ioi 0,
        (fun y ↦ if y ∈ Ioc 0 1 then 1 else 0) y * (ν ((x / y) ^ (1 / ε)) / ε / y) := ?_
    _ ≤ ∫ (y : ℝ) in Ioi 0, (ν ((x / y) ^ (1 / ε)) / ε) / y := ?_
    _ = 1 := this
  · rw [setIntegral_congr_fun (by simp)]
    simp only [ite_mul, one_mul, zero_mul, RCLike.ofReal_real_eq_id, id_eq, mem_Ioc]
    intro y hy; aesop
  · refine setIntegral_mono_on ?_ (integrable_of_integral_eq_one this) (by simp) ?_
    · refine integrable_of_integral_eq_one this |>.bdd_mul ?_
        (ae_of_all _ <| by aesop)
      have : (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) =
          indicator (Ioc 0 1) (1 : ℝ → ℝ) := by
        aesop
      simp only [mem_Ioc, this, measurableSet_Ioc, aestronglyMeasurable_indicator_iff]
      exact aestronglyMeasurable_one
    · simp only [ite_mul, one_mul, zero_mul]
      intro y hy
      by_cases h : y ≤ 1
      · aesop
      field_simp
      simp only [mem_Ioc, h, and_false, ↓reduceIte, one_div, mul_zero]
      simp only [mem_Ioi] at hy
      apply div_nonneg
      · apply νnonneg; exact rpow_pos_of_pos (div_pos xpos <| mem_Ioi.mp hy) _
      · positivity

lemma MellinOfSmooth1a {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2)
    {ε : ℝ} (εpos : 0 < ε) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) s =
      s⁻¹ * mellin (fun x ↦ (ν x : ℂ)) (ε * s) := by
  let f' : ℝ → ℂ := fun x ↦ DeltaSpike ν ε x
  let f : ℝ → ℂ := fun x ↦ DeltaSpike ν ε x / x
  let g : ℝ → ℂ := fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0
  let F : ℝ × ℝ → ℂ := Function.uncurry fun x y ↦ f y * g (x / y) * (x : ℂ) ^ (s - 1)
  let S := {⟨x, y⟩ : ℝ × ℝ | 0 < x  ∧ x ≤ y ∧ 2 ^ (-ε) ≤ y ∧ y ≤ 2 ^ ε}
  let F' : ℝ × ℝ → ℂ := piecewise S (fun ⟨x, y⟩ ↦ f y * (x : ℂ) ^ (s - 1))
     (fun _ ↦ 0)
  let Tx := Ioc 0 ((2 : ℝ) ^ ε)
  let Ty := Icc ((2 : ℝ) ^ (-ε)) ((2 : ℝ) ^ ε)

  have Seq : S = (Tx ×ˢ Ty) ∩ {(x, y) : ℝ × ℝ | x ≤ y} := by
    ext ⟨x, y⟩; constructor
    · exact fun h ↦ ⟨⟨⟨h.1, le_trans h.2.1 h.2.2.2⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, h.2.1⟩
    · exact fun h ↦  ⟨h.1.1.1, ⟨h.2, h.1.2.1, h.1.2.2⟩⟩
  have SsubI : S ⊆ Ioi 0 ×ˢ Ioi 0 :=
    fun z hz ↦ ⟨hz.1, lt_of_lt_of_le (by apply rpow_pos_of_pos; norm_num) hz.2.2.1⟩
  have SsubT: S ⊆ Tx ×ˢ Ty := by simp_rw [Seq, inter_subset_left]
  have Smeas : MeasurableSet S := by
    rw [Seq]; apply MeasurableSet.inter ?_ <| measurableSet_le measurable_fst measurable_snd
    simp [measurableSet_prod, Tx, Ty]

  have int_F: IntegrableOn F (Ioi 0 ×ˢ Ioi 0) := by
    apply IntegrableOn.congr_fun (f := F') ?_ ?_ (by simp [measurableSet_prod]); swap
    · simp only [F, F', f, g, mul_ite, mul_one, mul_zero]
      intro ⟨x, y⟩ hz
      by_cases hS : ⟨x, y⟩ ∈ S <;> simp only [hS, piecewise]
      <;> simp only [mem_prod, mem_Ioi, mem_ofPred_eq, not_and, not_le, S] at hz hS
      · simp [div_pos hz.1 hz.2, (div_le_one hz.2).mpr hS.2.1]
      · by_cases hxy : x / y ≤ 1
        swap
        · simp [hxy]
        have hy : y ∉ Icc (2 ^ (-ε)) (2 ^ ε) := by
          simp only [mem_Icc, not_and, not_le]; exact hS hz.1 <| (div_le_one hz.2).mp hxy
        simp [DeltaSpikeSupport εpos hz.2.le suppν hy]
    · apply Integrable.piecewise Smeas ?_ integrableOn_zero
      simp only [IntegrableOn, Measure.restrict_restrict_of_subset SsubI]
      apply MeasureTheory.Integrable.mono_measure ?_
      · apply MeasureTheory.Measure.restrict_mono' SsubT.eventuallyLE le_rfl
      have : volume.restrict (Tx ×ˢ Ty) = (volume.restrict Tx).prod (volume.restrict Ty) := by
        rw [Measure.prod_restrict, MeasureTheory.Measure.volume_eq_prod]
      erw [this]; conv => lhs; intro; rw [mul_comm]
      apply MeasureTheory.Integrable.mul_prod (f := fun x ↦ (x : ℂ) ^ (s - 1))
        (μ := Measure.restrict volume Tx)
      · simp only [Tx]
        rw [← IntegrableOn, integrableOn_Ioc_iff_integrableOn_Ioo,
          intervalIntegral.integrableOn_Ioo_cpow_iff]
        · simp [hs]
        · apply rpow_pos_of_pos (by norm_num)
      · apply (ContinuousOn.div ?_ ?_ ?_).integrableOn_compact isCompact_Icc
        · exact (DeltaSpikeOfRealContinuous εpos diffν).continuousOn
        · exact continuous_ofReal.continuousOn
        · intro x hx; simp only [mem_Icc] at hx; simp only [ofReal_ne_zero]
          linarith [(by apply rpow_pos_of_pos (by norm_num) : (0 : ℝ) < 2 ^ (-ε))]

  have : mellin (MellinConvolution g f') s = mellin g s * mellin f' s := by
    rw [mul_comm, ← MellinConvolutionTransform f' g s
      (by convert int_F using 1; simp only [f', F, f]; field_simp)]
    dsimp [mellin]; rw [setIntegral_congr_fun (by simp)]
    intro x hx; simp_rw [MellinConvolutionSymmetric _ _ <| mem_Ioi.mp hx]

  convert! this using 1
  · congr; funext x; convert! integral_ofReal.symm
    simp only [MellinConvolution, RCLike.ofReal_div, ite_mul, one_mul, zero_mul, @apply_ite ℝ ℂ,
      algebraMap.coe_zero, g]; rfl
  · rw [MellinOf1 s hs, MellinOfDeltaSpike ν εpos s]
    simp

lemma MellinOfSmooth1b {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2) :
    ∃ (C : ℝ) (_ : 0 < C), ∀ (σ₁ : ℝ) (_ : 0 < σ₁)
    (s) (_ : σ₁ ≤ s.re) (_ : s.re ≤ 2) (ε : ℝ) (_ : 0 < ε) (_ : ε < 1),
    ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤ C * (ε * ‖s‖ ^ 2)⁻¹ := by
  obtain ⟨C, Cpos, hC⟩ := MellinOfPsi diffν suppν
  refine ⟨C, Cpos, ?_⟩
  intro σ₁ σ₁pos s hs1 hs2 ε εpos ε_lt_one
  rw [MellinOfSmooth1a diffν suppν εpos <| lt_of_le_of_lt' hs1 σ₁pos]
  have hh1 : ε * σ₁ ≤ (ε * s).re := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hh2 : (ε * s).re ≤ 2 := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  calc
    ‖s⁻¹ * mellin (fun x ↦ (ν x : ℂ)) (ε * s)‖ =
        ‖s⁻¹‖ * ‖mellin (fun x ↦ (ν x : ℂ)) (ε * s)‖ := by simp
    _                        ≤ ‖s⁻¹‖ * (C * (ε * ‖s‖)⁻¹) := by
      gcongr
      convert! hC (ε * σ₁) (by positivity) (ε * s) hh1 hh2
      simp [abs_eq_self.mpr εpos.le]
    _                        = C * (ε * ‖s‖ ^ 2)⁻¹ := by
      simp only [norm_inv, mul_inv_rev]
      ring

lemma MellinOfSmooth1c {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    (fun ε ↦ mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 - 1) =O[𝓝[>]0] id := by
  have h := MellinOfDeltaSpikeAt1_asymp diffν suppν mass_one
  rw [Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨c, hc⟩ := h
  use c
  filter_upwards [hc, Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < 1)] with ε hε hε'
  rw [MellinOfSmooth1a diffν suppν hε'.1 (s := 1) (by norm_num)]
  simp only [inv_one, mul_one, one_mul, id_eq, Real.norm_eq_abs]
  exact hε

lemma Smooth1ContinuousAt {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : SmoothingF.support ⊆ Icc (1 / 2) 2)
    {ε : ℝ} (εpos : 0 < ε) {y : ℝ} (ypos : 0 < y) :
    ContinuousAt (fun x ↦ Smooth1 SmoothingF ε x) y := by
  apply ContinuousAt.congr
    (f := (fun x ↦ MellinConvolution (DeltaSpike SmoothingF ε)
      (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) x)) _
  · filter_upwards [lt_mem_nhds ypos] with x hx
    apply MellinConvolutionSymmetric _ _ hx
  apply continuousAt_of_dominated (bound := (fun x ↦ 2 ^ ε * DeltaSpike SmoothingF ε x))
  · filter_upwards [lt_mem_nhds ypos] with x hx
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · apply Measurable.mul
      · exact Continuous.measurable <| DeltaSpikeContinuous εpos diffSmoothingF
      · apply Measurable.ite _ (by fun_prop) (by fun_prop)
        apply MeasurableSet.congr (s := Ici x) (by measurability)
        ext a
        constructor
        · intro ha
          have apos : 0 < a := lt_of_lt_of_le hx ha
          constructor
          · exact div_pos hx apos
          · exact (div_le_one apos).mpr ha
        · intro ha
          have : 0 < a := (div_pos_iff_of_pos_left hx).mp ha.1
          exact (div_le_one this).mp ha.2
    · fun_prop
  · filter_upwards [lt_mem_nhds ypos] with x hx
    filter_upwards [ae_restrict_mem (by measurability)] with t ht
    simp only [mul_ite, mul_one, mul_zero, RCLike.ofReal_real_eq_id, id_eq, norm_div, norm_eq_abs]
    by_cases! h : DeltaSpike SmoothingF ε t = 0
    · simp [h]
    have := DeltaSpikeSupport' εpos ht.le suppSmoothingF h
    have dsnonneg : 0 ≤ DeltaSpike SmoothingF ε t := by
      apply DeltaSpikeNonNeg_of_NonNeg <;> assumption
    calc
      _ ≤ |DeltaSpike SmoothingF ε t| / |t| := by
        gcongr
        · split_ifs with h
          · apply le_refl
          · exact dsnonneg
      _ ≤ _ := by
        rw [_root_.abs_of_nonneg dsnonneg, mul_comm, div_eq_mul_one_div, _root_.abs_of_pos ht]
        gcongr
        apply (one_div_le ht (by bound)).mpr
        · convert this.1 using 1
          rw [div_eq_iff (by positivity), ← rpow_add (by norm_num), neg_add_cancel, rpow_zero]
  · apply Integrable.const_mul
    apply (integrable_indicator_iff (by measurability)).mp
    apply (integrableOn_iff_integrable_of_support_subset (s := Icc (2 ^ (-ε)) (2 ^ ε)) _).mp
    · apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply ContinuousOn.congr  (f := DeltaSpike SmoothingF ε)
      · apply Continuous.continuousOn
        apply DeltaSpikeContinuous<;> assumption
      · intro x hx
        have : x ∈ Ioi 0 := by
          apply mem_Ioi.mpr
          apply lt_of_lt_of_le (by bound) hx.1
        rw [indicator, if_pos this]
    · unfold indicator
      simp_rw [mem_Ioi]
      apply Function.support_subset_iff.mpr
      simp only [ne_eq, ite_eq_right_iff, Classical.not_imp, mem_Icc, and_imp]
      intro x hx
      apply DeltaSpikeSupport' εpos hx.le suppSmoothingF
  · have : ∀ᵐ (a : ℝ) ∂volume.restrict (Ioi 0), a ≠ y := by
      apply ae_iff.mpr
      simp
    filter_upwards [ae_restrict_mem (by measurability), this] with x hx hx2
    simp only [mem_Ioi] at hx
    apply ContinuousAt.div_const
    apply ContinuousAt.mul (by fun_prop)
    have : (fun x_1 ↦ if 0 < x_1 / x ∧ x_1 / x ≤ 1 then 1 else 0) =
        (Ioc 0 x).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t
      unfold indicator
      simp [div_pos_iff_of_pos_right, div_le_one₀, hx]
    rw [this]
    apply ContinuousOn.continuousAt_indicator (by fun_prop)
    simp [frontier_Ioc hx, ypos.ne', hx2.symm]

lemma Smooth1MellinConvergent {Ψ : ℝ → ℝ} {ε : ℝ} (diffΨ : ContDiff ℝ 1 Ψ)
    (suppΨ : Ψ.support ⊆ Icc (1 / 2) 2) (hε : ε ∈ Ioo 0 1)
    (Ψnonneg : ∀ x > 0, 0 ≤ Ψ x) (mass_one : ∫ x in Ioi 0, Ψ x / x = 1)
    {s : ℂ} (hs : 0 < s.re) : MellinConvergent (fun x ↦ (Smooth1 Ψ ε x : ℂ)) s := by
  apply mellinConvergent_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
  · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
    apply continuousOn_of_forall_continuousAt
    exact fun x hx ↦ Smooth1ContinuousAt diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
  · rw [Asymptotics.isBigO_iff]
    use 1
    obtain ⟨c, cpos, ceq, hc⟩ := Smooth1Properties_above suppΨ
    filter_upwards [eventually_ge_atTop (1 + c * ε)] with x hx
    rw [hc _ _ hε hx]
    simp only [ofReal_zero, norm_zero, neg_mul, one_mul, norm_eq_abs, abs_exp]
    bound
  · rw [Asymptotics.isBigO_iff]
    use 1
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [norm_real, norm_eq_abs, neg_zero, rpow_zero, one_mem, CStarRing.norm_of_mem_unitary,
      mul_one]
    rw [_root_.abs_of_nonneg <| Smooth1Nonneg Ψnonneg hx hε.1]
    exact Smooth1LeOne Ψnonneg mass_one hε.1 hx

lemma Smooth1MellinDifferentiable {Ψ : ℝ → ℝ} {ε : ℝ} (diffΨ : ContDiff ℝ 1 Ψ)
    (suppΨ : Ψ.support ⊆ Icc (1 / 2) 2) (hε : ε ∈ Ioo 0 1)
    (Ψnonneg : ∀ x > 0, 0 ≤ Ψ x) (mass_one : ∫ x in Ioi 0, Ψ x / x = 1)
    {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (fun x ↦ (Smooth1 Ψ ε x : ℂ))) s := by
  apply mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
  · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
    apply continuousOn_of_forall_continuousAt
    exact fun x hx ↦ Smooth1ContinuousAt diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
  · rw [Asymptotics.isBigO_iff]
    use 1
    obtain ⟨c, cpos, ceq, hc⟩ := Smooth1Properties_above suppΨ
    filter_upwards [eventually_ge_atTop (1 + c * ε)] with x hx
    rw [hc _ _ hε hx]
    simp only [ofReal_zero, norm_zero, neg_mul, one_mul, norm_eq_abs, abs_exp]
    bound
  · rw [Asymptotics.isBigO_iff]
    use 1
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [norm_real, norm_eq_abs, neg_zero, rpow_zero, one_mem, CStarRing.norm_of_mem_unitary,
      mul_one]
    rw [_root_.abs_of_nonneg <| Smooth1Nonneg Ψnonneg hx hε.1]
    exact Smooth1LeOne Ψnonneg mass_one hε.1 hx

end PNT_MellinCalculus
section PNT_MediumPNT
open Set Function Filter Complex Real
open ArithmeticFunction (vonMangoldt)
open scoped Chebyshev ArithmeticFunction.vonMangoldt
namespace Chebyshev
theorem psi_eq_sum_range (x : ℝ) :
    ψ x = ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n := by
  rw [psi_eq_sum_Icc, Nat.range_succ_eq_Icc_zero]
end Chebyshev
theorem LogDerivativeDirichlet (s : ℂ) (hs : 1 < s.re) :
    - deriv riemannZeta s / riemannZeta s = ∑' n, Λ n / (n : ℂ) ^ s := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  dsimp [LSeries, LSeries.term]
  nth_rewrite 2 [Summable.tsum_eq_add_tsum_ite (b := 0) ?_]
  · simp
  · have := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    dsimp [LSeriesSummable] at this
    convert! this; rename ℕ => n
    by_cases h : n = 0 <;> simp [LSeries.term, h]
noncomputable abbrev SmoothedChebyshevIntegrand
    (SmoothingF : ℝ → ℝ) (ε : ℝ) (X : ℝ) : ℂ → ℂ :=
  fun s ↦ (- deriv riemannZeta s) / riemannZeta s *
    mellin (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) s * (X : ℂ) ^ s
noncomputable def SmoothedChebyshev (SmoothingF : ℝ → ℝ) (ε : ℝ) (X : ℝ) : ℂ :=
  VerticalIntegral' (SmoothedChebyshevIntegrand SmoothingF ε X) ((1 : ℝ) + (Real.log X)⁻¹)
open ComplexConjugate
lemma smoothedChebyshevIntegrand_conj
    {SmoothingF : ℝ → ℝ} {ε X : ℝ} (Xpos : 0 < X) (s : ℂ) :
    SmoothedChebyshevIntegrand SmoothingF ε X (conj s) =
      conj (SmoothedChebyshevIntegrand SmoothingF ε X s) := by
  unfold SmoothedChebyshevIntegrand
  simp only [map_mul, map_div₀, map_neg]
  congr
  · exact deriv_riemannZeta_conj s
  · exact riemannZeta_conj s
  · unfold mellin
    rw[← integral_conj]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x xpos
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]
    congr
    nth_rw 1 [← map_one conj]
    rw[← map_sub, Complex.cpow_conj, Complex.conj_ofReal]
    rw[Complex.arg_ofReal_of_nonneg xpos.le]
    exact Real.pi_ne_zero.symm
  · rw[Complex.cpow_conj, Complex.conj_ofReal]
    rw[Complex.arg_ofReal_of_nonneg Xpos.le]
    exact Real.pi_ne_zero.symm
open MeasureTheory
lemma SmoothedChebyshevDirichlet_aux_integrable {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, SmoothingF x / x = 1)
    {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    MeasureTheory.Integrable
      (fun (y : ℝ) ↦ mellin (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (σ + y * I)) := by
  obtain ⟨c, cpos, hc⟩ := MellinOfSmooth1b diffSmoothingF suppSmoothingF
  apply Integrable.mono' (g := (fun t ↦ c / ε * 1 / (1 + t ^ 2)))
  · apply Integrable.const_mul integrable_inv_one_add_sq
  · apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro x
    have := Smooth1MellinDifferentiable diffSmoothingF suppSmoothingF ⟨εpos, ε_lt_one⟩
      SmoothingFpos mass_one (s := σ + x * I) (by simp only [add_re, ofReal_re, mul_re, I_re,
        mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]; linarith) |>.continuousAt
    fun_prop
  · filter_upwards [] with t
    calc
      _≤ c / ε * 1 / (σ^2 + t^2) := by
        convert hc (σ / 2) (by linarith) (σ + t * I) (by simp only [add_re, ofReal_re, mul_re,
          I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, half_le_self_iff]; linarith)
          (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]; linarith) ε εpos  ε_lt_one using 1
        simp only [mul_one, Complex.sq_norm, normSq_apply, add_re, ofReal_re, mul_re, I_re,
          mul_zero, ofReal_im, I_im, sub_self, add_zero, add_im, mul_im, zero_add, mul_inv_rev]
        ring_nf
      _ ≤ _ := by
        gcongr; nlinarith
lemma SmoothedChebyshevDirichlet_aux_tsum_integral {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, SmoothingF x / x = 1) {X : ℝ}
    (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε)
    (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    ∫ (t : ℝ),
      ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n) / (n : ℂ) ^ (σ + t * I) *
        mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) =
    ∑' (n : ℕ),
      ∫ (t : ℝ), (ArithmeticFunction.vonMangoldt n) / (n : ℂ) ^ (σ + ↑t * I) *
        mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) * (X : ℂ) ^ (σ + t * I) := by
  have cont_mellin_smooth : Continuous fun (a : ℝ) ↦
      mellin (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (σ + ↑a * I) := by
    rw [← continuousOn_univ]
    refine ContinuousOn.comp' ?_ ?_ ?_ (t := {z : ℂ | 0 < z.re })
    · refine continuousOn_of_forall_continuousAt ?_
      intro z hz
      exact (Smooth1MellinDifferentiable diffSmoothingF suppSmoothingF ⟨εpos, ε_lt_one⟩
        SmoothingFpos mass_one hz).continuousAt
    · fun_prop
    · simp only [mapsTo_univ_iff, mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, forall_const]; linarith
  have abs_two : ∀ a : ℝ, ∀ i : ℕ, ‖(i : ℂ) ^ ((σ : ℂ) + ↑a * I)‖₊ = i ^ σ := by
    intro a i
    simp_rw [← norm_toNNReal]
    rw [norm_natCast_cpow_of_re_ne_zero _ (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, ne_eq]; linarith)]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, Real.toNNReal_of_nonneg <| rpow_nonneg (y := σ) (x := i) (by linarith)]
    norm_cast
  rw [MeasureTheory.integral_tsum]
  · have x_neq_zero : X ≠ 0 := by linarith
    intro i
    by_cases i_eq_zero : i = 0
    · simpa [i_eq_zero] using aestronglyMeasurable_const
    · have hc (c : ℂ) (hc : c ≠ 0) : Continuous fun t : ℝ ↦ c ^ ((σ : ℂ) + t * I) :=
        .const_cpow (by fun_prop) (.inl hc)
      exact (((continuous_const.div₀ (hc _ (by simpa)) fun t ↦ by simp [i_eq_zero]).mul
        cont_mellin_smooth).mul (hc _ (by simpa))).aestronglyMeasurable
  · rw [← lt_top_iff_ne_top]
    simp_rw [enorm_mul, enorm_eq_nnnorm, nnnorm_div, ← norm_toNNReal,
      Complex.norm_cpow_eq_rpow_re_of_pos X_pos, norm_toNNReal, abs_two]
    simp only [nnnorm_real, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    simp_rw [MeasureTheory.lintegral_mul_const' (r := ↑(X ^ σ).toNNReal) (hr := by simp),
      ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top ?_ ENNReal.coe_lt_top
    conv =>
      arg 1
      arg 1
      intro i
      rw [MeasureTheory.lintegral_const_mul' (hr := by simp)]
    rw [ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top
    · rw [lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable_coe]
      push_cast
      convert (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := σ)
        (by simp only [ofReal_re]; linarith)).norm
      rw [LSeries.term_def]
      split_ifs with h <;> simp[h]
    · simp_rw [← enorm_eq_nnnorm]
      rw [← MeasureTheory.hasFiniteIntegral_iff_enorm]
      exact SmoothedChebyshevDirichlet_aux_integrable diffSmoothingF SmoothingFpos suppSmoothingF
            mass_one εpos ε_lt_one σ_gt σ_le |>.hasFiniteIntegral
theorem SmoothedChebyshevDirichlet {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), SmoothingF x / x = 1)
    {X : ℝ} (X_gt : 3 < X) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) :
    SmoothedChebyshev SmoothingF ε X =
      ∑' n, ArithmeticFunction.vonMangoldt n * Smooth1 SmoothingF ε (n / X) := by
  dsimp [SmoothedChebyshev, SmoothedChebyshevIntegrand, VerticalIntegral', VerticalIntegral]
  set σ : ℝ := 1 + (Real.log X)⁻¹
  have log_gt : 1 < Real.log X := logt_gt_one X_gt.le
  have σ_gt : 1 < σ := by
    simp only [σ]
    have : 0 < (Real.log X)⁻¹ := by
      simp only [inv_pos]
      linarith
    linarith
  have σ_le : σ ≤ 2 := by
    simp only [σ]
    have : (Real.log X)⁻¹ < 1 := inv_lt_one_of_one_lt₀ log_gt
    linarith
  calc
    _ = 1 / (2 * π * I) * (I * ∫ (t : ℝ), ∑' n, Λ n / (n : ℂ) ^ (σ + ↑t * I) *
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) * X ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π * I) * (I * ∑' n, ∫ (t : ℝ), Λ n / (n : ℂ) ^ (σ + ↑t * I) *
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) * X ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π * I) * (I * ∑' n, Λ n * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π) * (∑' n, Λ n * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = ∑' n, Λ n * (1 / (2 * π) * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = ∑' n, Λ n * (1 / (2 * π) * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) *
        ((n : ℂ) / X) ^ (-(σ + ↑t * I))) := ?_
    _ = _ := ?_
  · congr; ext t
    rw [LogDerivativeDirichlet]
    · rw [← tsum_mul_right, ← tsum_mul_right]
    · simp [σ_gt]
  · congr
    exact SmoothedChebyshevDirichlet_aux_tsum_integral diffSmoothingF SmoothingFpos
      suppSmoothingF mass_one (by linarith) εpos ε_lt_one σ_gt σ_le
  · field_simp; congr; ext n; rw [← MeasureTheory.integral_const_mul]; congr; ext t
    by_cases n_ne_zero : n = 0
    · simp [n_ne_zero]
    rw [mul_div_assoc, mul_assoc]
    congr
    rw [(div_eq_iff ?_).mpr]
    · have := @mul_cpow_ofReal_nonneg (a := X / (n : ℝ)) (b := (n : ℝ)) (r := σ + I * t) ?_ ?_
      · push_cast at this ⊢
        rw [← this, div_mul_cancel₀]
        · simp only [ne_eq, Nat.cast_eq_zero, n_ne_zero, not_false_eq_true]
      · apply div_nonneg (by linarith : 0 ≤ X); simp
      · simp
    · simp only [ne_eq, cpow_eq_zero_iff, Nat.cast_eq_zero, n_ne_zero, false_and,
        not_false_eq_true]
  · conv => rw [← mul_assoc, div_mul]; lhs; lhs; rhs; simp
  · simp_rw [← tsum_mul_left, ← mul_assoc, mul_comm]
  · have ht (t : ℝ) : -(σ + t * I) = (-1) * (σ + t * I) := by simp
    have hn (n : ℂ) : (n / X) ^ (-1 : ℂ) = X / n := by simp [cpow_neg_one]
    have (n : ℕ) : (log ((n : ℂ) / (X : ℂ)) * -1).im = 0 := by
      simp [Complex.log_im, arg_eq_zero_iff, div_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ X)]
    have h (n : ℕ) (t : ℝ) : ((n : ℂ) / X) ^ ((-1 : ℂ) * (σ + t * I)) =
        ((n / X) ^ (-1 : ℂ)) ^ (σ + ↑t * I) := by
      rw [cpow_mul] <;> {rw [this n]; simp [Real.pi_pos, Real.pi_nonneg]}
    conv => rhs; lhs; intro n; rhs; rhs; rhs; intro t; rhs; rw [ht t, h n t]; lhs; rw [hn]
  · push_cast
    congr
    ext n
    by_cases n_zero : n = 0
    · simp [n_zero]
    have n_pos : 0 < n := by
      simpa only [n_zero, gt_iff_lt, false_or] using (Nat.eq_zero_or_pos n)
    congr
    have := mellinInv_mellin_eq σ (f := fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (x := n / X)
      ?_ ?_ ?_ ?_
    · beta_reduce at this
      dsimp [mellinInv, VerticalIntegral] at this
      convert! this using 4
      · norm_cast
      · rw [mul_comm]
        norm_cast
    · exact div_pos (by exact_mod_cast n_pos) (by linarith : 0 < X)
    · apply Smooth1MellinConvergent diffSmoothingF suppSmoothingF ⟨εpos, ε_lt_one⟩
        SmoothingFpos mass_one
      simp only [ofReal_re]
      linarith
    · dsimp [VerticalIntegrable]
      apply SmoothedChebyshevDirichlet_aux_integrable diffSmoothingF SmoothingFpos
        suppSmoothingF mass_one εpos ε_lt_one σ_gt σ_le
    · refine ContinuousAt.comp (g := ofReal) RCLike.continuous_ofReal.continuousAt ?_
      exact Smooth1ContinuousAt diffSmoothingF SmoothingFpos suppSmoothingF
        εpos (by positivity)
theorem SmoothedChebyshevClose_aux {Smooth1 : (ℝ → ℝ) → ℝ → ℝ → ℝ} (SmoothingF : ℝ → ℝ)
    (c₁ : ℝ) (c₁_pos : 0 < c₁) (c₁_lt : c₁ < 1)
    (c₂ : ℝ) (c₂_pos : 0 < c₂) (c₂_lt : c₂ < 2)
    (hc₂ : ∀ (ε x : ℝ), ε ∈ Ioo 0 1 → 1 + c₂ * ε ≤ x → Smooth1 SmoothingF ε x = 0)
    (C : ℝ) (C_eq : C = 6 * (3 * c₁ + c₂))
    (ε : ℝ) (ε_pos : 0 < ε) (ε_lt_one : ε < 1)
    (X : ℝ) (X_pos : 0 < X) (X_gt_three : 3 < X)
    (X_bound_1 : 1 ≤ X * ε * c₁) (X_bound_2 : 1 ≤ X * ε * c₂)
    (smooth1BddAbove : ∀ (n : ℕ), 0 < n → Smooth1 SmoothingF ε (↑n / X) ≤ 1)
    (smooth1BddBelow : ∀ (n : ℕ), 0 < n → Smooth1 SmoothingF ε (↑n / X) ≥ 0)
    (smoothIs1 : ∀ (n : ℕ), 0 < n → ↑n ≤ X * (1 - c₁ * ε) →
      Smooth1 SmoothingF ε (↑n / X) = 1)
    (smoothIs0 : ∀ (n : ℕ), 1 + c₂ * ε ≤ ↑n / X → Smooth1 SmoothingF ε (↑n / X) = 0) :
  ‖(↑((∑' (n : ℕ), ArithmeticFunction.vonMangoldt n * Smooth1 SmoothingF ε (↑n / X))) : ℂ) -
      ψ X‖ ≤
    C * ε * X * Real.log X := by
  norm_cast
  let F := Smooth1 SmoothingF ε
  let n₀ := ⌈X * (1 - c₁ * ε)⌉₊
  have n₀_pos : 0 < n₀ := by
    simp only [Nat.ceil_pos, n₀]
    subst C_eq
    simp_all only [mem_Ioo, and_imp, ge_iff_le, implies_true, mul_pos_iff_of_pos_left, sub_pos]
    exact (mul_le_of_le_one_right c₁_pos.le ε_lt_one.le).trans_lt c₁_lt
  have n₀_inside_le_X : X * (1 - c₁ * ε) ≤ X := by
    nth_rewrite 2 [← mul_one X]
    apply mul_le_mul_of_nonneg_left _ X_pos.le
    apply sub_le_self
    positivity
  have n₀_le : n₀ ≤ X * ((1 - c₁ * ε)) + 1 := by
    simp only [n₀]
    exact le_of_lt (Nat.ceil_lt_add_one (by bound))
  have n₀_gt : X * ((1 - c₁ * ε)) ≤ n₀ := by
    simp only [n₀]
    exact Nat.le_ceil (X * (1 - c₁ * ε))
  have sumΛ : Summable (fun (n : ℕ) ↦ Λ n * F (n / X)) := by
    exact (summable_of_ne_finset_zero fun a s=>mul_eq_zero_of_right _
    (hc₂ _ _ (⟨ε_pos, ε_lt_one⟩) ((le_div_iff₀ X_pos).2 (Nat.ceil_le.1 (not_lt.1
    (s ∘ Finset.mem_range.2))))))
  have sumΛn₀ (n₀ : ℕ) : Summable (fun n ↦ Λ (n + n₀) * F ((n + n₀) / X)) := by
    exact_mod_cast sumΛ.comp_injective fun Q => by omega
  rw[← Summable.sum_add_tsum_nat_add' (k := n₀) (mod_cast sumΛn₀ n₀)]
  let n₁ := ⌊X * (1 + c₂ * ε)⌋₊
  have n₁_pos : 0 < n₁ := by
    dsimp only [n₁]
    apply Nat.le_floor
    rw[Nat.succ_eq_add_one, zero_add]
    norm_cast
    apply one_le_mul_of_one_le_of_one_le (by linarith)
    apply le_add_of_nonneg_right
    positivity
  have n₁_ge : X * (1 + c₂ * ε) - 1 ≤ n₁ := by
    simp only [tsub_le_iff_right, n₁]
    exact le_of_lt (Nat.lt_floor_add_one (X * (1 + c₂ * ε)))
  have n₁_le : (n₁ : ℝ) ≤ X * (1 + c₂ * ε) := by
    simp only [n₁]
    exact Nat.floor_le (by bound)
  have n₁_ge_n₀ : n₀ ≤ n₁ := by
    exact_mod_cast le_imp_le_of_le_of_le n₀_le n₁_ge (by linarith)
  have n₁_sub_n₀ : (n₁ : ℝ) - n₀ ≤ X * ε * (c₂ + c₁) := by
    calc
      (n₁ : ℝ) - n₀ ≤ X * (1 + c₂ * ε) - n₀ := by
                        exact sub_le_sub_right n₁_le ↑n₀
       _            ≤ X * (1 + c₂ * ε) - (X * (1 - c₁ * ε)) := by
          exact tsub_le_tsub_left n₀_gt (X * (1 + c₂ * ε))
       _            = X * ε * (c₂ + c₁) := by ring
  rw[show (∑' (n : ℕ), Λ (n + n₀ : ) * F ((n + n₀ : ) / X)) =
      (∑ n ∈ Finset.range (n₁ - n₀), Λ (n + n₀) * F ((n + n₀) / X)) +
      (∑' (n : ℕ), Λ (n + n₁ : ) * F ((n + n₁ : ) / X)) by
    rw[← Summable.sum_add_tsum_nat_add' (k := n₁ - n₀)]
    · congr! 5
      · simp only [Nat.cast_add]
      · omega
      · congr! 1
        norm_cast
        omega
    · convert sumΛn₀ ((n₁ - n₀) + n₀) using 4
      · omega
      · congr! 1
        norm_cast
        omega]
  rw [show(∑' (n : ℕ), Λ (n + n₁) * F (↑(n + n₁) / X)) = Λ (n₁) * F (↑n₁ / X) by
    have : (∑' (n : ℕ), Λ (n + n₁) * F (↑(n + n₁) / X)) =
        Λ (n₁) * F (↑n₁ / X) + (∑' (n : ℕ), Λ (n + 1 + n₁) * F (↑(n + 1 + n₁) / X)) := by
      let fTemp := fun n ↦ Λ (n + n₁) * F ((↑n + ↑n₁) / X)
      have hTemp (n : ℕ): fTemp n = Λ (n + n₁) * F (↑(n + n₁) / X) := by rw[Nat.cast_add]
      rw[← tsum_congr hTemp, ← tsum_congr fun n ↦ (hTemp (n + 1))]
      have : Λ n₁ * F (↑n₁ / X) = fTemp 0 := by
        dsimp only [fTemp]
        rw[← Nat.cast_add, zero_add]
      rw[this]
      exact Summable.tsum_eq_zero_add (sumΛn₀ n₁)
    rw[this]
    apply add_eq_left.mpr
    convert tsum_zero with n
    convert mul_zero _
    apply smoothIs0
    rw[← mul_le_mul_iff_left₀ X_pos]
    rw [(by field_simp : ↑(n + 1 + n₁) / X * X = ↑(n + 1 + n₁)),
      (by ring : (1 + c₂ * ε) * X = 1 + (X * (1 + c₂ * ε) - 1)), Nat.cast_add, Nat.cast_add]
    bound]
  have X_le_floor_add_one : X ≤ ↑⌊X + 1⌋₊ := by
    rw[Nat.floor_add_one (by linarith), Nat.cast_add, Nat.cast_one]
    apply le_trans <| Nat.le_ceil X
    exact_mod_cast Nat.ceil_le_floor_add_one X
  have floor_X_add_one_le_self : ↑⌊X + 1⌋₊ ≤ X + 1 := Nat.floor_le (by positivity)
  rw [show ψ X =
      (∑ x ∈ Finset.range n₀, Λ x) +
      ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), Λ (x + ↑n₀) by
    field_simp
    simp only [add_comm _ n₀]
    rw [← Finset.sum_range_add, Nat.add_sub_of_le, Chebyshev.psi_eq_sum_range,
      Nat.floor_add_one X_pos.le]
    dsimp only [n₀]
    exact Nat.ceil_le.mpr (by linarith)]
  rw [show ∑ n ∈ Finset.range n₀, Λ n * F (↑n / X) =
      ∑ n ∈ Finset.range n₀, Λ n by
    apply Finset.sum_congr rfl
    intro n hn
    obtain rfl|n_zero := eq_or_ne n 0
    · simp only [ArithmeticFunction.map_zero, CharP.cast_eq_zero, zero_div, zero_mul]
    · convert mul_one _
      apply smoothIs1 n (Nat.zero_lt_of_ne_zero n_zero) ?_
      simp only [Finset.mem_range, n₀] at hn
      exact Nat.lt_ceil.mp hn |>.le]
  have vonBnd1 :
    ∀ n ∈ Finset.range (n₁ - n₀), ‖Λ (n + n₀)‖ ≤ Real.log (X * (1 + c₂ * ε)) := by
    intro n hn
    have n_add_n0_le_n1: (n : ℝ) + n₀ ≤ n₁ := by
      apply le_of_lt
      rw[Finset.mem_range] at hn
      rw[← add_lt_add_iff_right (-↑n₀), add_neg_cancel_right, add_comm, ← sub_eq_neg_add]
      exact_mod_cast hn
    have inter1: ‖ Λ (n + n₀)‖ ≤ Real.log (↑n + ↑n₀) := by
      rw[Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← Nat.cast_add]
      apply ArithmeticFunction.vonMangoldt_le_log
    have inter2: Real.log (↑n + ↑n₀) ≤ Real.log (↑n₁) := by
      exact_mod_cast Real.log_le_log (by positivity) n_add_n0_le_n1
    have inter3: Real.log (↑n₁) ≤ Real.log (X * (1 + c₂ * ε)) := by
      exact Real.log_le_log (by bound) (by linarith)
    exact le_imp_le_of_le_of_le inter1 inter3 inter2
  have bnd1 :
    ∑ n ∈ Finset.range (n₁ - n₀), ‖Λ (n + n₀)‖ * ‖F ((↑n + ↑n₀) / X)‖
    ≤ (n₁ - n₀) * Real.log (X * (1 + c₂ * ε)) := by
    have : (n₁ - n₀) * Real.log (X * (1 + c₂ * ε)) =
        (∑ n ∈ Finset.range (n₁ - n₀), Real.log (X * (1 + c₂ * ε))) := by
      rw[← Nat.cast_sub]
      · nth_rewrite 1 [← Finset.card_range (n₁ - n₀)]
        rw[Finset.cast_card, Finset.sum_const, smul_one_mul]
        exact Eq.symm (Finset.sum_const (Real.log (X * (1 + c₂ * ε))))
      exact n₁_ge_n₀
    rw [this]
    apply Finset.sum_le_sum
    intro n hn
    rw [← mul_one (Real.log (X * (1 + c₂ * ε)))]
    apply mul_le_mul (vonBnd1 _ hn) _ (norm_nonneg _) (log_nonneg (by bound))
    rw[Real.norm_of_nonneg, ← Nat.cast_add]
    · dsimp only [F]
      apply smooth1BddAbove
      bound
    rw[← Nat.cast_add]
    dsimp only [F]
    apply smooth1BddBelow
    bound
  have bnd2 :
    ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), ‖Λ (x + n₀)‖ ≤ (⌊X + 1⌋₊ - n₀) * Real.log (X + 1) := by
    have : (⌊X + 1⌋₊ - n₀) * Real.log (X + 1) =
        (∑ n ∈ Finset.range (⌊X + 1⌋₊ - n₀), Real.log (X + 1)) := by
      rw[← Nat.cast_sub]
      · nth_rewrite 1 [← Finset.card_range (⌊X + 1⌋₊ - n₀)]
        rw[Finset.cast_card, Finset.sum_const, smul_one_mul]
        exact Eq.symm (Finset.sum_const (Real.log (X + 1)))
      simp only [Nat.ceil_le, n₀]
      exact Preorder.le_trans (X * (1 - c₁ * ε)) X (↑⌊X + 1⌋₊) n₀_inside_le_X
        X_le_floor_add_one
    rw[this]
    apply Finset.sum_le_sum
    intro n hn
    have n_add_n0_le_X_add_one: (n : ℝ) + n₀ ≤ X + 1 := by
      rw[Finset.mem_range] at hn
      rw [← add_le_add_iff_right (-↑n₀), add_assoc, ← sub_eq_add_neg, sub_self, add_zero,
        ← sub_eq_add_neg]
      have temp: (n : ℝ) < ⌊X + 1⌋₊ - n₀ := by
        rw [← Nat.cast_sub, Nat.cast_lt]
        · exact hn
        simp only [Nat.ceil_le, n₀]
        exact le_trans n₀_inside_le_X X_le_floor_add_one
      have : ↑⌊X + 1⌋₊ - ↑n₀ ≤ X + 1 - ↑n₀ := by
        apply sub_le_sub_right floor_X_add_one_le_self
      exact le_of_lt (lt_of_le_of_lt' this temp)
    have inter1: ‖ Λ (n + n₀)‖ ≤ Real.log (↑n + ↑n₀) := by
      rw[Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← Nat.cast_add]
      apply ArithmeticFunction.vonMangoldt_le_log
    apply le_trans inter1
    exact_mod_cast Real.log_le_log (by positivity) (n_add_n0_le_X_add_one)
  clear vonBnd1
  have inter1 : Real.log (X * (1 + c₂ * ε)) ≤ Real.log (3 * X) := by
    apply Real.log_le_log (by positivity)
    have const_le_2: 1 + c₂ * ε ≤ 3 := by
      have : (3 : ℝ) = 1 + 2 := by ring
      rw[this]
      apply add_le_add_right
      rw[← mul_one 2]
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    rw[mul_comm]
    exact mul_le_mul const_le_2 (by rfl) (by positivity) (by positivity)
  calc
    _ = ‖∑ n ∈ Finset.range (n₁ - n₀), Λ (n + n₀) * F ((↑n + ↑n₀) / X) -
          ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), Λ (x + n₀) + Λ n₁ * F (↑n₁ / X)‖ := by
      congr 1
      ring
    _ ≤ (∑ n ∈ Finset.range (n₁ - n₀), ‖Λ (n + n₀)‖ * ‖F ((↑n + ↑n₀) / X)‖) +
        ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), ‖Λ (x + n₀)‖ +
        ‖Λ n₁‖ * ‖F (↑n₁ / X)‖ := by
      apply norm_add_le_of_le
      · apply norm_sub_le_of_le
        · apply norm_sum_le_of_le
          intro b hb
          exact norm_mul_le_of_le (by rfl) (by rfl)
        apply norm_sum_le_of_le
        intro b hb
        rfl
      exact_mod_cast norm_mul_le_of_le (by rfl) (by rfl)
    _ ≤ 2 * (X * ε * (3 * c₁ + c₂)) * Real.log X + Real.log (3 * X) := by
      apply add_le_add
      · apply le_trans <| add_le_add bnd1 bnd2
        rw [(by ring : 2 * (X * ε * (3 * c₁ + c₂)) = 2 * (X * ε * (c₁ + c₂)) + 4 * (X * ε * c₁)), add_mul]
        apply add_le_add
        · calc
            _ ≤ (X * ε * (c₂ + c₁)) * (Real.log (X) + Real.log (3)) := by
              apply mul_le_mul n₁_sub_n₀ _ (log_nonneg (by linarith)) (by positivity)
              rw[← Real.log_mul (by positivity) (by positivity)]
              nth_rewrite 3 [mul_comm]
              exact inter1
            _ ≤ 2 * ((X * ε * (c₂ + c₁)) * Real.log X) := by
              rw[two_mul, mul_add]
              bound
            _ = _ := by ring
        calc
          _ ≤ 2 * (X * ε * c₁) * (Real.log (X) + Real.log (3)) := by
            apply mul_le_mul _ _ (log_nonneg (by linarith)) (by positivity)
            · rw [(by ring : 2 * (X * ε * c₁) = (X * (1 + ε * c₁)) - (X * (1 - ε * c₁)))]
              apply sub_le_sub
              · apply le_trans floor_X_add_one_le_self
                ring_nf
                rw[add_comm, add_le_add_iff_left]
                exact X_bound_1
              nth_rewrite 2 [mul_comm]
              exact n₀_gt
            rw[← Real.log_mul (by positivity) (by norm_num), mul_comm]
            exact Real.log_le_log (by positivity) (by linarith)
          _ = 2 * (X * ε * c₁ * Real.log X) + 2 * (X * ε * c₁ * Real.log 3) := by ring
          _ ≤ 2 * (X * ε * c₁ * Real.log X) + 2 * (X * ε * c₁ * Real.log X) := by gcongr
          _ = _ := by ring
      · apply le_trans _ inter1
        rw[← mul_one (Real.log (X * (1 + c₂ * ε)))]
        apply mul_le_mul _ _ (norm_nonneg _) (log_nonneg (by bound))
        · rw[Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact le_trans ArithmeticFunction.vonMangoldt_le_log <|
            Real.log_le_log (mod_cast n₁_pos) n₁_le
        rw[Real.norm_of_nonneg <| smooth1BddBelow _ n₁_pos]
        apply smooth1BddAbove _ n₁_pos
    _ ≤ 2 * (X * ε * (3 * c₁ + c₂)) * (Real.log X + (Real.log X + Real.log 3)) := by
      rw [← Real.log_mul (by positivity) (by positivity), mul_comm X 3]
      nth_rewrite 2 [mul_add]
      apply add_le_add_right
      nth_rewrite 1 [← one_mul (Real.log (3 * X))]
      apply mul_le_mul_of_nonneg_right _ (log_nonneg (by linarith))
      linarith
    _ = 4 * (X * ε * (3 * c₁ + c₂)) * Real.log X +
          2 * (X * ε * (3 * c₁ + c₂)) * Real.log 3 := by ring
    _ ≤ 4 * (X * ε * (3 * c₁ + c₂)) * Real.log X +
          2 * (X * ε * (3 * c₁ + c₂)) * Real.log X := by gcongr
    _ = _ := by
      rw [C_eq]
      ring
theorem SmoothedChebyshevClose {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1) :
    ∃ C > 0, ∀ (X : ℝ) (_ : 3 < X) (ε : ℝ) (_ : 0 < ε) (_ : ε < 1) (_ : 2 < X * ε),
    ‖SmoothedChebyshev SmoothingF ε X - ψ X‖ ≤ C * ε * X * Real.log X := by
  obtain ⟨c₁, c₁_pos, c₁_eq, hc₁⟩ := Smooth1Properties_below suppSmoothingF mass_one
  obtain ⟨c₂, c₂_pos, c₂_eq, hc₂⟩ := Smooth1Properties_above suppSmoothingF
  have c₁_lt : c₁ < 1 := by
    rw[c₁_eq]
    exact lt_trans (Real.log_two_lt_d9) (by norm_num)
  have c₂_lt : c₂ < 2 := by
    rw[c₂_eq]
    nth_rewrite 3 [← mul_one 2]
    apply mul_lt_mul'
    · rfl
    · exact lt_trans (Real.log_two_lt_d9) (by norm_num)
    · exact Real.log_nonneg (by norm_num)
    · positivity
  let C : ℝ := 6 * (3 * c₁ + c₂)
  have C_eq : C = 6 * (3 * c₁ + c₂) := rfl
  clear_value C
  have Cpos : 0 < C := by
    rw [C_eq]
    positivity
  refine ⟨C, Cpos, fun X X_ge_C ε εpos ε_lt_one ↦ ?_⟩
  have X_gt_zero : (0 : ℝ) < X := by linarith
  have n_on_X_pos {n : ℕ} (npos : 0 < n) :
      0 < n / X := by
    have : (0 : ℝ) < n := by exact_mod_cast npos
    positivity
  have smooth1BddAbove (n : ℕ) (npos : 0 < n) :
      Smooth1 SmoothingF ε (n / X) ≤ 1 :=
    Smooth1LeOne SmoothingFnonneg mass_one εpos (n_on_X_pos npos)
  have smooth1BddBelow (n : ℕ) (npos : 0 < n) :
      Smooth1 SmoothingF ε (n / X) ≥ 0 :=
    Smooth1Nonneg SmoothingFnonneg (n_on_X_pos npos) εpos
  have smoothIs1 (n : ℕ) (npos : 0 < n) (n_le : n ≤ X * (1 - c₁ * ε)) :
      Smooth1 SmoothingF ε (↑n / X) = 1 := by
    apply hc₁ (ε := ε) (n / X) εpos (n_on_X_pos npos)
    exact (div_le_iff₀' X_gt_zero).mpr n_le
  have smoothIs0 (n : ℕ) (n_le : (1 + c₂ * ε) ≤ n / X) :=
    hc₂ (ε := ε) (n / X) ⟨εpos, ε_lt_one⟩ n_le
  have ε_pos: ε > 0 := by linarith
  have X_pos: X > 0 := by linarith
  have X_gt_three : 3 < X := by linarith
  intro X_bound
  have X_bound_1 : 1 ≤ X * ε * c₁ := by
    rw[c₁_eq, ← div_le_iff₀]
    · have : 1 / Real.log 2 < 2 := by
        nth_rewrite 2 [← one_div_one_div 2]
        rw[one_div_lt_one_div]
        · exact lt_of_le_of_lt (by norm_num) (Real.log_two_gt_d9)
        · exact Real.log_pos (by norm_num)
        norm_num
      exact le_of_lt (gt_trans X_bound this)
    exact Real.log_pos (by norm_num)
  have X_bound_2 : 1 ≤ X * ε * c₂ := by
    rw[c₂_eq, ← div_le_iff₀]
    · have : 1 / (2 * Real.log 2) < 2 := by
        nth_rewrite 3 [← one_div_one_div 2]
        · rw[one_div_lt_one_div, ← one_mul (1 / 2)]
          · apply mul_lt_mul
            · norm_num
            · apply le_of_lt
              exact lt_trans (by norm_num) (Real.log_two_gt_d9)
            repeat norm_num
          · norm_num
            exact Real.log_pos (by norm_num)
          · norm_num
      exact le_of_lt (gt_trans X_bound this)
    norm_num
    exact Real.log_pos (by norm_num)
  rw [SmoothedChebyshevDirichlet diffSmoothingF SmoothingFnonneg suppSmoothingF
    mass_one (by linarith) εpos ε_lt_one]
  convert SmoothedChebyshevClose_aux SmoothingF c₁ c₁_pos c₁_lt c₂ c₂_pos c₂_lt hc₂ C C_eq ε
    ε_pos ε_lt_one X X_pos X_gt_three X_bound_1 X_bound_2 smooth1BddAbove smooth1BddBelow
    smoothIs1 smoothIs0
def LogDerivZetaHasBound (n₁ n₂ : ℝ) (A C : ℝ) : Prop := ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ici (1 - A / Real.log |t| ^ n₁)), ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤
    C * Real.log |t| ^ n₂
noncomputable def I₁ (SmoothingF : ℝ → ℝ) (ε X T : ℝ) : ℂ :=
  (1 / (2 * π * I)) * (I * (∫ t : ℝ in Iic (-T),
      SmoothedChebyshevIntegrand SmoothingF ε X ((1 + (Real.log X)⁻¹) + t * I)))
noncomputable def I₂ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * ((∫ σ in σ₁..(1 + (Real.log X)⁻¹),
    SmoothedChebyshevIntegrand SmoothingF ε X (σ - T * I)))
noncomputable def I₃₇ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * (I * (∫ t in (-T)..T,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ₁ + t * I)))
noncomputable def I₈ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * ((∫ σ in σ₁..(1 + (Real.log X)⁻¹),
    SmoothedChebyshevIntegrand SmoothingF ε X (σ + T * I)))
noncomputable def I₉ (SmoothingF : ℝ → ℝ) (ε X T : ℝ) : ℂ :=
  (1 / (2 * π * I)) * (I * (∫ t : ℝ in Ici T,
      SmoothedChebyshevIntegrand SmoothingF ε X ((1 + (Real.log X)⁻¹) + t * I)))
noncomputable def I₃ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * (I * (∫ t in (-T)..(-3),
    SmoothedChebyshevIntegrand SmoothingF ε X (σ₁ + t * I)))
noncomputable def I₇ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * (I * (∫ t in (3 : ℝ)..T,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ₁ + t * I)))
noncomputable def I₄ (SmoothingF : ℝ → ℝ) (ε X σ₁ σ₂ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * ((∫ σ in σ₂..σ₁,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ - 3 * I)))
noncomputable def I₆ (SmoothingF : ℝ → ℝ) (ε X σ₁ σ₂ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * ((∫ σ in σ₂..σ₁,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ + 3 * I)))
noncomputable def I₅ (SmoothingF : ℝ → ℝ) (ε X σ₂ : ℝ) : ℂ :=
  (1 / (2 * π * I)) *
    (I * (∫ t in (-3)..3, SmoothedChebyshevIntegrand SmoothingF ε X (σ₂ + t * I)))
theorem realDiff_of_complexDiff {f : ℂ → ℂ} (s : ℂ) (hf : DifferentiableAt ℂ f s) :
    ContinuousAt (fun (x : ℝ) ↦ f (s.re + x * I)) s.im := by
  apply ContinuousAt.comp _ (by fun_prop)
  convert hf.continuousAt
  simp
def LogDerivZetaIsHoloSmall (σ₂ : ℝ) : Prop :=
    HolomorphicOn (fun (s : ℂ) ↦ deriv riemannZeta s / (riemannZeta s))
    (((uIcc σ₂ 2)  ×ℂ (uIcc (-3) 3)) \ {1})
theorem dlog_riemannZeta_bdd_on_vertical_lines_explicit {σ₀ : ℝ} (σ₀_gt : 1 < σ₀) :
  ∀(t : ℝ), ‖(-deriv riemannZeta (σ₀ + t * I) / riemannZeta (σ₀ + t * I))‖ ≤ ‖(deriv riemannZeta σ₀ / riemannZeta σ₀)‖ :=
  fun _ ↦ dlog_riemannZeta_bdd_on_vertical_lines_generalized _ _ _ σ₀_gt <| le_refl _
theorem dlog_riemannZeta_bdd_on_vertical_lines {σ₀ : ℝ} (σ₀_gt : 1 < σ₀) :
    ∃ c > 0, ∀(t : ℝ), ‖deriv riemannZeta (σ₀ + t * I) / riemannZeta (σ₀ + t * I)‖ ≤ c := by
  refine ⟨1 + ‖(deriv riemannZeta σ₀ / riemannZeta σ₀)‖, (by positivity), fun t ↦ ?_⟩
  have := dlog_riemannZeta_bdd_on_vertical_lines_explicit σ₀_gt t
  rw [neg_div, norm_neg] at this
  exact le_trans this (lt_one_add _).le
theorem SmoothedChebyshevPull1_aux_integrable {SmoothingF : ℝ → ℝ} {ε : ℝ} (ε_pos : 0 < ε)
    (ε_lt_one : ε < 1)
    {X : ℝ} (X_gt : 3 < X)
    {σ₀ : ℝ} (σ₀_gt : 1 < σ₀) (σ₀_le_2 : σ₀ ≤ 2)
    (suppSmoothingF : support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ (x : ℝ) in Ioi 0, SmoothingF x / x = 1)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    :
    Integrable (fun (t : ℝ) ↦
      SmoothedChebyshevIntegrand SmoothingF ε X (σ₀ + (t : ℂ) * I)) volume := by
  obtain ⟨C, C_pos, hC⟩ := dlog_riemannZeta_bdd_on_vertical_lines σ₀_gt
  let c : ℝ := C * X ^ σ₀
  have : ∀ t, ‖(fun (t : ℝ) ↦ (- deriv riemannZeta (σ₀ + (t : ℂ) * I)) /
    riemannZeta (σ₀ + (t : ℂ) * I) *
    (X : ℂ) ^ (σ₀ + (t : ℂ) * I)) t‖ ≤ c := by
    intro t
    simp only [Complex.norm_mul, c]
    gcongr
    · convert! hC t using 1
      simp
    · rw [Complex.norm_cpow_eq_rpow_re_of_nonneg]
      · simp
      · linarith
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, ne_eq]
        linarith
  convert (SmoothedChebyshevDirichlet_aux_integrable ContDiffSmoothingF SmoothingFnonneg
    suppSmoothingF mass_one ε_pos ε_lt_one σ₀_gt σ₀_le_2).bdd_mul
      (c := c) ?_ (ae_of_all _ this) using 2
  · unfold SmoothedChebyshevIntegrand
    ring
  · apply Continuous.aestronglyMeasurable
    rw [← continuousOn_univ]
    intro t _
    let s := σ₀ + (t : ℂ) * I
    have s_ne_one : s ≠ 1 := by
      intro h
      have : σ₀ = 1 := by
        have := congr_arg Complex.re h
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, one_re, s] at this
        exact this
      linarith [σ₀_gt]
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · have diffζ := differentiableAt_riemannZeta s_ne_one
      apply ContinuousAt.div
      · apply ContinuousAt.neg
        have : DifferentiableAt ℂ (fun s ↦ deriv riemannZeta s) s :=
          differentiableAt_deriv_riemannZeta s_ne_one
        convert realDiff_of_complexDiff (s := σ₀ + (t : ℂ) * I) this <;> simp
      · convert realDiff_of_complexDiff (s := σ₀ + (t : ℂ) * I) diffζ <;> simp
      · apply riemannZeta_ne_zero_of_one_lt_re
        simp [σ₀_gt]
    · apply ContinuousAt.comp _ (by fun_prop)
      apply continuousAt_const_cpow
      norm_cast
      linarith
theorem SmoothedChebyshevPull1 {SmoothingF : ℝ → ℝ} {ε : ℝ} (ε_pos : 0 < ε)
    (ε_lt_one : ε < 1)
    (X : ℝ) (X_gt : 3 < X)
    {T : ℝ} (T_pos : 0 < T) {σ₁ : ℝ}
    (σ₁_pos : 0 < σ₁) (σ₁_lt_one : σ₁ < 1)
    (holoOn : HolomorphicOn (deriv riemannZeta / riemannZeta) ((Icc σ₁ 2) ×ℂ (Icc (-T) T) \ {1}))
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF) :
    SmoothedChebyshev SmoothingF ε X =
      I₁ SmoothingF ε X T -
      I₂ SmoothingF ε T X σ₁ +
      I₃₇ SmoothingF ε T X σ₁ +
      I₈ SmoothingF ε T X σ₁ +
      I₉ SmoothingF ε X T
      + mellin (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) 1 * X := by
  unfold SmoothedChebyshev
  unfold VerticalIntegral'
  have X_eq_gt_one : 1 < 1 + (Real.log X)⁻¹ := by
    nth_rewrite 1 [← add_zero 1]
    bound
  have X_eq_lt_two : (1 + (Real.log X)⁻¹) < 2 := by
    rw[← one_add_one_eq_two]
    gcongr
    exact inv_lt_one_of_one_lt₀ <| logt_gt_one X_gt.le
  have X_eq_le_two : 1 + (Real.log X)⁻¹ ≤ 2 := X_eq_lt_two.le
  rw [verticalIntegral_split_three (a := -T) (b := T)]
  swap
  · exact SmoothedChebyshevPull1_aux_integrable ε_pos ε_lt_one X_gt X_eq_gt_one
      X_eq_le_two suppSmoothingF SmoothingFnonneg mass_one ContDiffSmoothingF
  · have temp : ↑(1 + (Real.log X)⁻¹) = (1 : ℂ) + ↑(Real.log X)⁻¹ := by simp
    unfold I₁
    simp only [smul_eq_mul, mul_add, temp, sub_eq_add_neg, add_assoc, add_left_cancel_iff]
    unfold I₉
    nth_rewrite 6 [add_comm]
    simp only [← add_assoc]
    rw [add_right_cancel_iff,
        ← add_right_inj (1 / (2 * ↑π * I) *
          -VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) (1 + (Real.log X)⁻¹) (-T) T),
        ← mul_add, ← sub_eq_neg_add, sub_self, mul_zero]
    unfold VIntegral I₂ I₃₇ I₈
    simp only [smul_eq_mul, temp, ← add_assoc, ← mul_neg, ← mul_add]
    let fTempRR : ℝ → ℝ → ℂ := fun x ↦ fun y ↦
      SmoothedChebyshevIntegrand SmoothingF ε X ((x : ℝ) + (y : ℝ) * I)
    let fTempC : ℂ → ℂ := fun z ↦ fTempRR z.re z.im
    have : ∫ (y : ℝ) in -T..T,
        SmoothedChebyshevIntegrand SmoothingF ε X (1 + ↑(Real.log X)⁻¹ + ↑y * I) =
        ∫ (y : ℝ) in -T..T, fTempRR (1 + (Real.log X)⁻¹) y := by
        unfold fTempRR
        simp only [temp]
    rw[this]
    have : ∫ (σ₀ : ℝ) in σ₁..1 + (Real.log X)⁻¹,
        SmoothedChebyshevIntegrand SmoothingF ε X (↑σ₀ - ↑T * I) =
        ∫ (x : ℝ) in σ₁..1 + (Real.log X)⁻¹, fTempRR x (-T) := by
        unfold fTempRR
        simp only [ofReal_neg, neg_mul, sub_eq_add_neg]
    rw[this]
    have : ∫ (t : ℝ) in -T..T,
        SmoothedChebyshevIntegrand SmoothingF ε X (↑σ₁ + ↑t * I) =
        ∫ (y : ℝ) in -T..T, fTempRR σ₁ y := rfl
    rw[this]
    have : ∫ (σ₀ : ℝ) in σ₁..1 + (Real.log X)⁻¹,
        SmoothedChebyshevIntegrand SmoothingF ε X (↑σ₀ + ↑T * I) =
        ∫ (x : ℝ) in σ₁..1 + (Real.log X)⁻¹, fTempRR x T := rfl
    rw[this]
    have : (((I * -∫ (y : ℝ) in -T..T, fTempRR (1 + (Real.log X)⁻¹) y) +
        -∫ (x : ℝ) in σ₁..1 + (Real.log X)⁻¹, fTempRR x (-T)) +
        I * ∫ (y : ℝ) in -T..T, fTempRR σ₁ y) +
        ∫ (x : ℝ) in σ₁..1 + (Real.log X)⁻¹, fTempRR x T =
        -(2 * ↑π * I) * RectangleIntegral' fTempC (σ₁ - T * I) (1 + ↑(Real.log X)⁻¹ + T * I) := by
        unfold RectangleIntegral' RectangleIntegral HIntegral VIntegral fTempC
        simp only [mul_neg, one_div, mul_inv_rev, inv_I, neg_mul, sub_im, ofReal_im, mul_im,
          ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_sub, ofReal_neg, add_re,
          neg_re, mul_re, sub_self, neg_zero, add_im, neg_im, zero_add, sub_re, sub_zero,
          ofReal_inv, one_re, inv_re, normSq_ofReal, div_self_mul_self', one_im, inv_im,
          zero_div, ofReal_add, ofReal_one, smul_eq_mul, neg_neg]
        ring_nf
        simp only [I_sq, neg_mul, one_mul, ne_eq, ofReal_eq_zero, pi_ne_zero, not_false_eq_true,
          mul_inv_cancel_right₀, sub_neg_eq_add, I_pow_three]
        ring_nf
    rw[this]
    field_simp
    rw[mul_comm, eq_comm, neg_add_eq_zero]
    have pInRectangleInterior :
        (Rectangle (σ₁ - ↑T * I) (1 + (Real.log X)⁻¹ + T * I) ∈ nhds 1) := by
      refine rectangle_mem_nhds_iff.mpr ?_
      refine mem_reProdIm.mpr ?_
      simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        sub_zero, ofReal_inv, add_re, one_re, inv_re, normSq_ofReal, div_self_mul_self', add_zero,
        sub_im, mul_im, zero_sub, add_im, one_im, inv_im, neg_zero, zero_div, zero_add]
      constructor
      · unfold uIoo
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        exact mem_Ioo.mpr ⟨σ₁_lt_one, (by linarith)⟩
      · unfold uIoo
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        exact mem_Ioo.mpr ⟨(by linarith), (by linarith)⟩
    apply ResidueTheoremOnRectangleWithSimplePole'
    · simp; linarith
    · simp; linarith
    · simp only [one_div]
      exact pInRectangleInterior
    · apply DifferentiableOn.mul
      · apply DifferentiableOn.mul
        · simp only [re_add_im]
          have : (fun z ↦ -deriv riemannZeta z / riemannZeta z) = -(deriv riemannZeta / riemannZeta) := by ext; simp; ring
          rw [this]
          apply DifferentiableOn.neg
          apply holoOn.mono
          apply Set.sdiff_subset_sdiff_left
          apply reProdIm_subset_iff'.mpr
          left
          simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            sub_zero, one_div, ofReal_inv, add_re, one_re, inv_re, normSq_ofReal,
            div_self_mul_self', add_zero, sub_im, mul_im, zero_sub, add_im, one_im, inv_im,
            neg_zero, zero_div, zero_add]
          constructor <;> apply uIcc_subset_Icc <;> constructor <;> linarith
        · intro s hs
          apply DifferentiableAt.differentiableWithinAt
          simp only [re_add_im]
          apply Smooth1MellinDifferentiable ContDiffSmoothingF suppSmoothingF ⟨ε_pos, ε_lt_one⟩
            SmoothingFnonneg mass_one
          have := mem_reProdIm.mp hs.1 |>.1
          simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            sub_zero, one_div, ofReal_inv, add_re, one_re, inv_re, normSq_ofReal,
            div_self_mul_self', add_zero] at this
          rw [uIcc_of_le (by linarith)] at this
          linarith [this.1]
      · intro s hs
        apply DifferentiableAt.differentiableWithinAt
        simp only [re_add_im]
        apply DifferentiableAt.const_cpow (by fun_prop)
        left
        norm_cast
        linarith
    · let U : Set ℂ := Rectangle (σ₁ - ↑T * I) (1 + (Real.log X)⁻¹ + T * I)
      let f : ℂ → ℂ := fun z ↦ -deriv riemannZeta z / riemannZeta z
      let g : ℂ → ℂ := fun z ↦ mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) z * ↑X ^ z
      unfold fTempC fTempRR SmoothedChebyshevIntegrand
      simp only [re_add_im]
      have g_holc : HolomorphicOn g U := by
        intro u uInU
        apply DifferentiableAt.differentiableWithinAt
        simp only [g]
        apply DifferentiableAt.mul
        · apply Smooth1MellinDifferentiable ContDiffSmoothingF suppSmoothingF ⟨ε_pos, ε_lt_one⟩
            SmoothingFnonneg mass_one
          simp only [ofReal_inv, U] at uInU
          unfold Rectangle at uInU
          rw[Complex.mem_reProdIm] at uInU
          have := uInU.1
          simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            sub_zero, add_re, one_re, inv_re, normSq_ofReal, div_self_mul_self', add_zero] at this
          rw [uIcc_of_le (by linarith)] at this
          linarith [this.1]
        · unfold HPow.hPow instHPow
          apply DifferentiableAt.const_cpow differentiableAt_fun_id
          left
          norm_cast
          linarith
      have f_near_p : (f - fun (z : ℂ) => 1 * (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
        simp only [one_mul, f]
        exact riemannZetaLogDerivResidueBigO
      convert ResidueMult g_holc pInRectangleInterior f_near_p using 1
      ext
      simp [f, g]
      ring
lemma interval_membership (r : ℝ) (a b : ℝ) (h1 : r ∈ Set.Icc (min a b) (max a b)) (h2 : a < b) :
    a ≤ r ∧ r ≤ b := by
  have min_eq : min a b = a := min_eq_left (le_of_lt h2)
  have max_eq : max a b = b := max_eq_right (le_of_lt h2)
  rw [min_eq, max_eq] at h1
  rw [← @mem_Icc]
  exact h1
lemma verticalIntegral_split_three_finite {s a b e σ : ℝ} {f : ℂ → ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ f (σ + t * I)) (Icc s e))
    (hab: s < a ∧ a < b ∧ b < e):
    VIntegral f σ s e =
    VIntegral f σ s a +
    VIntegral f σ a b +
    VIntegral f σ b e := by
  dsimp [VIntegral]
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at hf
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a),
    ← intervalIntegral.integral_add_adjacent_intervals (a := a) (b := b)]
  · ring
  all_goals
    apply IntervalIntegrable.mono_set hf
    apply uIcc_subset_uIcc <;> apply mem_uIcc_of_le <;> linarith
lemma verticalIntegral_split_three_finite' {s a b e σ : ℝ} {f : ℂ → ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ f (σ + t * I)) (Icc s e))
    (hab: s < a ∧ a < b ∧ b < e):
    (1 : ℂ) / (2 * π * I) * (VIntegral f σ s e) =
    (1 : ℂ) / (2 * π * I) * (VIntegral f σ s a) +
    (1 : ℂ) / (2 * π * I) * (VIntegral f σ a b) +
    (1 : ℂ) / (2 * π * I) * (VIntegral f σ b e) := by
  have : (1 : ℂ) / (2 * π * I) * (VIntegral f σ s a) +
      (1 : ℂ) / (2 * π * I) * (VIntegral f σ a b) +
      (1 : ℂ) / (2 * π * I) * (VIntegral f σ b e) =
        (1 : ℂ) / (2 * π * I) * ((VIntegral f σ s a) +
    (VIntegral f σ a b) +
    (VIntegral f σ b e)) := by ring
  rw [this]
  clear this
  rw [← verticalIntegral_split_three_finite hf hab]
theorem SmoothedChebyshevPull2_aux1 {T σ₁ : ℝ} (σ₁lt : σ₁ < 1)
  (holoOn : HolomorphicOn (deriv riemannZeta / riemannZeta) (Icc σ₁ 2 ×ℂ Icc (-T) T \ {1})) :
  ContinuousOn (fun (t : ℝ) ↦ -deriv riemannZeta (σ₁ + t * I) / riemannZeta (σ₁ + t * I)) (Icc (-T) T) := by
  rw [show (fun (t : ℝ) ↦ -deriv riemannZeta (↑σ₁ + ↑t * I) / riemannZeta (↑σ₁ + ↑t * I)) =
      -(deriv riemannZeta / riemannZeta) ∘ (fun (t : ℝ) ↦ ↑σ₁ + ↑t * I) by ext; simp; ring_nf]
  apply ContinuousOn.neg
  apply holoOn.continuousOn.comp (by fun_prop)
  intro t ht
  simp only [Set.mem_sdiff, mem_singleton_iff]
  constructor
  · apply mem_reProdIm.mpr
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, left_mem_Icc, ht, and_true]
    linarith
  · intro h
    replace h := congr_arg re h
    simp at h
    linarith
theorem SmoothedChebyshevPull2 {SmoothingF : ℝ → ℝ} {ε : ℝ} (ε_pos : 0 < ε) (ε_lt_one : ε < 1)
    (X : ℝ) (_ : 3 < X)
    {T : ℝ} (T_pos : 3 < T) {σ₁ σ₂ : ℝ}
    (σ₂_pos : 0 < σ₂) (σ₁_lt_one : σ₁ < 1)
    (σ₂_lt_σ₁ : σ₂ < σ₁)
    (holoOn : HolomorphicOn (deriv riemannZeta / riemannZeta) ((Icc σ₁ 2) ×ℂ (Icc (-T) T) \ {1}))
    (holoOn2 : HolomorphicOn (SmoothedChebyshevIntegrand SmoothingF ε X)
      (Icc σ₂ 2 ×ℂ Icc (-3) 3 \ {1}))
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1)
    (diff_SmoothingF : ContDiff ℝ 1 SmoothingF) :
    I₃₇ SmoothingF ε T X σ₁ =
      I₃ SmoothingF ε T X σ₁ -
      I₄ SmoothingF ε X σ₁ σ₂ +
      I₅ SmoothingF ε X σ₂ +
      I₆ SmoothingF ε X σ₁ σ₂ +
      I₇ SmoothingF ε T X σ₁ := by
  let z : ℂ := σ₂ - 3 * I
  let w : ℂ := σ₁ + 3 * I
  have σ₁_pos : 0 < σ₁ := by linarith
  have sub : z.Rectangle w ⊆ Icc σ₂ 2 ×ℂ Icc (-3) 3 \ {1} := by
    intro x hx
    obtain ⟨h1, h2⟩ := interval_membership x.re z.re w.re hx.1 (by simpa [z, w] using σ₂_lt_σ₁)
    obtain ⟨h3, h4⟩ := interval_membership x.im z.im w.im hx.2 (by norm_num [z, w])
    simp [z, w] at h1 h2 h3 h4
    exact ⟨⟨⟨h1, by linarith⟩, h3, h4⟩, fun h ↦ by rw [Set.mem_singleton_iff.1 h] at h2; simp at h2; linarith⟩
  have zero_over_box := HolomorphicOn.vanishesOnRectangle holoOn2 sub
  have splitting : I₃₇ SmoothingF ε T X σ₁ =
    I₃ SmoothingF ε T X σ₁ + I₅ SmoothingF ε X σ₁ + I₇ SmoothingF ε T X σ₁ := by
    unfold I₃₇ I₃ I₅ I₇
    apply verticalIntegral_split_three_finite'
    · apply ContinuousOn.integrableOn_Icc
      unfold SmoothedChebyshevIntegrand
      apply ContinuousOn.mul
      · apply ContinuousOn.mul
        · apply SmoothedChebyshevPull2_aux1 σ₁_lt_one holoOn
        · apply continuousOn_of_forall_continuousAt
          intro t t_mem
          have := Smooth1MellinDifferentiable diff_SmoothingF suppSmoothingF ⟨ε_pos, ε_lt_one⟩
            SmoothingFnonneg mass_one (s := ↑σ₁ + ↑t * I) (by simpa)
          simpa using realDiff_of_complexDiff _ this
      · apply continuousOn_of_forall_continuousAt
        intro t t_mem
        apply ContinuousAt.comp
        · refine continuousAt_const_cpow' ?_
          intro h
          have : σ₁ = 0 := by
            have h_real : (↑σ₁ + ↑t * I).re = (0 : ℂ).re := by
              rw [h]
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero, zero_re] at h_real
            exact h_real
          linarith
        ·
          apply ContinuousAt.add
          · exact continuousAt_const
          · apply ContinuousAt.mul
            · apply continuous_ofReal.continuousAt
            · exact continuousAt_const
    · refine ⟨by linarith, by linarith, by linarith⟩
  calc I₃₇ SmoothingF ε T X σ₁ =
        I₃₇ SmoothingF ε T X σ₁ - (1 / (2 * π * I)) * (0 : ℂ) := by simp
    _ = I₃₇ SmoothingF ε T X σ₁ - (1 / (2 * π * I)) *
        (RectangleIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z w) := by rw [← zero_over_box]
    _ = I₃₇ SmoothingF ε T X σ₁ - (1 / (2 * π * I)) *
        (HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re z.im
        - HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re w.im
        + VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im
        - VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by
      simp [RectangleIntegral]
    _ = I₃₇ SmoothingF ε T X σ₁ -
        ((1 / (2 * π * I)) * HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re z.im
        - (1 / (2 * π * I)) * HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re w.im
        + (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im
        - (1 / (2 * π * I)) *
            VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by ring
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - (1 / (2 * π * I)) * HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re w.im
    + (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im
    - (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by
      simp only [one_div, mul_inv_rev, inv_I, neg_mul, HIntegral, sub_im, ofReal_im, mul_im,
        re_ofNat, I_im, mul_one, im_ofNat, I_re, mul_zero, add_zero, zero_sub, ofReal_neg,
        ofReal_ofNat, sub_re, ofReal_re, mul_re, sub_self, sub_zero, add_re, add_im, zero_add,
        sub_neg_eq_add, I₄, sub_right_inj, add_left_inj, neg_inj, mul_eq_mul_left_iff, mul_eq_zero,
        I_ne_zero, inv_eq_zero, ofReal_eq_zero, OfNat.ofNat_ne_zero, or_false, false_or, z, w]
      left
      rfl
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im
    - (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by
      simp only [one_div, mul_inv_rev, inv_I, neg_mul, HIntegral, add_im, ofReal_im, mul_im,
        re_ofNat, I_im, mul_one, im_ofNat, I_re, mul_zero, add_zero, zero_add, ofReal_ofNat, sub_re,
        ofReal_re, mul_re, sub_self, sub_zero, add_re, sub_neg_eq_add, sub_im, zero_sub, I₆, w, z]
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₁
    - (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by
      simp only [one_div, mul_inv_rev, inv_I, neg_mul, VIntegral, add_re, ofReal_re, mul_re,
        re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one, sub_self, add_zero, sub_im, ofReal_im,
        mul_im, zero_sub, add_im, zero_add, smul_eq_mul, sub_re, sub_zero, sub_neg_eq_add, I₅,
        w, z]
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₁
    - I₅ SmoothingF ε X σ₂) := by
      simp only [I₅, one_div, mul_inv_rev, inv_I, neg_mul, VIntegral, sub_re, ofReal_re, mul_re,
        re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one, sub_self, sub_zero, sub_im, ofReal_im,
        mul_im, add_zero, zero_sub, add_im, zero_add, smul_eq_mul, sub_neg_eq_add, z, w]
    _ = I₃ SmoothingF ε T X σ₁
    + I₅ SmoothingF ε X σ₁
    + I₇ SmoothingF ε T X σ₁
    - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₁
    - I₅ SmoothingF ε X σ₂) := by
      rw [splitting]
    _ = I₃ SmoothingF ε T X σ₁
    - I₄ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₂
    + I₆ SmoothingF ε X σ₁ σ₂
    + I₇ SmoothingF ε T X σ₁ := by
      ring
theorem poisson_kernel_integrable (x : ℝ) (hx : x ≠ 0) :
  MeasureTheory.Integrable (fun (t : ℝ) ↦ (‖x + t * I‖^2)⁻¹) := by
  have h1 : ∀ t : ℝ, ‖x + t * I‖^2 = x^2 + t^2 := by
    intro t
    rw [← normSq_eq_norm_sq, normSq_add_mul_I]
  simp_rw [h1]
  apply integrable_comp_mul_left_iff _ hx |>.mp
  have : (fun t ↦ (x ^ 2 + (x * t) ^ 2) ⁻¹) = (fun t ↦ (1 / x ^ 2) * (1 + t ^ 2) ⁻¹) := by
    ext
    field_simp
  rw [this]
  apply integrable_inv_one_add_sq.const_mul
theorem ae_volume_of_contains_compl_singleton_zero
  (s : Set ℝ)
  (h : (univ : Set ℝ) \ {0} ⊆ s) :
  s ∈ (MeasureTheory.ae volume) :=
  mem_ae_iff.2 (measure_mono_null (fun _ hx ↦ Classical.byContradiction fun h0 ↦ hx (h ⟨trivial, h0⟩))
    volume_singleton)
theorem integral_evaluation (x : ℝ) (T : ℝ) (T_large : 3 < T) :
    ∫ (t : ℝ) in Iic (-T), (‖x + t * I‖ ^ 2)⁻¹ ≤ T⁻¹ := by
  have h2 : ∫ t in Iic (-T), (t ^ 2)⁻¹ = T⁻¹ := by
    rw [← integral_comp_neg_Ioi]
    conv => lhs; arg 2; ext x; rw [show ((-x) ^ 2)⁻¹ = x ^ (-2 : ℝ) by simp [zpow_ofNat]]
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by linarith)]
    ring_nf
    rw [rpow_neg_one]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
    (Integrable.of_integral_ne_zero (by rw [h2]; positivity))
    (ae_restrict_of_forall_mem measurableSet_Iic fun t ht ↦ ?_)).trans h2.le
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  exact inv_anti₀ (by nlinarith [mem_Iic.1 ht]) (le_add_of_nonneg_left (sq_nonneg x))
lemma IBound_aux1 (X₀ : ℝ) (X₀pos : X₀ > 0) {k : ℝ} (k_pos : 0 < k) : ∃ C ≥ 1, ∀ X ≥ X₀, Real.log X ^ k ≤ C * X := by
  have ⟨M, hM⟩ := Filter.eventually_atTop.mp (isLittleO_log_rpow_rpow_atTop k zero_lt_one).eventuallyLE
  let f := fun X ↦ Real.log X ^ k / X
  set I := Icc X₀ M with defI
  have : 0 ∉ I := notMem_Icc_of_lt X₀pos
  have f_cont : ContinuousOn f (Icc X₀ M) := by
    unfold f
    refine ContinuousOn.div₀ (ContinuousOn.rpow (continuousOn_log.mono ?_) continuousOn_const (fun _ _ ↦ Or.inr k_pos)) (continuousOn_id' _) (fun x hx h ↦ ?_)
    · simp only [subset_compl_singleton_iff, ← defI, this, not_false_eq_true]
    · rw [← defI, h] at hx
      exact this hx
  have ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn f_cont
  use max C₁ 1, le_max_right C₁ 1
  intro X hX
  have Xpos : X > 0 := lt_of_lt_of_le X₀pos hX
  by_cases hXM : X ≤ M
  · rw[← div_le_iff₀ Xpos]
    calc
      f X ≤ ‖f X‖ := le_norm_self _
      _ ≤ C₁ := hC₁ X ⟨hX, hXM⟩
      _ ≤ max C₁ 1 := le_max_left C₁ 1
  · calc
      Real.log X ^ k ≤ ‖Real.log X ^ k‖ := le_norm_self _
      _ ≤ ‖X ^ 1‖ := by exact_mod_cast hM X (by linarith[hXM])
      _ = 1 * X := by
        rw[pow_one, one_mul]
        apply norm_of_nonneg
        exact Xpos.le
      _ ≤ max C₁ 1 * X := by
        rw[mul_le_mul_iff_left₀ Xpos]
        exact le_max_right C₁ 1
def I1BoundGenProp (SmoothingF : ℝ → ℝ) : Prop := ∃ C > 0, ∀(ε : ℝ) (_ : 0 < ε)
    (_ : ε < 1)
    (X : ℝ) (_ : 3 < X)
    {T : ℝ} (_ : 3 < T),
    ‖I₁ SmoothingF ε X T‖ ≤ C * X * Real.log X / (ε * T)
theorem I1Bound
    {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2) (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1) :
    I1BoundGenProp SmoothingF := by
  obtain ⟨M, Mpos, hM⟩ := MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF
  obtain ⟨K, K0, hK⟩ := triv_bound_zeta
  refine ⟨(K + 1) * M * rexp 1, by positivity, fun ε hε hε1 X hX T hT ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  have hl : 1 < Real.log X := logt_gt_one hX.le
  have hl0 : 0 < Real.log X := by linarith
  set σ : ℝ := 1 + (Real.log X)⁻¹ with hσ
  have hσ1 : 1 < σ := by linarith [inv_pos.2 hl0]
  have hσ2 : σ ≤ 2 := by linarith [inv_lt_one_of_one_lt₀ hl]
  have hb : ∀ t : ℝ, ‖SmoothedChebyshevIntegrand SmoothingF ε X (σ + t * I)‖ ≤
      (K + 1) * M * rexp 1 * X * Real.log X / ε * (‖(σ : ℂ) + t * I‖ ^ 2)⁻¹ := by
    intro t
    have hz := hK σ t hσ1
    rw [show (σ - 1)⁻¹ = Real.log X by simp [hσ]] at hz
    have hm := hM σ (by linarith) (σ + t * I) (by simp) (by simp; linarith) ε hε hε1
    have hx : ‖(X : ℂ) ^ ((σ : ℂ) + t * I)‖ = rexp 1 * X := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0, show ((σ : ℂ) + t * I).re = σ by simp, hσ,
        Real.rpow_one_add' hX0.le (by positivity), Real.rpow_inv_log hX0 (ne_of_gt (by linarith)), mul_comm]
    simp only [SmoothedChebyshevIntegrand, norm_mul, norm_div, norm_neg, hx] at hz ⊢
    calc _ ≤ ((K + 1) * Real.log X) * (M * (ε * ‖(σ : ℂ) + t * I‖ ^ 2)⁻¹) * (rexp 1 * X) := by
          gcongr
          nlinarith [mul_nonneg K0 (by linarith : (0:ℝ) ≤ Real.log X - 1)]
      _ = _ := by ring
  have hint := (SmoothedChebyshevPull1_aux_integrable hε hε1 hX hσ1 hσ2 suppSmoothingF
    SmoothingFnonneg mass_one ContDiffSmoothingF).restrict (s := Iic (-T))
  have hpk := ((poisson_kernel_integrable σ (by linarith : (0:ℝ) < σ).ne').const_mul
    ((K + 1) * M * rexp 1 * X * Real.log X / ε)).restrict (s := Iic (-T))
  have key : ‖∫ t in Iic (-T), SmoothedChebyshevIntegrand SmoothingF ε X (σ + t * I)‖ ≤
      (K + 1) * M * rexp 1 * X * Real.log X / ε * T⁻¹ :=
    (norm_integral_le_integral_norm _).trans <| (integral_mono hint.norm hpk hb).trans <| by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (integral_evaluation σ T hT) (by positivity)
  unfold I₁
  rw [show (1 + ((Real.log X)⁻¹ : ℝ) : ℂ) = (σ : ℂ) by simp [hσ], norm_mul, norm_mul, norm_I, one_mul]
  calc _ ≤ 1 * ((K + 1) * M * rexp 1 * X * Real.log X / ε * T⁻¹) := by
        gcongr
        simp only [one_div, norm_inv, norm_mul, Complex.norm_ofNat, norm_real, norm_eq_abs,
          abs_of_pos pi_pos, norm_I, mul_one]
        exact inv_le_one_of_one_le₀ (by nlinarith [pi_gt_three])
    _ = _ := by ring
lemma I9I1 {SmoothingF : ℝ → ℝ} {ε X T : ℝ} (Xpos : 0 < X) :
    I₉ SmoothingF ε X T = conj (I₁ SmoothingF ε X T) := by
  unfold I₉ I₁
  simp only [map_mul, map_div₀, conj_I, conj_ofReal, conj_ofNat, map_one]
  rw [neg_mul, mul_neg, ← neg_mul]
  congr
  · ring
  · rw [← integral_conj, ← integral_comp_neg_Ioi, integral_Ici_eq_integral_Ioi]
    apply setIntegral_congr_fun <| measurableSet_Ioi
    intro t ht
    simp only
    rw[← smoothedChebyshevIntegrand_conj Xpos]
    simp
def I9BoundGenProp (SmoothingF : ℝ → ℝ) : Prop := ∃ C > 0, ∀{ε : ℝ} (_ : 0 < ε)
    (_ : ε < 1)
    (X : ℝ) (_ : 3 < X)
    {T : ℝ} (_ : 3 < T),
    ‖I₉ SmoothingF ε X T‖ ≤ C * X * Real.log X / (ε * T)
theorem I9Bound
    {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2) (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1) :
    I9BoundGenProp SmoothingF := by
  obtain ⟨C, Cpos, bound⟩ := I1Bound suppSmoothingF ContDiffSmoothingF SmoothingFnonneg mass_one
  refine ⟨C, Cpos, ?_⟩
  intro ε εpos ε_lt_one X X_gt T T_gt
  specialize bound ε εpos ε_lt_one X X_gt T_gt
  rwa [I9I1 (by linarith), norm_conj]
lemma one_add_inv_log {X : ℝ} (X_ge : 3 ≤ X) : (1 + (Real.log X)⁻¹) < 2 := by
  rw[← one_add_one_eq_two]
  refine (add_lt_add_iff_left 1).mpr ?_
  refine inv_lt_one_of_one_lt₀ (logt_gt_one X_ge)
def I2BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 < C),
    ∀(X : ℝ) (_ : 3 < X) {ε : ℝ} (_ : 0 < ε)
    (_ : ε < 1) {T : ℝ} (_ : 3 < T),
    let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
    ‖I₂ SmoothingF ε T X σ₁‖ ≤ C * X / (ε * T)
lemma I2GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {n₁ n₂ : ℝ} (n₁_pos : 0 < n₁) (n₂_pos : 0 < n₂) {A C₂ : ℝ} (has_bound : LogDerivZetaHasBound n₁ n₂ A C₂) (C₂pos : 0 < C₂) (A_in : A ∈ Ioc 0 (1 / 2)) :
    I2BoundGenProp n₁ SmoothingF A := by
  obtain ⟨C₁, C₁pos, Mbd⟩ := MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF
  obtain ⟨C₃, C₃_gt, hC₃⟩ := IBound_aux1 3 (by norm_num) n₂_pos
  refine ⟨C₁ * C₂ * C₃ * rexp 1, by positivity, fun X hX ε hε hε1 T hT ↦ ?_⟩
  dsimp only
  have hX0 : 0 < X := by linarith
  have hT0 : 0 < T := by linarith
  have hl : 1 < Real.log X := logt_gt_one hX.le
  have hL : 1 < Real.log T ^ n₁ := Real.one_lt_rpow (logt_gt_one hT.le) n₁_pos
  have ha : A / Real.log T ^ n₁ < 1 / 2 := (div_lt_iff₀ (by linarith)).2 (by nlinarith [A_in.2])
  have ha0 : 0 < A / Real.log T ^ n₁ := div_pos A_in.1 (by linarith)
  have hi : (Real.log X)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl
  have hi0 : 0 < (Real.log X)⁻¹ := inv_pos.2 (by linarith)
  have hb : ∀ σ ∈ uIoc (1 - A / Real.log T ^ n₁) (1 + (Real.log X)⁻¹),
      ‖SmoothedChebyshevIntegrand SmoothingF ε X (σ - T * I)‖ ≤
      C₁ * C₂ * C₃ * rexp 1 * X / (ε * T) := by
    intro σ hσ
    rw [uIoc_of_le (by linarith)] at hσ
    have hz := has_bound σ (-T) (by rw [abs_neg, abs_of_pos hT0]; exact hT)
      (by rw [mem_Ici, abs_neg, abs_of_pos hT0]; linarith [hσ.1])
    rw [abs_neg, abs_of_pos hT0, show (σ : ℂ) + ((-T : ℝ) : ℂ) * I = σ - T * I by push_cast; ring] at hz
    replace hz := hz.trans (mul_le_mul_of_nonneg_left (hC₃ T hT.le) C₂pos.le)
    have hm := Mbd (1 - A / Real.log T ^ n₁) (by linarith) (σ - T * I) (by simp; linarith [hσ.1])
      (by simp; linarith [hσ.2]) ε hε hε1
    have hs : T ^ 2 ≤ ‖(σ : ℂ) - T * I‖ ^ 2 := by
      rw [Complex.sq_norm, show (σ : ℂ) - T * I = σ + (-T : ℝ) * I by push_cast; ring,
        Complex.normSq_add_mul_I]; nlinarith
    have hx : ‖(X : ℂ) ^ ((σ : ℂ) - T * I)‖ ≤ rexp 1 * X := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]
      calc _ ≤ X ^ (1 + (Real.log X)⁻¹) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp; linarith [hσ.2])
        _ = _ := by rw [Real.rpow_one_add' hX0.le (by positivity),
            Real.rpow_inv_log hX0 (ne_of_gt (by linarith)), mul_comm]
    simp only [SmoothedChebyshevIntegrand, norm_mul, norm_div, norm_neg] at hz ⊢
    calc _ ≤ C₂ * (C₃ * T) * (C₁ * (ε * T ^ 2)⁻¹) * (rexp 1 * X) := by
          gcongr
          exact hm.trans (by gcongr)
      _ = _ := by field_simp
  have h6 : ‖1 / (2 * π * I)‖ * |1 + (Real.log X)⁻¹ - (1 - A / Real.log T ^ n₁)| ≤ 1 := by
    simp only [one_div, norm_inv, norm_mul, Complex.norm_ofNat, norm_real, norm_eq_abs,
      abs_of_pos pi_pos, norm_I, mul_one]
    rw [abs_of_pos (by linarith), inv_mul_le_iff₀ (by positivity)]
    linarith [pi_gt_three]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  unfold I₂
  rw [norm_mul]
  calc _ ≤ ‖1 / (2 * π * I)‖ * (C₁ * C₂ * C₃ * rexp 1 * X / (ε * T) *
          |1 + (Real.log X)⁻¹ - (1 - A / Real.log T ^ n₁)|) := by gcongr
    _ = ‖1 / (2 * π * I)‖ * |1 + (Real.log X)⁻¹ - (1 - A / Real.log T ^ n₁)| *
          (C₁ * C₂ * C₃ * rexp 1 * X / (ε * T)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h6
lemma I8I2 {SmoothingF : ℝ → ℝ}
    {X ε T σ₁ : ℝ} (T_gt : 3 < T) :
    I₈ SmoothingF ε X T σ₁ = -conj (I₂ SmoothingF ε X T σ₁) := by
  unfold I₂ I₈
  rw[map_mul, ← neg_mul]
  congr
  · simp[conj_ofNat]
  · rw[← intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro σ hσ
    simp only []
    rw[← smoothedChebyshevIntegrand_conj]
    · simp only [map_sub, conj_ofReal, map_mul, conj_I, mul_neg, sub_neg_eq_add]
    · exact lt_trans (by norm_num) T_gt
def I8BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 < C),
    ∀(X : ℝ) (_ : 3 < X) {ε : ℝ} (_: 0 < ε)
    (_ : ε < 1)
    {T : ℝ} (_ : 3 < T),
    let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
    ‖I₈ SmoothingF ε T X σ₁‖ ≤ C * X / (ε * T)
lemma I8GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {n₁ n₂ : ℝ} (n₁_pos : 0 < n₁) (n₂_pos : 0 < n₂) {A C₂ : ℝ} (has_bound : LogDerivZetaHasBound n₁ n₂ A C₂) (C₂_pos : 0 < C₂) (A_in : A ∈ Ioc 0 (1 / 2)) :
    I8BoundGenProp n₁ SmoothingF A := by
  obtain ⟨C, hC, i2Bound⟩ := I2GenBound suppSmoothingF ContDiffSmoothingF n₁_pos n₂_pos has_bound C₂_pos A_in
  use C, hC
  intro X hX ε hε0 hε1 T hT σ₁
  let i2Bound := i2Bound X hX hε0 hε1 hT
  rw[I8I2 hX, norm_neg, norm_conj]
  exact i2Bound
lemma Real.log_le_const_mul_rpow {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Real.log x ≤ c * x ^ (1 / c) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / c)); rw [Real.log_rpow hx] at h
  have h' := mul_le_mul_of_nonneg_left h hc.le; field_simp at h'
  nlinarith [Real.rpow_pos_of_pos hx (1 / c)]
lemma log_pow_over_xsq_integral_bounded :
  ∀ n : ℝ, (n_pos : 0 < n) →
    ∃ C : ℝ, 0 < C ∧ ∀ T > 3, ∫ x in Ioo 3 T, (Real.log x) ^ n / x ^ 2 < C := by
  intro n n_pos
  set c : ℝ := 2 * n with cDef
  have cpos : 0 < c := by linarith
  set g : ℝ → ℝ := fun x => c ^ n * x ^ (-(3 / 2) : ℝ) with gDef
  have g_nonneg : ∀ x ∈ Ioi (3 : ℝ), 0 ≤ g x := by
    intro x hx; simp only [mem_Ioi] at hx
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  have gInt_nonneg : 0 ≤ ∫ x in Ioi (3 : ℝ), g x := setIntegral_nonneg measurableSet_Ioi g_nonneg
  have g_integrable : IntegrableOn g (Ioi 3) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)) _
  have g_mono : ∀ x ∈ Ioi (3 : ℝ), Real.log x ^ n / x ^ 2 ≤ g x := by
    intro x hx; simp only [mem_Ioi] at hx
    have xpos : 0 < x := by linarith
    have logxPos : 0 < Real.log x := by
      rw [Real.log_pos_iff xpos.le]
      linarith
    have logBnd := Real.rpow_le_rpow logxPos.le (Real.log_le_const_mul_rpow cpos xpos) n_pos.le
    rw [Real.mul_rpow cpos.le (Real.rpow_nonneg xpos.le _), ← Real.rpow_mul xpos.le, cDef] at logBnd
    field_simp at logBnd
    have : - ((3 : ℝ) / 2) = (1 / 2) - 2 := by norm_num
    simp only [cDef, gDef, this, Real.rpow_sub xpos, ← mul_div_assoc, rpow_ofNat]
    exact (div_le_div_iff_of_pos_right (sq_pos_iff.mpr (ne_of_gt xpos))).mpr logBnd
  refine ⟨1 + (∫ x in Ioi (3 : ℝ), g x), by linarith, fun T _ => ?_⟩
  calc
    _ ≤ ∫ (x : ℝ) in Ioo 3 T, g x := by
      refine setIntegral_mono_on (IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc
        (ContinuousOn.div (ContinuousOn.rpow_const (ContinuousOn.log (continuousOn_id' _)
        (fun x hx ↦ ?_)) ?_) (ContinuousOn.fun_pow (continuousOn_id' _) _)
        (fun x hx ↦ pow_ne_zero _ ?_))) Ioo_subset_Icc_self)
        (IntegrableOn.mono_set g_integrable Ioo_subset_Ioi_self) measurableSet_Ioo
        (fun x hx ↦ g_mono x hx.1)
      · linarith [hx.1]
      · simp only [mem_Icc, ne_eq, log_eq_zero, not_or, n_pos.le, or_true, implies_true]
      · linarith [hx.1]
    _ ≤ ∫ (x : ℝ) in Ioi 3, g x := by
      refine setIntegral_mono_set g_integrable ?_ (LE.le.eventuallyLE Ioo_subset_Ioi_self)
      exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx ↦ g_nonneg x hx)
  linarith
def I3BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 < C),
    ∀ (X : ℝ) (_ : 3 < X)
      {ε : ℝ} (_ : 0 < ε) (_ : ε < 1)
      {T : ℝ} (_ : 3 < T),
      let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
      ‖I₃ SmoothingF ε T X σ₁‖ ≤ C * X * X ^ (- A / (Real.log T ^ n)) / ε
theorem I3GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {n₁ n₂ : ℝ} (n₁_pos : 0 < n₁) (n₂_pos : 0 < n₂) {A Cζ : ℝ} (hCζ : LogDerivZetaHasBound n₁ n₂ A Cζ) (Cζpos : 0 < Cζ) (hA : A ∈ Ioc 0 (1 / 2)) :
    I3BoundGenProp n₁ SmoothingF A := by
  obtain ⟨CM, CMpos, CMhyp⟩ := MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF
  obtain ⟨Cint, Cintpos, Cinthyp⟩ := log_pow_over_xsq_integral_bounded n₂ n₂_pos
  refine ⟨Cint * CM * Cζ, by positivity, fun X hX ε hε hε1 T hT ↦ ?_⟩
  dsimp only
  have hX0 : 0 < X := by linarith
  have hL : 1 < Real.log T ^ n₁ := Real.one_lt_rpow (logt_gt_one hT.le) n₁_pos
  have ha : A / Real.log T ^ n₁ < 1 / 2 := (div_lt_iff₀ (by linarith)).2 (by nlinarith [hA.2])
  have ha0 : 0 < A / Real.log T ^ n₁ := div_pos hA.1 (by linarith)
  have hne : ∀ x ∈ uIcc (-T) (-3), x ≠ 0 := fun x hx ↦ by
    rw [uIcc_of_le (by linarith)] at hx; exact (by linarith [hx.2] : x < 0).ne
  have cont : ContinuousOn (fun t : ℝ ↦ Real.log |t| ^ n₂ / t ^ 2) (uIcc (-T) (-3)) :=
    ((continuous_abs.continuousOn.log fun x hx ↦ abs_ne_zero.2 (hne x hx)).rpow_const
      fun _ _ ↦ Or.inr n₂_pos.le).div (continuousOn_pow 2) fun x hx ↦ pow_ne_zero 2 (hne x hx)
  have hint : ∫ t in (-T)..(-3), Real.log |t| ^ n₂ / t ^ 2 ≤ Cint := by
    rw [← intervalIntegral.integral_comp_neg]
    simp only [abs_neg, log_abs, even_two, Even.neg_pow]
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    exact (Cinthyp T hT).le
  have hb : ∀ᵐ t, t ∈ Ioc (-T) (-3) → ‖SmoothedChebyshevIntegrand SmoothingF ε X
      ((1 - A / Real.log T ^ n₁ : ℝ) + t * I)‖ ≤
      Cζ * CM * X ^ (1 - A / Real.log T ^ n₁) / ε * (Real.log |t| ^ n₂ / t ^ 2) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (-3 : ℝ))] with t h3 ht
    have ht0 : t < 0 := by linarith [ht.2]
    have h3t : 3 < |t| := by rw [abs_of_neg ht0]; linarith [lt_of_le_of_ne ht.2 h3]
    have hlt : 0 < Real.log |t| := by linarith [logt_gt_one h3t.le]
    have hz := hCζ (1 - A / Real.log T ^ n₁) t h3t (sub_le_sub_left (div_le_div_of_nonneg_left hA.1.le
      (Real.rpow_pos_of_pos hlt _) (Real.rpow_le_rpow hlt.le (Real.log_le_log (by linarith)
      (by rw [abs_of_neg ht0]; linarith [ht.1])) n₁_pos.le)) 1)
    have hm := CMhyp (1 - A / Real.log T ^ n₁) (by linarith) ((1 - A / Real.log T ^ n₁ : ℝ) + t * I)
      (by simp) (by simp; linarith) ε hε hε1
    have hs : t ^ 2 ≤ ‖((1 - A / Real.log T ^ n₁ : ℝ) : ℂ) + t * I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]; nlinarith
    have hx : ‖(X : ℂ) ^ (((1 - A / Real.log T ^ n₁ : ℝ) : ℂ) + t * I)‖ =
        X ^ (1 - A / Real.log T ^ n₁) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]; simp
    have ht2 : t ≠ 0 := ht0.ne
    simp only [SmoothedChebyshevIntegrand, norm_mul, norm_div, norm_neg, hx] at hz ⊢
    calc _ ≤ Cζ * Real.log |t| ^ n₂ * (CM * (ε * t ^ 2)⁻¹) * X ^ (1 - A / Real.log T ^ n₁) := by
          gcongr
          exact hm.trans (by gcongr)
      _ = _ := by ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le (by linarith) hb
    (cont.intervalIntegrable.const_mul (Cζ * CM * X ^ (1 - A / Real.log T ^ n₁) / ε))
  rw [intervalIntegral.integral_const_mul] at hi
  unfold I₃
  rw [norm_mul, norm_mul, norm_I, one_mul]
  calc _ ≤ 1 * (Cζ * CM * X ^ (1 - A / Real.log T ^ n₁) / ε * Cint) := by
        gcongr
        · simp only [one_div, norm_inv, norm_mul, Complex.norm_ofNat, norm_real, norm_eq_abs,
            abs_of_pos pi_pos, norm_I, mul_one]
          exact inv_le_one_of_one_le₀ (by nlinarith [pi_gt_three])
        · exact hi.trans (mul_le_mul_of_nonneg_left hint (by positivity))
    _ = _ := by
        rw [show (1 : ℝ) - A / Real.log T ^ n₁ = 1 + -A / Real.log T ^ n₁ by ring, Real.rpow_add hX0,
          Real.rpow_one]
        ring
lemma I7I3 {SmoothingF : ℝ → ℝ} {ε X T σ₁ : ℝ} (Xpos : 0 < X) :
    I₇ SmoothingF ε T X σ₁ = conj (I₃ SmoothingF ε T X σ₁) := by
  unfold I₃ I₇
  simp only [map_mul, map_div₀, conj_I, conj_ofReal, conj_ofNat, map_one]
  rw [neg_mul, mul_neg, ← neg_mul]
  congr
  · ring
  · rw [← intervalIntegral_conj, ← intervalIntegral.integral_comp_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only
    rw [← smoothedChebyshevIntegrand_conj Xpos]
    simp
def I7BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 < C),
    ∀ (X : ℝ) (_ : 3 < X)
      {ε : ℝ} (_ : 0 < ε) (_ : ε < 1)
      {T : ℝ} (_ : 3 < T),
      let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
      ‖I₇ SmoothingF ε T X σ₁‖ ≤ C * X * X ^ (- A / (Real.log T ^ n)) / ε
theorem I7GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {n₁ n₂ : ℝ} (n₁_pos : 0 < n₁) (n₂_pos : 0 < n₂) {A Cζ : ℝ} (hCζ : LogDerivZetaHasBound n₁ n₂ A Cζ) (Cζpos : 0 < Cζ) (hA : A ∈ Ioc 0 (1 / 2)) :
    I7BoundGenProp n₁ SmoothingF A := by
  obtain ⟨C, Cpos, bound⟩ := I3GenBound suppSmoothingF ContDiffSmoothingF n₁_pos n₂_pos hCζ Cζpos hA
  refine ⟨C, Cpos, fun X X_gt ε εpos ε_lt_one T T_gt ↦ ?_⟩
  specialize bound X X_gt εpos ε_lt_one T_gt
  intro σ₁
  rwa [I7I3 (by linarith), norm_conj]
def I4BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A σ₂ : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 ≤ C) (Tlb : ℝ) (_ : 3 < Tlb),
    ∀ (X : ℝ) (_ : 3 < X)
    {ε : ℝ} (_ : 0 < ε) (_ : ε < 1)
    {T : ℝ} (_ : Tlb < T),
    let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
    ‖I₄ SmoothingF ε X σ₁ σ₂‖ ≤ C * X * X ^ (- A / (Real.log T ^ n)) / ε
lemma I4GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {σ₂ : ℝ} (h_logDeriv_holo : LogDerivZetaIsHoloSmall σ₂) (hσ₂ : σ₂ ∈ Ioo 0 1)
    {n : ℝ} (n_pos : n > 0) {A : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) :
    I4BoundGenProp n SmoothingF A σ₂ := by
  obtain ⟨σ₂0, σ₂1⟩ := hσ₂
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc σ₂ 1)
    (f := fun σ : ℝ ↦ deriv riemannZeta (σ - 3 * I) / riemannZeta (σ - 3 * I)) <|
    h_logDeriv_holo.continuousOn.comp (by fun_prop) fun σ hσ ↦ ⟨⟨by
      simpa [uIcc_of_le (σ₂1.le.trans one_le_two)] using ⟨hσ.1, by linarith [hσ.2]⟩, by simp⟩,
      fun h ↦ by simpa using congr_arg im h⟩
  obtain ⟨D, Dpos, hD⟩ := MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF
  refine ⟨|K| * D, by positivity, max 4 (rexp ((A / (1 - σ₂)) ^ n⁻¹)), by norm_num, ?_⟩
  intro X hX ε hε hε1 T hT
  dsimp only
  have hX0 : 0 < X := by linarith
  have hT0 : 0 < T := by linarith [(le_max_left _ _).trans_lt hT]
  have hL : 0 < Real.log T ^ n := Real.rpow_pos_of_pos (Real.log_pos (by linarith [(le_max_left _ _).trans_lt hT])) n
  have h0 : 0 ≤ A / (1 - σ₂) := div_nonneg hA.1.le (by linarith)
  have h1 : (A / (1 - σ₂)) ^ n⁻¹ < Real.log T :=
    (Real.lt_log_iff_exp_lt hT0).2 ((le_max_right _ _).trans_lt hT)
  have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg h0 _) h1 n_pos
  rw [Real.rpow_inv_rpow h0 n_pos.ne', div_lt_iff₀ (by linarith)] at h2
  have ha0 : 0 < A / Real.log T ^ n := div_pos hA.1 hL
  have ha1 : A / Real.log T ^ n ≤ 1 - σ₂ := (div_le_iff₀ hL).2 (by linarith)
  rw [neg_div]
  generalize A / Real.log T ^ n = a at ha0 ha1 ⊢
  have hb : ∀ σ ∈ uIoc σ₂ (1 - a), ‖SmoothedChebyshevIntegrand SmoothingF ε X (σ - 3 * I)‖ ≤
      |K| * D * X * X ^ (-a) / ε := by
    intro σ hσ
    rw [uIoc_of_le (by linarith)] at hσ
    have hs : 1 ≤ ‖(σ : ℂ) - 3 * I‖ ^ 2 := by
      have := Complex.abs_im_le_norm ((σ : ℂ) - 3 * I)
      simp only [sub_im, ofReal_im, mul_im, re_ofNat, I_im, mul_one, im_ofNat, I_re, mul_zero,
        add_zero, zero_sub, abs_neg] at this
      nlinarith [abs_of_pos (by norm_num : (0:ℝ) < 3)]
    have hm := hD σ₂ σ₂0 (σ - 3 * I) (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2]) ε hε hε1
    have hx : ‖(X : ℂ) ^ ((σ : ℂ) - 3 * I)‖ ≤ X * X ^ (-a) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0, ← Real.rpow_one_add' hX0.le (ne_of_gt (by linarith))]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp; linarith [hσ.2])
    have hk := (hK σ ⟨hσ.1.le, by linarith [hσ.2]⟩).trans (le_abs_self K)
    simp only [SmoothedChebyshevIntegrand, norm_mul, norm_div, norm_neg] at hk ⊢
    calc _ ≤ |K| * (D * (ε * 1)⁻¹) * (X * X ^ (-a)) := by
          gcongr
          exact hm.trans (by gcongr)
      _ = _ := by field_simp
  unfold I₄
  rw [norm_mul]
  calc _ ≤ 1 * (|K| * D * X * X ^ (-a) / ε * |1 - a - σ₂|) := by
        gcongr
        · simp only [one_div, norm_inv, norm_mul, Complex.norm_ofNat, norm_real, norm_eq_abs,
            abs_of_pos pi_pos, norm_I, mul_one]
          exact inv_le_one_of_one_le₀ (by nlinarith [pi_gt_three])
        · exact intervalIntegral.norm_integral_le_of_norm_le_const hb
    _ ≤ _ := by
        rw [one_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - a - σ₂)]
        exact mul_le_of_le_one_right (by positivity) (by linarith)
lemma I6I4 {SmoothingF : ℝ → ℝ} {ε X σ₁ σ₂ : ℝ} (Xpos : 0 < X) :
    I₆ SmoothingF ε X σ₁ σ₂ = -conj (I₄ SmoothingF ε X σ₁ σ₂) := by
  unfold I₆ I₄
  simp only [map_mul, map_div₀, conj_ofReal, conj_I, map_one, conj_ofNat]
  rw [← neg_mul]
  congr
  · ring
  · rw [← intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro σ hσ
    simp only
    rw[← smoothedChebyshevIntegrand_conj Xpos]
    simp [conj_ofNat]
def I6BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A σ₂ : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 ≤ C) (Tlb : ℝ) (_ : 3 < Tlb),
    ∀ (X : ℝ) (_ : 3 < X)
    {ε : ℝ} (_ : 0 < ε) (_ : ε < 1)
    {T : ℝ} (_ : Tlb < T),
    let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
    ‖I₆ SmoothingF ε X σ₁ σ₂‖ ≤ C * X * X ^ (- A / (Real.log T ^ n)) / ε
lemma I6GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {σ₂ : ℝ} (h_logDeriv_holo : LogDerivZetaIsHoloSmall σ₂) (hσ₂ : σ₂ ∈ Ioo 0 1)
    {n : ℝ} (n_pos : 0 < n) {A : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) :
    I6BoundGenProp n SmoothingF A σ₂ := by
  obtain ⟨C, Cpos, Tlb, Tlb_gt, bound⟩ := I4GenBound suppSmoothingF ContDiffSmoothingF h_logDeriv_holo hσ₂ n_pos hA
  refine ⟨C, Cpos, Tlb, Tlb_gt, fun X X_gt ε εpos ε_lt_one T T_gt ↦ ?_⟩
  specialize bound X X_gt εpos ε_lt_one T_gt
  intro σ₁
  rwa [I6I4 (by linarith), norm_neg, norm_conj]
def I5BoundGenProp (SmoothingF : ℝ → ℝ) (σ₂ : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 < C),
    ∀ (X : ℝ) (_ : 3 < X) {ε : ℝ} (_ : 0 < ε) (_ : ε < 1),
    ‖I₅ SmoothingF ε X σ₂‖ ≤ C * X ^ σ₂ / ε
lemma I5Bound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {σ₂ : ℝ} (h_logDeriv_holo : LogDerivZetaIsHoloSmall σ₂) (hσ₂ : σ₂ ∈ Ioo 0 1) :
    I5BoundGenProp SmoothingF σ₂ := by
  obtain ⟨σ₂0, σ₂1⟩ := hσ₂
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-3 : ℝ) 3)
    (f := fun t : ℝ ↦ deriv riemannZeta (σ₂ + t * I) / riemannZeta (σ₂ + t * I)) <|
    h_logDeriv_holo.continuousOn.comp (by fun_prop) fun t ht ↦ ⟨⟨by simp, by
      rw [uIcc_of_le (by norm_num)]; simpa using ht⟩, fun h ↦ by simp [Complex.ext_iff] at h; linarith [h.1]⟩
  obtain ⟨D, Dpos, hD⟩ := MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF
  refine ⟨(|K| + 1) * D / σ₂ ^ 2, by positivity, fun X hX ε hε hε1 ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  have hb : ∀ t ∈ uIoc (-3 : ℝ) 3, ‖SmoothedChebyshevIntegrand SmoothingF ε X (σ₂ + t * I)‖ ≤
      (|K| + 1) * D / σ₂ ^ 2 * X ^ σ₂ / ε := by
    intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    have hs : σ₂ ^ 2 ≤ ‖(σ₂ : ℂ) + t * I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]; nlinarith [sq_nonneg t]
    have hm := hD σ₂ σ₂0 (σ₂ + t * I) (by simp) (by simp; linarith) ε hε hε1
    have hx : ‖(X : ℂ) ^ ((σ₂ : ℂ) + t * I)‖ ≤ X ^ σ₂ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]; simp
    have hk := (hK t ⟨ht.1.le, ht.2⟩).trans ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
    simp only [SmoothedChebyshevIntegrand, norm_mul, norm_div, norm_neg] at hk ⊢
    calc _ ≤ (|K| + 1) * (D * (ε * σ₂ ^ 2)⁻¹) * X ^ σ₂ := by
          gcongr
          exact hm.trans (by gcongr)
      _ = _ := by ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [show |(3 : ℝ) - -3| = 6 by norm_num] at hi
  have h6 : ‖1 / (2 * π * I)‖ * 6 ≤ 1 := by
    simp only [one_div, norm_inv, norm_mul, Complex.norm_ofNat, norm_real, norm_eq_abs,
      abs_of_pos pi_pos, norm_I, mul_one]
    rw [inv_mul_le_iff₀ (by positivity)]; linarith [pi_gt_three]
  unfold I₅
  rw [norm_mul, norm_mul, norm_I, one_mul]
  calc _ ≤ ‖1 / (2 * π * I)‖ * ((|K| + 1) * D / σ₂ ^ 2 * X ^ σ₂ / ε * 6) := by gcongr
    _ = ‖1 / (2 * π * I)‖ * 6 * ((|K| + 1) * D / σ₂ ^ 2 * X ^ σ₂ / ε) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h6
def LogDerivZetaBoundedAndHoloGenProp (n₁ n₂ : ℝ) : Prop := ∃ A C : ℝ, 0 < C ∧ A ∈ Ioc 0 (1 / 2) ∧ LogDerivZetaHasBound n₁ n₂ A C
    ∧ ∀ (T : ℝ) (_ : 3 ≤ T),
    HolomorphicOn (fun (s : ℂ) ↦ deriv riemannZeta s / (riemannZeta s))
    (( (Icc ((1 : ℝ) - A / Real.log T ^ n₁) 2)  ×ℂ (Icc (-T) T) ) \ {1})
lemma LogDerivZetaBoundedAndHoloGen {n₁ n₂ : ℝ}
  (LogDerivZetaBndUnif : LogDerivZetaBndUnifGenProp n₁ n₂)
  (LogDerivZetaHolcLargeT : LogDerivZetaHolcLargeTGenProp n₁) :
  LogDerivZetaBoundedAndHoloGenProp n₁ n₂ := by
  obtain ⟨A₁, A₁_in, C, C_pos, zeta_bnd⟩ := LogDerivZetaBndUnif
  obtain ⟨A₂, A₂_in, holo⟩ := LogDerivZetaHolcLargeT
  refine ⟨min A₁ A₂, C, C_pos, ?_, ?_, ?_⟩
  · exact ⟨lt_min A₁_in.1 A₂_in.1, le_trans (min_le_left _ _) A₁_in.2⟩
  · intro σ T hT hσ
    apply zeta_bnd _ _ hT
    apply mem_Ici.mpr (le_trans _ hσ)
    gcongr
    · bound
    · apply min_le_left
  · intro T hT
    apply (holo _ hT).mono
    intro s hs
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_reProdIm] at hs ⊢
    refine ⟨?_, hs.2⟩
    refine ⟨?_, hs.1.2⟩
    refine ⟨?_, hs.1.1.2⟩
    apply le_trans _ hs.1.1.1
    gcongr
    · bound
    · apply min_le_right
lemma LogDerivZetaBoundedAndHolo99 : LogDerivZetaBoundedAndHoloGenProp 9 9 := by
  exact LogDerivZetaBoundedAndHoloGen LogDerivZetaBndUnif99 LogDerivZetaHolcLargeT9
lemma MellinOfSmooth1cExplicit {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧
    ∀ ε ∈ Ioo 0 ε₀, ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 - 1‖ ≤ c * ε := by
  have := MellinOfSmooth1c diffν suppν mass_one
  rw [Asymptotics.isBigO_iff'] at this
  rcases this with ⟨c, cpos, hc⟩
  unfold Filter.Eventually at hc
  rw [mem_nhdsGT_iff_exists_Ioo_subset] at hc
  rcases hc with ⟨ε₀, ε₀pos, h⟩
  refine ⟨ε₀, c, ε₀pos, cpos, fun ε hε ↦ ?_⟩
  specialize h hε
  rw [mem_ofPred_eq, id_eq, norm_of_nonneg hε.1.le] at h
  exact h
open Filter Topology
lemma x_ε_to_inf (c : ℝ) {B : ℝ} (B_le : B < 1) : Tendsto
    (fun x ↦ x * Real.exp (-c * (Real.log x) ^ B)) atTop atTop := by
  have coeff_to_zero {B : ℝ} (B_le : B < 1) :
      Tendsto (fun x ↦ Real.log x ^ (B - 1)) atTop (𝓝 0) := by
    have B_minus_1_neg : B - 1 < 0 := by linarith
    rw [← Real.zero_rpow (ne_of_lt B_minus_1_neg),
      zero_rpow (ne_of_lt B_minus_1_neg)]
    have one_minus_B_pos : 0 < 1 - B := by linarith
    rw [show B - 1 = -(1 - B) by ring]
    have : ∀ᶠ (x : ℝ) in atTop, Real.log x ^ (-(1 - B)) = (Real.log x ^ ((1 - B)))⁻¹ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      apply Real.rpow_neg
      exact Real.log_nonneg hx
    rw [tendsto_congr' this]
    apply tendsto_inv_atTop_zero.comp
    apply (tendsto_rpow_atTop one_minus_B_pos).comp
    exact tendsto_log_atTop
  have log_sub_log_pow_inf (c : ℝ) {B : ℝ} (B_le : B < 1) :
      Tendsto (fun (x : ℝ) ↦ Real.log x - c * Real.log x ^ B) atTop atTop := by
    have factor_form : ∀ x > 1, Real.log x - c * Real.log x ^ B =
        Real.log x * (1 - c * Real.log x ^ (B - 1)) := by
      intro x hx
      ring_nf
      congr! 1
      rw [mul_assoc, mul_comm (Real.log x), mul_assoc]
      congr! 1
      have log_pos : 0 < Real.log x := Real.log_pos hx
      rw [(by simp : Real.log x ^ (-1 + B) * Real.log x =
        Real.log x ^ (-1 + B) * (Real.log x) ^ (1 : ℝ))]
      rw [← Real.rpow_add log_pos]
      ring_nf
    have coeff_to_one : Tendsto (fun x ↦ 1 - c * Real.log x ^ (B - 1)) atTop (𝓝 1) := by
      specialize coeff_to_zero B_le
      apply Tendsto.const_mul c at coeff_to_zero
      convert (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℝ))).sub coeff_to_zero
      ring
    have eventually_factored : ∀ᶠ x in atTop, Real.log x - c * Real.log x ^ B =
    Real.log x * (1 - c * Real.log x ^ (B - 1)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact factor_form x hx
    rw [tendsto_congr' eventually_factored]
    apply Tendsto.atTop_mul_pos (by norm_num : (0 : ℝ) < 1) tendsto_log_atTop  coeff_to_one
  have x_εx_eq (c B : ℝ) : ∀ᶠ (x : ℝ) in atTop, x * rexp (-c * Real.log x ^ B) =
        rexp (Real.log x - c * Real.log x ^ B) := by
    filter_upwards [eventually_gt_atTop 0] with x hx_pos
    conv =>
      enter [1, 1]
      rw [(Real.exp_log hx_pos).symm]
    rw [← Real.exp_add]
    ring_nf
  rw [tendsto_congr' (x_εx_eq c B)]
  exact tendsto_exp_atTop.comp (log_sub_log_pow_inf c B_le)
lemma GenStrengthPNT {n₁ n₂ : ℝ}
  (LogDerivZetaBoundedAndHolo : LogDerivZetaBoundedAndHoloGenProp n₁ n₂)
  (n₁_pos : 0 < n₁) (n₂_pos : 0 < n₂) : ∃ c > 0,
  (ψ - id) =O[atTop]
    fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / (1 + n₁))) := by
  have ⟨ν, ContDiffν, ν_nonneg', ν_supp, ν_massOne'⟩ := SmoothExistence
  have ContDiff1ν : ContDiff ℝ 1 ν := by exact ContDiffν.of_le (by simp)
  have ν_nonneg : ∀ x > 0, 0 ≤ ν x := fun x _ ↦ ν_nonneg' x
  have ν_massOne : ∫ x in Ioi 0, ν x / x = 1 := by rwa [← integral_Ici_eq_integral_Ioi]
  obtain ⟨A, C_bnd, C_bnd_pos, A_in_Ioc, zeta_bnd, holo1⟩ := LogDerivZetaBoundedAndHolo
  obtain ⟨σ₂, σ₂InIoo, holo2⟩ := LogDerivZetaHolcSmallT'
  obtain ⟨c_close, c_close_pos, h_close⟩ := SmoothedChebyshevClose ContDiff1ν ν_supp ν_nonneg ν_massOne
  obtain ⟨ε_main, C_main, ε_main_pos, C_main_pos, h_main⟩  := MellinOfSmooth1cExplicit ContDiff1ν ν_supp ν_massOne
  obtain ⟨c₁, c₁pos, hc₁⟩ := I1Bound ν_supp ContDiff1ν ν_nonneg ν_massOne
  obtain ⟨c₂, c₂pos, hc₂⟩ := I2GenBound ν_supp ContDiff1ν n₁_pos n₂_pos zeta_bnd C_bnd_pos A_in_Ioc
  obtain ⟨c₃, c₃pos, hc₃⟩ := I3GenBound ν_supp ContDiff1ν n₁_pos n₂_pos zeta_bnd C_bnd_pos A_in_Ioc
  obtain ⟨c₅, c₅pos, hc₅⟩ := I5Bound ν_supp ContDiff1ν holo2  σ₂InIoo
  obtain ⟨c₇, c₇pos, hc₇⟩ := I7GenBound ν_supp ContDiff1ν n₁_pos n₂_pos zeta_bnd C_bnd_pos A_in_Ioc
  obtain ⟨c₈, c₈pos, hc₈⟩ := I8GenBound ν_supp ContDiff1ν n₁_pos n₂_pos zeta_bnd C_bnd_pos A_in_Ioc
  obtain ⟨c₉, c₉pos, hc₉⟩ := I9Bound ν_supp ContDiff1ν ν_nonneg ν_massOne
  obtain ⟨c₄, c₄pos, Tlb₄, Tlb₄bnd, hc₄⟩ := I4GenBound ν_supp ContDiff1ν holo2 σ₂InIoo n₁_pos A_in_Ioc
  obtain ⟨c₆, c₆pos, Tlb₆, Tlb₆bnd, hc₆⟩ := I6GenBound ν_supp ContDiff1ν holo2 σ₂InIoo n₁_pos A_in_Ioc
  let C' := c_close + C_main
  let C'' := c₁ + c₂ + c₈ + c₉
  let C''' := c₃ + c₄ + c₆ + c₇
  have hA0 := A_in_Ioc.1
  let c : ℝ := A ^ ((1 : ℝ) / (1 + n₁)) / 4
  have cpos : 0 < c := by simp only [c]; positivity
  refine ⟨c, cpos, ?_⟩
  rw [Asymptotics.isBigO_iff]
  let C : ℝ := C' + C'' + C''' + c₅
  refine ⟨C, ?_⟩
  let c_εx : ℝ := A ^ ((1 : ℝ) / (1 + n₁)) / 2
  have c_εx_pos : 0 < c_εx := by simp only [c_εx]; positivity
  let c_Tx : ℝ := A ^ ((1 : ℝ) / (1 + n₁))
  have c_Tx_pos : 0 < c_Tx := by simp only [c_Tx]; positivity
  let εx := (fun x ↦ Real.exp (-c_εx * (Real.log x) ^ ((1 : ℝ) / (1 + n₁))))
  let Tx := (fun x ↦ Real.exp (c_Tx * (Real.log x) ^ ((1 : ℝ) / (1 + n₁))))
  have one_div_succ_n₁_pos : 0 < (1 : ℝ) / (1 + n₁) := by
    simp only [one_div, inv_pos]
    linarith
  have one_div_succ_n₁_lt_one : (1 : ℝ) / (1 + n₁) < 1 := by
    rw [one_div, inv_lt_one₀ (one_div_pos.mp one_div_succ_n₁_pos)]
    norm_num [n₁_pos]
  have Tx_to_inf : Tendsto Tx atTop atTop := by
    unfold Tx
    apply tendsto_exp_atTop.comp
    apply Tendsto.pos_mul_atTop c_Tx_pos tendsto_const_nhds
    exact (tendsto_rpow_atTop one_div_succ_n₁_pos).comp Real.tendsto_log_atTop
  have ex_to_zero : Tendsto εx atTop (𝓝 0) := by
    unfold εx
    apply Real.tendsto_exp_atBot.comp
    have this (x) : -c_εx * Real.log x ^ ((1 : ℝ) / (1 + n₁)) = -(c_εx * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
      ring
    simp_rw [this]
    rw [tendsto_neg_atBot_iff]
    apply Tendsto.const_mul_atTop c_εx_pos
    exact (tendsto_rpow_atTop one_div_succ_n₁_pos).comp tendsto_log_atTop
  have eventually_εx_lt_one : ∀ᶠ (x : ℝ) in atTop, εx x < 1 := by
    apply (tendsto_order.mp ex_to_zero).2
    norm_num
  have eventually_2_lt : ∀ᶠ (x : ℝ) in atTop, 2 < x * εx x := by
    have := x_ε_to_inf c_εx one_div_succ_n₁_lt_one
    exact this.eventually_gt_atTop 2
  have eventually_T_gt_3 : ∀ᶠ (x : ℝ) in atTop, 3 < Tx x := by
    exact Tx_to_inf.eventually_gt_atTop 3
  have eventually_T_gt_Tlb₄ : ∀ᶠ (x : ℝ) in atTop, Tlb₄ < Tx x := by
    exact Tx_to_inf.eventually_gt_atTop _
  have eventually_T_gt_Tlb₆ : ∀ᶠ (x : ℝ) in atTop, Tlb₆ < Tx x := by
    exact Tx_to_inf.eventually_gt_atTop _
  have eventually_σ₂_lt_σ₁ : ∀ᶠ (x : ℝ) in atTop, σ₂ < 1 - A / (Real.log (Tx x)) ^ n₁ := by
    apply (tendsto_order.mp ?_).1
    · exact σ₂InIoo.2
    have := tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop n₁_pos).comp
      (tendsto_log_atTop.comp Tx_to_inf))
    have := Tendsto.const_mul (b := A) this
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub this using 2
    · simp only [comp_apply, div_eq_mul_inv]
    · simp
  have eventually_ε_lt_ε_main : ∀ᶠ (x : ℝ) in atTop, εx x < ε_main := by
    apply (tendsto_order.mp ex_to_zero).2
    assumption
  have event_logX_ge : ∀ᶠ (x : ℝ) in atTop, 1 ≤ Real.log x := by
    apply Real.tendsto_log_atTop.eventually_ge_atTop
  have event_1_aux_1 {const1 const2 : ℝ} (const1pos : 0 < const1) (const2pos : 0 < const2) :
    ∀ᶠ (x : ℝ) in atTop,
    rexp (-const1 * Real.log x ^ const2) * Real.log x ≤
    rexp 0 := by
      have := ((isLittleO_log_rpow_atTop const2pos).bound const1pos)
      have : ∀ᶠ (x : ℝ) in atTop, Real.log (Real.log x) ≤
          const1 * (Real.log x) ^ const2 := by
        have := tendsto_log_atTop.eventually this
        filter_upwards [this, eventually_gt_atTop 10] with x hx x_gt
        convert hx using 1
        · rw [Real.norm_of_nonneg]
          exact Real.log_nonneg (logt_gt_one (by linarith)).le
        · congr! 1
          rw [Real.norm_of_nonneg]
          apply Real.rpow_nonneg
          apply Real.log_nonneg
          linarith
      have loglogx :  ∀ᶠ (x : ℝ) in atTop,
          Real.log x = rexp (Real.log (Real.log x)) := by
        filter_upwards [eventually_gt_atTop 3] with x hx
        rw [Real.exp_log]
        apply Real.log_pos
        linarith
      filter_upwards [loglogx, this] with x loglogx hx
      conv =>
        enter [1, 2]
        rw [loglogx]
      rw [← Real.exp_add]
      apply Real.exp_monotone
      grw [hx]
      simp
  have event_1_aux {const1 const1' const2 : ℝ} (const1bnds : const1' < const1)
    (const2pos : 0 < const2) :
    ∀ᶠ (x : ℝ) in atTop,
    rexp (-const1 * Real.log x ^ const2) * Real.log x ≤
    rexp (-const1' * Real.log x ^ const2) := by
      have : 0 < const1 - const1' := by linarith
      filter_upwards [event_1_aux_1 this const2pos] with x hx
      have : rexp (-const1 * Real.log x ^ const2) * Real.log x
        = rexp (-(const1') * Real.log x ^ const2)
          * rexp (-(const1 - const1') * Real.log x ^ const2) * Real.log x := by
          congr! 1
          rw [← Real.exp_add]
          congr! 1
          ring
      rw [this,
        mul_assoc]
      grw [hx]
      simp
  have event_1 : ∀ᶠ (x : ℝ) in atTop, C' * (εx x) * x * Real.log x ≤
      C' * x * rexp (-c * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
    unfold c εx c_εx
    have const1bnd : (A ^ ((1 : ℝ) / (1 + n₁)) / 4) < (A ^ ((1 : ℝ) / (1 + n₁)) / 2) := by
        linarith
    have this (x) :
      C' * rexp (-(A ^ ((1 : ℝ) / (1 + n₁)) / 2) * Real.log x ^ ((1 : ℝ) / (1 + n₁))) * x * Real.log x =
      C' * x * (rexp (-(A ^ ((1 : ℝ) / (1 + n₁)) / 2) * Real.log x ^ ((1 : ℝ) / (1 + n₁))) * Real.log x) := by ring
    simp_rw [this]
    filter_upwards [event_1_aux const1bnd one_div_succ_n₁_pos, eventually_gt_atTop 3] with x x_bnd x_gt
    grw [x_bnd]
  have event_2 : ∀ᶠ (x : ℝ) in atTop, C'' * x * Real.log x / (εx x * Tx x) ≤
      C'' * x * rexp (-c * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
    unfold c εx c_εx Tx c_Tx
    set const2 : ℝ := 1 / (1 + n₁)
    have const2bnd : 0 < const2 := one_div_succ_n₁_pos
    set const1 := (A ^ const2 / 2)
    set const1' := (A ^ const2 / 4)
    have this (x) : -(-const1 * Real.log x ^ const2 + A ^ const2 * Real.log x ^ const2) =
      -(A ^ const2 - const1) * Real.log x ^ const2 := by ring
    simp_rw [← Real.exp_add, div_eq_mul_inv, ← Real.exp_neg, this]
    have const1bnd : const1' < (A ^ const2 - const1) := by
      unfold const1' const1
      linarith
    filter_upwards [event_1_aux const1bnd const2bnd, eventually_gt_atTop 3] with x x_bnd x_gt
    rw [mul_assoc]
    conv =>
      enter [1, 2]
      rw [mul_comm]
    grw [x_bnd]
  have event_3_aux {const1 const1' const2 : ℝ} (const2_eq : const2 = 1 / (1 + n₁))
    (const1_eq : const1 = (A ^ const2 / 2)) (const1'_eq : const1' = (A ^ const2 / 4)) :
    ∀ᶠ (x : ℝ) in atTop,
      x ^ (-A / Real.log (rexp (A ^ const2 * Real.log x ^ const2)) ^ (n₁ : ℝ)) *
      rexp (-(-const1 * Real.log x ^ const2)) ≤
      rexp (-const1' * Real.log x ^ const2) := by
    have : ∀ᶠ (x : ℝ) in atTop, x = rexp (Real.log x) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Real.exp_log hx]
    filter_upwards [this, eventually_gt_atTop 3] with x hx x_gt_3
    have logxpos : 0 < Real.log x := by apply Real.log_pos; linarith
    conv =>
      enter [1, 1, 1]
      rw [hx]
    rw [← Real.exp_mul, Real.log_exp, Real.mul_rpow]
    · have {y : ℝ} (ypos : 0 < y) : y / (y ^ const2) ^ (n₁ : ℝ) = y ^ const2 := by
        rw [← Real.rpow_mul ypos.le,
          div_eq_mul_inv]
        rw [← Real.rpow_neg ypos.le]
        conv =>
          enter [1, 1]
          rw [← Real.rpow_one y]
        rw [← Real.rpow_add ypos, const2_eq]
        field_simp
        ring_nf
      rw [div_mul_eq_div_div, neg_div, this (A_in_Ioc.1), mul_div]
      conv =>
        enter [1, 1, 1, 1]
        rw [mul_comm]
      rw [← mul_div, this (y := Real.log x) logxpos, ← Real.exp_add]
      apply Real.exp_monotone
      have : -A ^ const2 * Real.log x ^ const2 + -(-const1 * Real.log x ^ const2)
       = (-(A ^ const2 - const1) * Real.log x ^ const2) := by ring
      rw [this]
      gcongr
      rw [const1'_eq, const1_eq]
      have : 0 ≤ A ^ const2 := by
        apply Real.rpow_nonneg A_in_Ioc.1.le
      linarith
    · rw [const2_eq]
      positivity
    · apply Real.rpow_nonneg
      apply Real.log_nonneg
      linarith
  have event_3 : ∀ᶠ (x : ℝ) in atTop, C''' * x * x ^ (-A / Real.log (Tx x) ^ n₁) / (εx x) ≤
      C''' * x * rexp (-c * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
    unfold c Tx c_Tx εx c_εx
    set const2 : ℝ := 1 / (1 + n₁) with const2eq
    set const1 := (A ^ const2 / 2) with const1eq
    set const1' := (A ^ const2 / 4) with const1'eq
    conv =>
      enter [1, x, 1]
      rw [div_eq_mul_inv, ← Real.exp_neg]
    filter_upwards [event_3_aux const2eq const1eq const1'eq,
      eventually_gt_atTop 3] with x x_bnd x_gt
    have this (x) : C''' * x * x ^ (-A / Real.log (rexp (A ^ const2 * Real.log x ^ const2)) ^ n₁)
        * rexp (-(-const1 * Real.log x ^ const2))
      = C''' * x * (x ^ (-A / Real.log (rexp (A ^ const2 * Real.log x ^ const2)) ^ (n₁ : ℝ))
        * rexp (-(-const1 * Real.log x ^ const2))) := by
      ring
    rw [this]
    grw [x_bnd]
  have event_4_aux4 {pow2 : ℝ} (pow2_neg : pow2 < 0) {c : ℝ} (cpos : 0 < c) (c' : ℝ) :
      Tendsto (fun x ↦ c' * Real.log x ^ pow2) atTop (𝓝 0) := by
    rw [← mul_zero c']
    apply Tendsto.const_mul
    have := tendsto_rpow_neg_atTop (y := -pow2) (by linarith)
    rw [neg_neg] at this
    apply this.comp
    exact Real.tendsto_log_atTop
  have event_4_aux3 {pow2 : ℝ} (pow2_neg : pow2 < 0) {c : ℝ} (cpos : 0 < c) (c' : ℝ) :
      ∀ᶠ (x : ℝ) in atTop, c' * (Real.log x) ^ pow2 < c := by
    apply (event_4_aux4 pow2_neg cpos c').eventually_lt_const
    exact cpos
  have event_4_aux2 {c1 : ℝ} (c1pos : 0 < c1) (c2 : ℝ) {pow1 : ℝ} (pow1_lt : pow1 < 1) :
      ∀ᶠ (x : ℝ) in atTop, 0 ≤ Real.log x * (c1 - c2 * (Real.log x) ^ (pow1 - 1)) := by
    filter_upwards [eventually_gt_atTop 3 , event_4_aux3 (by linarith : pow1 - 1 < 0)
      (by linarith : 0 < c1 / 2) c2] with x x_gt hx
    have : 0 ≤ Real.log x := by
      apply Real.log_nonneg
      linarith
    apply mul_nonneg this
    linarith
  have event_4_aux1 {const1 : ℝ} (const1_lt : const1 < 1) (const2 const3 : ℝ)
      {pow1 : ℝ} (pow1_lt : pow1 < 1) : ∀ᶠ (x : ℝ) in atTop,
      const1 * Real.log x + const2 * Real.log x ^ pow1
        ≤ Real.log x - const3 * Real.log x ^ pow1 := by
    filter_upwards [event_4_aux2 (by linarith : 0 < 1 - const1) (const2 + const3) pow1_lt,
      eventually_gt_atTop 3] with x hx x_gt
    have :
      Real.log x - const3 * Real.log x ^ pow1 - (const1 * Real.log x + const2 * Real.log x ^ pow1)
      = (1 - const1) * Real.log x - (const2 + const3) * Real.log x ^ pow1 := by ring
    rw [← sub_nonneg, this]
    convert hx using 1
    ring_nf
    congr! 1
    · have : Real.log x * const2 * Real.log x ^ (-1 + pow1)
          = const2 * Real.log x ^ pow1 := by
        rw [mul_assoc, mul_comm, mul_assoc]
        congr! 1
        conv =>
          enter [1, 2]
          rw [← Real.rpow_one (Real.log x)]
        rw [← Real.rpow_add (Real.log_pos (by linarith))]
        ring_nf
      rw [this]
    have : Real.log x * const3 * Real.log x ^ (-1 + pow1)
        = const3 * Real.log x ^ pow1 := by
      rw [mul_assoc, mul_comm, mul_assoc]
      congr! 1
      conv =>
        enter [1, 2]
        rw [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_add (Real.log_pos (by linarith))]
      ring_nf
    rw [this]
  have event_4_aux : ∀ᶠ (x : ℝ) in atTop,
      c₅ * rexp (σ₂ * Real.log x + (A ^ ((1 : ℝ) / (1 + n₁)) / 2) * Real.log x ^ ((1 : ℝ) / (1 + n₁))) ≤
      c₅ * rexp (Real.log x - (A ^ ((1 : ℝ) / (1 + n₁)) / 4) * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
    filter_upwards [eventually_gt_atTop 3, event_4_aux1 σ₂InIoo.2 (A ^ ((1 : ℝ) / (1 + n₁)) / 2)
      (A ^ ((1 : ℝ) / (1 + n₁)) / 4) one_div_succ_n₁_lt_one] with x x_gt hx
    rw [mul_le_mul_iff_right₀ c₅pos]
    apply Real.exp_monotone
    convert hx
  have event_4 : ∀ᶠ (x : ℝ) in atTop, c₅ * x ^ σ₂ / (εx x) ≤
      c₅ * x * rexp (-c * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
    unfold εx c_εx c
    filter_upwards [event_4_aux, eventually_gt_atTop 0] with x hx xpos
    convert hx using 1
    · rw [← mul_div]
      congr! 1
      rw [div_eq_mul_inv, ← Real.exp_neg]
      conv =>
        enter [1, 1, 1]
        rw [← Real.exp_log xpos]
      rw [← exp_mul, ← Real.exp_add]
      ring_nf
    · rw [mul_assoc]
      congr! 1
      conv =>
        enter [1, 1]
        rw [← Real.exp_log xpos]
      rw [← Real.exp_add]
      ring_nf
  filter_upwards [eventually_gt_atTop 3, eventually_εx_lt_one, eventually_2_lt,
    eventually_T_gt_3, eventually_T_gt_Tlb₄, eventually_T_gt_Tlb₆,
      eventually_σ₂_lt_σ₁, eventually_ε_lt_ε_main, event_logX_ge, event_1, event_2,
      event_3, event_4] with X X_gt_3 ε_lt_one ε_X T_gt_3 T_gt_Tlb₄ T_gt_Tlb₆
      σ₂_lt_σ₁ ε_lt_ε_main logX_ge event_1 event_2 event_3 event_4
  clear eventually_εx_lt_one eventually_2_lt eventually_T_gt_3 eventually_T_gt_Tlb₄
    eventually_T_gt_Tlb₆ eventually_σ₂_lt_σ₁ eventually_ε_lt_ε_main event_logX_ge
  let ε : ℝ := εx X
  have ε_pos : 0 < ε := by positivity
  specialize h_close X X_gt_3 ε ε_pos ε_lt_one ε_X
  let ψ_ε_of_X := SmoothedChebyshev ν ε X
  let T : ℝ := Tx X
  specialize holo1 T T_gt_3.le
  let σ₁ : ℝ := 1 - A / (Real.log T) ^ n₁
  have σ₁pos : 0 < σ₁ := by calc
    1 - A / (Real.log T) ^ n₁ >= 1 - (1/2) / 1 ^ n₁ := by
      gcongr
      · exact A_in_Ioc.2
      · exact (logt_gt_one T_gt_3.le).le
    _ > 0 := by norm_num
  have σ₁_lt_one : σ₁ < 1 := by
    apply sub_lt_self
    apply div_pos A_in_Ioc.1
    bound
  rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at holo2
  have holo2a : HolomorphicOn (SmoothedChebyshevIntegrand ν ε X)
      (Icc σ₂ 2 ×ℂ Icc (-3) 3 \ {1}) := by
    apply DifferentiableOn.mul
    · apply DifferentiableOn.mul
      · rw [(by ext; ring : (fun s ↦ -deriv riemannZeta s / riemannZeta s) = (fun s ↦ -(deriv riemannZeta s / riemannZeta s)))]
        apply DifferentiableOn.neg holo2
      · intro s hs
        apply DifferentiableAt.differentiableWithinAt
        apply Smooth1MellinDifferentiable ContDiff1ν ν_supp ⟨ε_pos, ε_lt_one⟩ ν_nonneg ν_massOne
        linarith [mem_reProdIm.mp hs.1 |>.1.1, σ₂InIoo.1]
    · intro s hs
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.const_cpow (by fun_prop)
      left
      norm_cast
      linarith
  have ψ_ε_diff : ‖ψ_ε_of_X - mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X‖ ≤ ‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖
    + ‖I₃ ν ε T X σ₁‖ + ‖I₄ ν ε X σ₁ σ₂‖ + ‖I₅ ν ε X σ₂‖ + ‖I₆ ν ε X σ₁ σ₂‖ + ‖I₇ ν ε T X σ₁‖
    + ‖I₈ ν ε T X σ₁‖ + ‖I₉ ν ε X T‖ := by
    unfold ψ_ε_of_X
    rw [SmoothedChebyshevPull1 ε_pos ε_lt_one X X_gt_3 (T := T) (by linarith)
      σ₁pos σ₁_lt_one holo1 ν_supp ν_nonneg ν_massOne ContDiff1ν]
    rw [SmoothedChebyshevPull2 ε_pos ε_lt_one X X_gt_3 (T := T) (by linarith)
      σ₂InIoo.1 σ₁_lt_one σ₂_lt_σ₁ holo1 holo2a ν_supp ν_nonneg ν_massOne ContDiff1ν]
    ring_nf
    iterate 5
      apply le_trans (by apply norm_add_le)
      gcongr
    rw [(by ring : I₁ ν ε X T - I₂ ν ε T X σ₁ + I₃ ν ε T X σ₁ - I₄ ν ε X σ₁ σ₂ = (I₁ ν ε X T - I₂ ν ε T X σ₁) + (I₃ ν ε T X σ₁ - I₄ ν ε X σ₁ σ₂))]
    apply le_trans (by apply norm_add_le)
    rw [(by ring : ‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖ + ‖I₃ ν ε T X σ₁‖ + ‖I₄ ν ε X σ₁ σ₂‖ =
      (‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖) + (‖I₃ ν ε T X σ₁‖ + ‖I₄ ν ε X σ₁ σ₂‖))]
    gcongr <;> apply le_trans (by apply norm_sub_le) <;> rfl
  specialize h_main ε ⟨ε_pos, ε_lt_ε_main⟩
  have main : ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X‖ ≤ C_main * ε * X := by
    nth_rewrite 2 [← one_mul X]
    push_cast
    rw [← sub_mul, norm_mul]
    gcongr
    rw [norm_real, norm_of_nonneg (by linarith)]
  specialize hc₁ ε ε_pos ε_lt_one X X_gt_3 T_gt_3
  specialize hc₂ X X_gt_3 ε_pos ε_lt_one T_gt_3
  specialize hc₃ X X_gt_3 ε_pos ε_lt_one T_gt_3
  specialize hc₅ X X_gt_3 ε_pos ε_lt_one
  specialize hc₇ X X_gt_3 ε_pos ε_lt_one T_gt_3
  specialize hc₈ X X_gt_3 ε_pos ε_lt_one T_gt_3
  specialize hc₉ ε_pos ε_lt_one X X_gt_3 T_gt_3
  specialize hc₄ X X_gt_3 ε_pos ε_lt_one T_gt_Tlb₄
  specialize hc₆ X X_gt_3 ε_pos ε_lt_one T_gt_Tlb₆
  clear ν_nonneg ν_massOne ContDiff1ν ν_supp holo2
  have C'bnd : c_close * ε * X * Real.log X + C_main * ε * X ≤ C' * ε * X * Real.log X := by
    have : C_main * ε * X * 1 ≤ C_main * ε * X * Real.log X := by
      gcongr
    linarith
  have C''bnd : c₁ * X * Real.log X / (ε * T) + c₂ * X / (ε * T) + c₈ * X / (ε * T)
    + c₉ * X * Real.log X / (ε * T) ≤ C'' * X * Real.log X / (ε * T) := by
    unfold C''
    rw [(by ring : (c₁ + c₂ + c₈ + c₉) * X * Real.log X / (ε * T)
      = c₁ * X * Real.log X / (ε * T) + c₂ * X * Real.log X / (ε * T)
        + c₈ * X * Real.log X / (ε * T) + c₉ * X * Real.log X / (ε * T))]
    have : c₂ * X / (ε * T) * 1 ≤ c₂ * X / (ε * T) * Real.log X := by
      gcongr
    have : c₂ * X / (ε * T) ≤ c₂ * X * Real.log X / (ε * T) := by
      ring_nf at this ⊢
      linarith
    grw [this]
    have : c₈ * X / (ε * T) * 1 ≤ c₈ * X / (ε * T) * Real.log X := by
      gcongr
    have : c₈ * X / (ε * T) ≤ c₈ * X * Real.log X / (ε * T) := by
      ring_nf at this ⊢
      linarith
    grw [this]
  have C'''bnd : c₃ * X * X ^ (-A / Real.log T ^ n₁) / ε
                    + c₄ * X * X ^ (-A / Real.log T ^ n₁) / ε
                    + c₆ * X * X ^ (-A / Real.log T ^ n₁) / ε
                    + c₇ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  ≤ C''' * X * X ^ (-A / Real.log T ^ n₁) / ε := by
    apply le_of_eq
    ring
  calc
    _         = ‖(ψ X - ψ_ε_of_X) + (ψ_ε_of_X - X)‖ := by ring_nf; norm_cast
    _         ≤ ‖ψ X - ψ_ε_of_X‖ + ‖ψ_ε_of_X - X‖ := norm_add_le _ _
    _         = ‖ψ X - ψ_ε_of_X‖ + ‖(ψ_ε_of_X - mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X)
                  + (mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X)‖ := by ring_nf
    _         ≤ ‖ψ X - ψ_ε_of_X‖ + ‖ψ_ε_of_X - mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X‖
                  + ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X‖ := by
                    rw [add_assoc]
                    gcongr
                    apply norm_add_le
    _         = ‖ψ X - ψ_ε_of_X‖ + ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X‖
                  + ‖ψ_ε_of_X - mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X‖ := by ring
    _         ≤ ‖ψ X - ψ_ε_of_X‖ + ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X‖
                  + (‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖ + ‖I₃ ν ε T X σ₁‖ + ‖I₄ ν ε X σ₁ σ₂‖
                  + ‖I₅ ν ε X σ₂‖ + ‖I₆ ν ε X σ₁ σ₂‖ + ‖I₇ ν ε T X σ₁‖ + ‖I₈ ν ε T X σ₁‖
                  + ‖I₉ ν ε X T‖) := by gcongr
    _         ≤ c_close * ε * X * Real.log X + C_main * ε * X
                  + (c₁ * X * Real.log X / (ε * T) + c₂ * X / (ε * T)
                  + c₃ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₄ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₅ * X ^ σ₂ / ε
                  + c₆ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₇ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₈ * X / (ε * T)
                  + c₉ * X * Real.log X / (ε * T)) := by
      gcongr
      convert! h_close using 1
      rw [← norm_neg]
      congr
      ring
    _         =  (c_close * ε * X * Real.log X + C_main * ε * X)
                  + ((c₁ * X * Real.log X / (ε * T) + c₂ * X / (ε * T)
                  + c₈ * X / (ε * T)
                  + c₉ * X * Real.log X / (ε * T))
                  + (c₃ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₄ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₆ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₇ * X * X ^ (-A / Real.log T ^ n₁) / ε)
                  + c₅ * X ^ σ₂ / ε
                  ) := by ring
    _         ≤ C' * ε * X * Real.log X
                  + (C'' * X * Real.log X / (ε * T)
                  + C''' * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₅ * X ^ σ₂ / ε
                  ) := by
      gcongr
    _        = C' * ε * X * Real.log X
                  + C'' * X * Real.log X / (ε * T)
                  + C''' * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₅ * X ^ σ₂ / ε
                    := by ring
    _        ≤ C' * X * rexp (-c * Real.log X ^ ((1 : ℝ) / (1 + n₁)))
                  + C'' * X * rexp (-c * Real.log X ^ ((1 : ℝ) / (1 + n₁)))
                  + C''' * X * rexp (-c * Real.log X ^ ((1 : ℝ) / (1 + n₁)))
                  + c₅ * X * rexp (-c * Real.log X ^ ((1 : ℝ) / (1 + n₁)))
                    := by
      gcongr
    _        = C * X * rexp (-c * Real.log X ^ ((1 : ℝ) / (1 + n₁)))
                    := by ring
    _        = _ := by
      rw [Real.norm_of_nonneg]
      · rw [← mul_assoc]
      · positivity
theorem MediumPNT : ∃ c > 0,
    (ψ - id) =O[atTop]
      fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) := by
  have := GenStrengthPNT LogDerivZetaBoundedAndHolo99 (by linarith) (by linarith); ring_nf at this
  simpa only [gt_iff_lt, one_div, neg_mul] using this
theorem PNTPort.MediumPNT : ∃ c > 0, (ψ - id) =O[atTop] fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) := _root_.MediumPNT
end PNT_MediumPNT

section PNT_QuantitativeBridge

namespace PNTBridge

open Filter Asymptotics MeasureTheory Real
open scoped Chebyshev Interval

noncomputable section

def decay (c x : ℝ) : ℝ := exp (-c * log x ^ (1 / 10 : ℝ))
lemma decay_pos (c x : ℝ) : 0 < decay c x := exp_pos _
lemma exp_log_half_eq_sqrt {x : ℝ} (hx : 0 < x) : exp (log x / 2) = √x := by rw [← log_sqrt hx.le, exp_log (sqrt_pos.2 hx)]
lemma sqrt_le_decay_eventually {c : ℝ} (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, 1 ≤ x * decay c x ∧ √x ≤ x * decay c x ∧ √x * log x ≤ 4 * (x * decay c x) := by
 have hlog := tendsto_log_atTop.eventually_ge_atTop (max 1 ((4 * c) ^ 2))
 filter_upwards [hlog, eventually_gt_atTop 0] with x hL hx
 have hL1 : 1 ≤ log x := (le_max_left _ _).trans hL
 have hL0 : 0 ≤ log x := zero_le_one.trans hL1
 have hs : 4 * c ≤ √(log x) := le_sqrt_of_sq_le ((le_max_right _ _).trans hL)
 have hcL : c * log x ^ (1 / 10 : ℝ) ≤ log x / 4 := by
  have hpow : log x ^ (1 / 10 : ℝ) ≤ √(log x) := by
   rw [sqrt_eq_rpow]
   exact rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  calc
   _ ≤ c * √(log x) := mul_le_mul_of_nonneg_left hpow hc.le
   _ = (4 * c * √(log x)) / 4 := by ring
   _ ≤ (√(log x) * √(log x)) / 4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sqrt_nonneg _)) (by norm_num)
   _ = _ := by rw [mul_self_sqrt hL0]
 have hE : exp (3 * log x / 4) ≤ x * decay c x := by
  calc
   _ ≤ exp (log x + (-c * log x ^ (1 / 10 : ℝ))) := by
    apply exp_le_exp.mpr
    linarith
   _ = _ := by rw [exp_add, exp_log hx]; rfl
 have h1 : 1 ≤ exp (3 * log x / 4) := one_le_exp_iff.mpr (by positivity)
 have h2 : √x ≤ exp (3 * log x / 4) := by
  rw [← exp_log_half_eq_sqrt hx]
  exact exp_le_exp.mpr (by linarith)
 have h3 : √x * log x ≤ 4 * exp (3 * log x / 4) := by
  have hh : log x ≤ 4 * exp (log x / 4) := by linarith [add_one_le_exp (log x / 4)]
  calc
   _ ≤ √x * (4 * exp (log x / 4)) := mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)
   _ = _ := by
    rw [← exp_log_half_eq_sqrt hx, show 3 * log x / 4 = log x / 2 + log x / 4 by ring, exp_add]
    ring
 exact ⟨h1.trans hE, h2.trans hE, h3.trans (mul_le_mul_of_nonneg_left hE (by norm_num))⟩
lemma quantitative_theta : ∃ c > 0, (fun x : ℝ => θ x - x) =O[atTop] fun x => x * decay c x := by
 obtain ⟨c, hc, hpsi⟩ := PNTPort.MediumPNT
 obtain ⟨B, hB, hbound⟩ := hpsi.exists_pos
 refine ⟨c, hc, IsBigO.of_bound (B + 8) ?_⟩
 filter_upwards [hbound.bound, sqrt_le_decay_eventually hc, eventually_ge_atTop 2] with x hpsi hsmall hx
 have hright : 0 ≤ x * decay c x := by linarith [hsmall.1]
 have hp : ‖ψ x - x‖ ≤ B * (x * decay c x) := by
  change ‖ψ x - x‖ ≤ B * ‖x * decay c x‖ at hpsi
  simpa only [norm_of_nonneg hright] using hpsi
 have hpt : ‖ψ x - θ x‖ ≤ 2 * (√x * log x) := by simpa only [norm_eq_abs, mul_assoc] using Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)
 rw [norm_of_nonneg hright]
 calc
  _ = ‖(ψ x - x) - (ψ x - θ x)‖ := by congr 1; ring
  _ ≤ ‖ψ x - x‖ + ‖ψ x - θ x‖ := norm_sub_le _ _
  _ ≤ B * (x * decay c x) + 2 * (√x * log x) := add_le_add hp hpt
  _ ≤ _ := by linarith [hsmall.2.2]

end
end PNTBridge
end PNT_QuantitativeBridge

theorem OMA.solution : OMA.R_Erdos437_erdos_437_variants_tao_R1_H3_R1.H1 := by
  exact HildebrandBootstrap.hildebrand_H1_of_theta_bound
    (HildebrandBootstrap.theta_bound_of_quantitative_theta PNTBridge.quantitative_theta)
