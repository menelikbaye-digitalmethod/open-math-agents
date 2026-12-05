import OMAStatements.S_mo_144113

-- Problem: simultaneous jumps of independent Levy processes
-- Upstream: formal-conjectures statements/mo-144113.lean:0 (declaration OMA.S_mo_144113.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_144113

open Set Filter MeasureTheory ProbabilityTheory OMA.S_mo_144113
open scoped Topology

lemma tendsto_leftLim_of_cadlag {f : ℝ → ℝ} (hf : Cadlag f) (t : ℝ) :
    Tendsto f (𝓝[<] t) (𝓝 (f.leftLim t)) := by
  obtain ⟨y, hy⟩ := hf.2 t
  rwa [leftLim_eq_of_tendsto hy]

lemma countable_jump_times {f : ℝ → ℝ} (hf : Cadlag f) :
    ({t : ℝ | f.leftLim t ≠ f t}).Countable := by
  have hsub : {t : ℝ | f.leftLim t ≠ f t} =
      ⋃ n : ℕ, {t : ℝ | 1 / (n + 1 : ℝ) < |f t - f.leftLim t|} := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hne
      have hpos : 0 < |f t - f.leftLim t| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
      exact exists_nat_one_div_lt hpos
    · rintro ⟨n, hn⟩ heq
      rw [heq, sub_self, abs_zero] at hn
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
  rw [hsub]
  apply Set.countable_iUnion
  intro n
  set ε : ℝ := 1 / (n + 1 : ℝ) with hε_def
  have hε : 0 < ε := by positivity
  set S : Set ℝ := {t : ℝ | ε < |f t - f.leftLim t|}
  have hisol : ∀ t ∈ S, ∃ q : ℚ × ℚ,
      (q.1 : ℝ) < t ∧ t < (q.2 : ℝ) ∧ ∀ s ∈ S, (q.1 : ℝ) < s → s < (q.2 : ℝ) → s = t := by
    intro t ht
    have hleft := tendsto_leftLim_of_cadlag hf t
    have hright := hf.1 t
    have hε3 : 0 < ε / 3 := by linarith
    have hL_ev : ∀ᶠ u in 𝓝[<] t, |f u - f.leftLim t| < ε / 3 := by
      filter_upwards [hleft.eventually (Metric.ball_mem_nhds _ hε3)] with u hu
      simpa [Real.dist_eq] using hu
    obtain ⟨δ₁, hδ₁, hL_prop⟩ := Metric.mem_nhdsWithin_iff.mp hL_ev
    obtain ⟨q₁, hq₁a, hq₁t⟩ := exists_rat_btwn (by linarith : t - δ₁ < t)
    have hR_ev : ∀ᶠ u in 𝓝[≥] t, |f u - f t| < ε / 3 := by
      filter_upwards [hright.eventually (Metric.ball_mem_nhds _ hε3)] with u hu
      simpa [Real.dist_eq] using hu
    obtain ⟨δ₂, hδ₂, hR_prop⟩ := Metric.mem_nhdsWithin_iff.mp hR_ev
    obtain ⟨q₂, hq₂t, hq₂b⟩ := exists_rat_btwn (by linarith : t < t + δ₂)
    refine ⟨(q₁, q₂), hq₁t, hq₂t, ?_⟩
    intro s hs hq₁s hsq₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hst | hts
    · have hfs : |f s - f.leftLim t| < ε / 3 := by
        refine hL_prop ⟨?_, hst⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hlim_le : |f.leftLim s - f.leftLim t| ≤ ε / 3 := by
        have hcont : Tendsto (fun u => |f u - f.leftLim t|) (𝓝[<] s) (𝓝 |f.leftLim s - f.leftLim t|) :=
          ((tendsto_leftLim_of_cadlag hf s).sub_const (f.leftLim t)).abs
        apply le_of_tendsto hcont
        filter_upwards [Ioo_mem_nhdsLT hq₁s] with u hu
        apply le_of_lt
        refine hL_prop ⟨?_, lt_trans hu.2 hst⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1, hu.2]
      have htri : |f s - f.leftLim s| ≤ |f s - f.leftLim t| + |f.leftLim s - f.leftLim t| := by
        have := abs_sub_le (f s) (f.leftLim t) (f.leftLim s)
        rw [abs_sub_comm (f.leftLim t) (f.leftLim s)] at this
        exact this
      have hs' : ε < |f s - f.leftLim s| := hs
      linarith
    · have hfs : |f s - f t| < ε / 3 := by
        refine hR_prop ⟨?_, le_of_lt hts⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hlim_le : |f.leftLim s - f t| ≤ ε / 3 := by
        have hcont : Tendsto (fun u => |f u - f t|) (𝓝[<] s) (𝓝 |f.leftLim s - f t|) :=
          ((tendsto_leftLim_of_cadlag hf s).sub_const (f t)).abs
        apply le_of_tendsto hcont
        filter_upwards [Ioo_mem_nhdsLT hts] with u hu
        apply le_of_lt
        refine hR_prop ⟨?_, le_of_lt hu.1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1, hu.2]
      have htri : |f s - f.leftLim s| ≤ |f s - f t| + |f.leftLim s - f t| := by
        have := abs_sub_le (f s) (f t) (f.leftLim s)
        rw [abs_sub_comm (f t) (f.leftLim s)] at this
        exact this
      have hs' : ε < |f s - f.leftLim s| := hs
      linarith
  choose φ hφ using hisol
  have hinj : Function.Injective (fun x : S => φ x.1 x.2) := by
    rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
    dsimp only at heq
    apply Subtype.ext
    have h1 := hφ t₁ ht₁
    have h2 := hφ t₂ ht₂
    rw [heq] at h1
    exact (h1.2.2 t₂ ht₂ h2.1 h2.2.1).symm
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

lemma ae_no_fixed_jump {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : Levy P X) (t : ℝ) :
    ∀ᵐ ω ∂P, (fun s => X s ω).leftLim t = X t ω := by
  let u : ℕ → ℝ := fun n => t - 1 / (n + 1 : ℝ)
  have hu_lt : ∀ n, u n < t := by
    intro n
    dsimp [u]
    have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    linarith
  have hu_tendsto : Tendsto u atTop (𝓝 t) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [u] using tendsto_const_nhds.sub h0
  have htim : TendstoInMeasure P (X ∘ u) atTop (X t) :=
    (hX.stochasticContinuous t).comp hu_tendsto
  obtain ⟨ns, hns, hae⟩ := htim.exists_seq_tendsto_ae
  have huns_lt : Tendsto (fun i => u (ns i)) atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hu_tendsto.comp hns.tendsto_atTop)
      (Eventually.of_forall fun i => hu_lt (ns i))
  filter_upwards [hX.cadlag, hae] with ω hcad hlim
  have hlim2 : Tendsto (fun i => X (u (ns i)) ω) atTop (𝓝 ((fun s => X s ω).leftLim t)) :=
    (tendsto_leftLim_of_cadlag hcad t).comp huns_lt
  exact tendsto_nhds_unique hlim2 hlim

def simJumpSet : Set ((ℝ → ℝ) × (ℝ → ℝ)) :=
  ⋃ (M : ℕ) (k : ℕ), ⋂ (n : ℕ),
    ⋃ (a : ℚ) (b : ℚ) (_ : -(M : ℝ) ≤ (a : ℝ)) (_ : (a : ℝ) < (b : ℝ))
      (_ : (b : ℝ) ≤ (M : ℝ)) (_ : (b : ℝ) - (a : ℝ) < 1 / (n + 1 : ℝ)),
      {p : (ℝ → ℝ) × (ℝ → ℝ) |
        1 / (k + 1 : ℝ) ≤ |p.1 b - p.1 a| ∧ 1 / (k + 1 : ℝ) ≤ |p.2 b - p.2 a|}

lemma measurableSet_simJumpSet : MeasurableSet simJumpSet := by
  unfold simJumpSet
  refine MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun k => ?_
  refine MeasurableSet.iInter fun n => ?_
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
  refine MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => ?_
  refine MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => ?_
  have h1 : Measurable (fun p : (ℝ → ℝ) × (ℝ → ℝ) => |p.1 b - p.1 a|) :=
    (((measurable_pi_apply (b : ℝ)).comp measurable_fst).sub
      ((measurable_pi_apply (a : ℝ)).comp measurable_fst)).abs
  have h2 : Measurable (fun p : (ℝ → ℝ) × (ℝ → ℝ) => |p.2 b - p.2 a|) :=
    (((measurable_pi_apply (b : ℝ)).comp measurable_snd).sub
      ((measurable_pi_apply (a : ℝ)).comp measurable_snd)).abs
  exact (measurableSet_Ici.preimage h1).inter (measurableSet_Ici.preimage h2)

lemma mem_simJumpSet_of_cadlag {f g : ℝ → ℝ} (hf : Cadlag f) (hg : Cadlag g)
    (h : ∃ t, f.leftLim t ≠ f t ∧ g.leftLim t ≠ g t) :
    (f, g) ∈ simJumpSet := by
  rcases h with ⟨t, hft, hgt⟩
  have hdf : 0 < |f t - f.leftLim t| := abs_pos.mpr (sub_ne_zero.mpr hft.symm)
  have hdg : 0 < |g t - g.leftLim t| := abs_pos.mpr (sub_ne_zero.mpr hgt.symm)
  obtain ⟨M, hM⟩ := exists_nat_ge (|t| + 1)
  have ht_lo : -(M : ℝ) ≤ t - 1 := by
    have := neg_abs_le t
    linarith
  have ht_hi : t + 1 ≤ (M : ℝ) := by
    have := le_abs_self t
    linarith
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hdf hdg)
  set ε : ℝ := 1 / (k + 1 : ℝ)
  have hεf : ε < |f t - f.leftLim t| := lt_of_lt_of_le hk (min_le_left _ _)
  have hεg : ε < |g t - g.leftLim t| := lt_of_lt_of_le hk (min_le_right _ _)
  set η : ℝ := min (|f t - f.leftLim t| - ε) (|g t - g.leftLim t| - ε) / 2
  have hη : 0 < η := by
    have : 0 < min (|f t - f.leftLim t| - ε) (|g t - g.leftLim t| - ε) :=
      lt_min (by linarith) (by linarith)
    dsimp [η]
    linarith
  simp only [simJumpSet, mem_iUnion, mem_iInter, mem_ofPred_eq]
  refine ⟨M, k, fun n => ?_⟩
  have hL_ev : ∀ᶠ u in 𝓝[<] t,
      |f u - f.leftLim t| < η ∧ |g u - g.leftLim t| < η ∧ t - 1 < u ∧ t - 1 / (2 * (n + 1 : ℝ)) < u := by
    have hfL := (tendsto_leftLim_of_cadlag hf t).eventually (Metric.ball_mem_nhds _ hη)
    have hgL := (tendsto_leftLim_of_cadlag hg t).eventually (Metric.ball_mem_nhds _ hη)
    have h1 : ∀ᶠ u in 𝓝[<] t, t - 1 < u := by
      filter_upwards [Ioo_mem_nhdsLT (by linarith : t - 1 < t)] with u hu using hu.1
    have h2 : ∀ᶠ u in 𝓝[<] t, t - 1 / (2 * (n + 1 : ℝ)) < u := by
      have hpos : (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) := by positivity
      filter_upwards [Ioo_mem_nhdsLT (by linarith : t - 1 / (2 * (n + 1 : ℝ)) < t)] with u hu using hu.1
    filter_upwards [hfL, hgL, h1, h2] with u hfu hgu hu1 hu2
    exact ⟨by simpa [Real.dist_eq] using hfu, by simpa [Real.dist_eq] using hgu, hu1, hu2⟩
  obtain ⟨δ₁, hδ₁, hL_prop⟩ := Metric.mem_nhdsWithin_iff.mp hL_ev
  obtain ⟨a, har₁, hat⟩ := exists_rat_btwn (by linarith : t - δ₁ < t)
  have ha_prop := hL_prop ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith, hat⟩
  have hR_ev : ∀ᶠ u in 𝓝[≥] t,
      |f u - f t| < η ∧ |g u - g t| < η ∧ u < t + 1 ∧ u < t + 1 / (2 * (n + 1 : ℝ)) := by
    have hfR := (hf.1 t).eventually (Metric.ball_mem_nhds _ hη)
    have hgR := (hg.1 t).eventually (Metric.ball_mem_nhds _ hη)
    have h1 : ∀ᶠ u in 𝓝[≥] t, u < t + 1 := by
      filter_upwards [Ico_mem_nhdsGE (by linarith : t < t + 1)] with u hu using hu.2
    have h2 : ∀ᶠ u in 𝓝[≥] t, u < t + 1 / (2 * (n + 1 : ℝ)) := by
      have hpos : (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) := by positivity
      filter_upwards [Ico_mem_nhdsGE (by linarith : t < t + 1 / (2 * (n + 1 : ℝ)))] with u hu using hu.2
    filter_upwards [hfR, hgR, h1, h2] with u hfu hgu hu1 hu2
    exact ⟨by simpa [Real.dist_eq] using hfu, by simpa [Real.dist_eq] using hgu, hu1, hu2⟩
  obtain ⟨δ₂, hδ₂, hR_prop⟩ := Metric.mem_nhdsWithin_iff.mp hR_ev
  obtain ⟨b, htb, hbr₂⟩ := exists_rat_btwn (by linarith : t < t + δ₂)
  have hb_prop := hR_prop ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith, le_of_lt htb⟩
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [ha_prop.2.2.1]
  · exact lt_trans hat htb
  · linarith [hb_prop.2.2.1]
  · have hsum : (1 : ℝ) / (2 * (n + 1 : ℝ)) + 1 / (2 * (n + 1 : ℝ)) = 1 / (n + 1 : ℝ) := by
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    linarith [ha_prop.2.2.2, hb_prop.2.2.2]
  · have htri : |f t - f.leftLim t| ≤ |f t - f b| + |f b - f a| + |f a - f.leftLim t| := by
      have h1 := abs_sub_le (f t) (f b) (f.leftLim t)
      have h2 := abs_sub_le (f b) (f a) (f.leftLim t)
      linarith
    have hfb : |f t - f b| < η := by rw [abs_sub_comm]; exact hb_prop.1
    have hηf : 2 * η ≤ |f t - f.leftLim t| - ε := by
      have := min_le_left (|f t - f.leftLim t| - ε) (|g t - g.leftLim t| - ε)
      dsimp [η]
      linarith
    linarith [ha_prop.1]
  · have htri : |g t - g.leftLim t| ≤ |g t - g b| + |g b - g a| + |g a - g.leftLim t| := by
      have h1 := abs_sub_le (g t) (g b) (g.leftLim t)
      have h2 := abs_sub_le (g b) (g a) (g.leftLim t)
      linarith
    have hgb : |g t - g b| < η := by rw [abs_sub_comm]; exact hb_prop.2.1
    have hηg : 2 * η ≤ |g t - g.leftLim t| - ε := by
      have := min_le_right (|f t - f.leftLim t| - ε) (|g t - g.leftLim t| - ε)
      dsimp [η]
      linarith
    linarith [ha_prop.2.1]

lemma exists_sim_jump_of_mem_simJumpSet {f g : ℝ → ℝ} (hf : Cadlag f) (hg : Cadlag g)
    (h : (f, g) ∈ simJumpSet) :
    ∃ t, f.leftLim t ≠ f t ∧ g.leftLim t ≠ g t := by
  simp only [simJumpSet, mem_iUnion, mem_iInter, mem_ofPred_eq] at h
  rcases h with ⟨M, k, hn⟩
  choose a b ha_lo hab hb_hi hba hfb hgb using hn
  set ε : ℝ := 1 / (k + 1 : ℝ)
  have hε : 0 < ε := by positivity
  have ha_mem : ∀ n, (a n : ℝ) ∈ Icc (-(M : ℝ)) (M : ℝ) := fun n =>
    ⟨ha_lo n, le_of_lt (lt_of_lt_of_le (hab n) (hb_hi n))⟩
  obtain ⟨t, _, φ, hφ_mono, hφ_a⟩ := isCompact_Icc.tendsto_subseq ha_mem
  have hφ_b : Tendsto (fun n => (b (φ n) : ℝ)) atTop (𝓝 t) := by
    have hdiff_zero : Tendsto (fun n => (b (φ n) : ℝ) - (a (φ n) : ℝ)) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => le_of_lt (sub_pos.mpr (hab (φ n))))
        (fun n => le_of_lt (hba (φ n)))
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have := hφ_a.add hdiff_zero
    simpa using this
  have hev_a : ∀ᶠ n in atTop, (a (φ n) : ℝ) < t := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ n in atTop, t ≤ (a (φ n) : ℝ) :=
      hnot.mono fun n hn => le_of_not_gt hn
    obtain ⟨ψ, hψ_mono, hψ⟩ := extraction_of_frequently_atTop hfreq
    have ha_ge : Tendsto (fun n => (a (φ (ψ n)) : ℝ)) atTop (𝓝[≥] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hφ_a.comp hψ_mono.tendsto_atTop) (Eventually.of_forall hψ)
    have hb_ge : Tendsto (fun n => (b (φ (ψ n)) : ℝ)) atTop (𝓝[≥] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hφ_b.comp hψ_mono.tendsto_atTop)
        (Eventually.of_forall fun n => le_of_lt (lt_of_le_of_lt (hψ n) (hab (φ (ψ n)))))
    have hdiff : Tendsto (fun n => |f (b (φ (ψ n))) - f (a (φ (ψ n)))|) atTop (𝓝 0) := by
      have h1 := ((hf.1 t).tendsto.comp hb_ge).sub ((hf.1 t).tendsto.comp ha_ge)
      simpa using h1.abs
    have hle : ε ≤ 0 := ge_of_tendsto hdiff (Eventually.of_forall fun n => hfb (φ (ψ n)))
    linarith
  have hev_b : ∀ᶠ n in atTop, t ≤ (b (φ n) : ℝ) := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ n in atTop, (b (φ n) : ℝ) < t :=
      hnot.mono fun n hn => lt_of_not_ge hn
    obtain ⟨ψ, hψ_mono, hψ⟩ := extraction_of_frequently_atTop hfreq
    have ha_lt : Tendsto (fun n => (a (φ (ψ n)) : ℝ)) atTop (𝓝[<] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hφ_a.comp hψ_mono.tendsto_atTop)
        (Eventually.of_forall fun n => lt_trans (hab (φ (ψ n))) (hψ n))
    have hb_lt : Tendsto (fun n => (b (φ (ψ n)) : ℝ)) atTop (𝓝[<] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hφ_b.comp hψ_mono.tendsto_atTop) (Eventually.of_forall hψ)
    have hdiff : Tendsto (fun n => |f (b (φ (ψ n))) - f (a (φ (ψ n)))|) atTop (𝓝 0) := by
      have h1 := ((tendsto_leftLim_of_cadlag hf t).comp hb_lt).sub
        ((tendsto_leftLim_of_cadlag hf t).comp ha_lt)
      simpa using h1.abs
    have hle : ε ≤ 0 := ge_of_tendsto hdiff (Eventually.of_forall fun n => hfb (φ (ψ n)))
    linarith
  have ha_lt : Tendsto (fun n => (a (φ n) : ℝ)) atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_a hev_a
  have hb_ge : Tendsto (fun n => (b (φ n) : ℝ)) atTop (𝓝[≥] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_b hev_b
  have hf_diff : Tendsto (fun n => |f (b (φ n)) - f (a (φ n))|) atTop (𝓝 |f t - f.leftLim t|) :=
    (((hf.1 t).tendsto.comp hb_ge).sub ((tendsto_leftLim_of_cadlag hf t).comp ha_lt)).abs
  have hg_diff : Tendsto (fun n => |g (b (φ n)) - g (a (φ n))|) atTop (𝓝 |g t - g.leftLim t|) :=
    (((hg.1 t).tendsto.comp hb_ge).sub ((tendsto_leftLim_of_cadlag hg t).comp ha_lt)).abs
  have hfle : ε ≤ |f t - f.leftLim t| :=
    ge_of_tendsto hf_diff (Eventually.of_forall fun n => hfb (φ n))
  have hgle : ε ≤ |g t - g.leftLim t| :=
    ge_of_tendsto hg_diff (Eventually.of_forall fun n => hgb (φ n))
  refine ⟨t, ?_, ?_⟩
  · intro heq
    rw [heq, sub_self, abs_zero] at hfle
    linarith
  · intro heq
    rw [heq, sub_self, abs_zero] at hgle
    linarith

end OMA.P_mo_144113

theorem OMA.solution : type_of% @OMA.S_mo_144113.main := by
  open Set Filter MeasureTheory ProbabilityTheory OMA.S_mo_144113 OMA.P_mo_144113 in
  intro Ω _ P _ X Y hX hY _ _ hIndep
  let Φ : Ω → (ℝ → ℝ) := fun ω t => X t ω
  let Ψ : Ω → (ℝ → ℝ) := fun ω t => Y t ω
  have hΦ : Measurable Φ := measurable_pi_lambda _ hX.measurable
  have hΨ : Measurable Ψ := measurable_pi_lambda _ hY.measurable
  have : IsProbabilityMeasure (Measure.map Φ P) := Measure.isProbabilityMeasure_map hΦ.aemeasurable
  have : IsProbabilityMeasure (Measure.map Ψ P) := Measure.isProbabilityMeasure_map hΨ.aemeasurable
  have hprod : Measure.map (fun ω => (Φ ω, Ψ ω)) P = (Measure.map Φ P).prod (Measure.map Ψ P) :=
    (indepFun_iff_map_prod_eq_prod_map_map hΦ.aemeasurable hΨ.aemeasurable).mp hIndep
  have hE_null : P ((fun ω => (Φ ω, Ψ ω)) ⁻¹' simJumpSet) = 0 := by
    rw [← Measure.map_apply (hΦ.prodMk hΨ) measurableSet_simJumpSet, hprod,
      Measure.prod_apply measurableSet_simJumpSet,
      lintegral_map (measurable_measure_prodMk_left measurableSet_simJumpSet) hΦ]
    have hae_zero : ∀ᵐ ω ∂P,
        (Measure.map Ψ P) (Prod.mk (Φ ω) ⁻¹' simJumpSet) = 0 := by
      filter_upwards [hX.cadlag] with ω hcadX
      rw [Measure.map_apply hΨ (measurableSet_simJumpSet.preimage measurable_prodMk_left)]
      have hsub : Ψ ⁻¹' (Prod.mk (Φ ω) ⁻¹' simJumpSet) ⊆
          {ω' | ¬ Cadlag (Ψ ω')} ∪
          ⋃ t ∈ {t : ℝ | (Φ ω).leftLim t ≠ Φ ω t}, {ω' | (Ψ ω').leftLim t ≠ Ψ ω' t} := by
        intro ω' hmem
        by_cases hcadY : Cadlag (Ψ ω')
        · right
          obtain ⟨t, hXt, hYt⟩ := exists_sim_jump_of_mem_simJumpSet hcadX hcadY hmem
          exact mem_biUnion hXt hYt
        · left
          exact hcadY
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · exact ae_iff.mp hY.cadlag
      · exact (measure_biUnion_null_iff (countable_jump_times hcadX)).mpr fun t _ =>
          ae_iff.mp (ae_no_fixed_jump hY t)
    rw [lintegral_congr_ae hae_zero, lintegral_zero]
  have hnotE : ∀ᵐ ω ∂P, (Φ ω, Ψ ω) ∉ simJumpSet := ae_iff.mpr (by
    have hset : {a : Ω | ¬ (Φ a, Ψ a) ∉ simJumpSet} = (fun ω => (Φ ω, Ψ ω)) ⁻¹' simJumpSet := by
      ext ω
      simp
    rw [hset]
    exact hE_null)
  filter_upwards [hX.cadlag, hY.cadlag, hnotE] with ω hcadX hcadY hnot
  intro t
  by_contra hboth
  push Not at hboth
  exact hnot (mem_simJumpSet_of_cadlag hcadX hcadY ⟨t, hboth⟩)
