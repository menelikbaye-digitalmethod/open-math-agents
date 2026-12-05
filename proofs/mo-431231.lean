import OMAStatements.S_mo_431231

open Filter MeasureTheory Set

open scoped Topology ENNReal ContDiff RealInnerProductSpace

namespace OMA.Mo431231Proof

private lemma weak_deriv_primitive {T : ℝ} (_hT : 0 < T) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc 0 T) volume) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (_hsupp : HasCompactSupport φ) (htsupp : tsupport φ ⊆ Ioo 0 T) :
    (∫ t in Ioo 0 T, deriv φ t * (∫ s in (0 : ℝ)..t, g s)) =
      -(∫ s in Ioo 0 T, φ s * g s) := by
  let μI : Measure ℝ := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hdφ_cont : Continuous (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2.continuous
  have hdφ_int : Integrable (deriv φ) μI :=
    (hdφ_cont.integrableOn_Icc (a := 0) (b := T)).mono_set Ioo_subset_Icc_self
  have hg_int : Integrable g μI := hg.mono_set Ioo_subset_Icc_self
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_snd measurable_fst
  let K : ℝ × ℝ → ℝ := A.indicator fun p => deriv φ p.1 * g p.2
  have hK_int : Integrable K (μI.prod μI) := (hdφ_int.mul_prod hg_int).indicator hA_meas
  have hLHS : (∫ t in Ioo 0 T, deriv φ t * (∫ s in (0 : ℝ)..t, g s)) =
      ∫ t, (∫ s, K (t, s) ∂μI) ∂μI := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [intervalIntegral.integral_of_le ht.1.le]
    have hK_t : (fun s => K (t, s)) = (Iic t).indicator (fun s => deriv φ t * g s) := by
      ext s
      by_cases hst : s ≤ t <;> simp [K, A, hst]
    dsimp only [μI]
    rw [hK_t, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hinter : Iic t ∩ Ioo 0 T = Ioc 0 t := by
      ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]; constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_le_of_lt h2 ht.2⟩
    rw [hinter, integral_const_mul]
  have hφT : φ T = 0 := by
    by_contra hne
    exact (htsupp (subset_tsupport φ hne)).2.ne rfl
  have hRHS : (∫ s, (∫ t, K (t, s) ∂μI) ∂μI) = -(∫ s in Ioo 0 T, φ s * g s) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hK_s : (fun t => K (t, s)) = (Ici s).indicator (fun t => deriv φ t * g s) := by
      ext t
      by_cases hst : s ≤ t <;> simp [K, A, hst]
    dsimp only [μI]
    rw [hK_s, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hinter : Ici s ∩ Ioo 0 T = Ico s T := by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]; constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_lt_of_le hs.1 h1, h2⟩
    rw [hinter, integral_mul_const, Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hs.2.le,
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hφ_diff x)
        (hdφ_cont.intervalIntegrable s T),
      hφT, zero_sub, neg_mul]
  exact hLHS.trans ((integral_integral_swap (f := fun t s => K (t, s)) hK_int).trans hRHS)

private lemma const_of_integral_deriv_mul_eq_zero {T : ℝ} (hT : 0 < T) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 T))
    (h0 : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t in Ioo 0 T, deriv φ t * h t) = 0) :
    ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, h t₁ = h t₂ := by
  have h_le : ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T, h a ≤ h b := by
    intro a ha b hb
    by_contra hlt
    rw [not_le] at hlt
    let ε : ℝ := (h a - h b) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have ha_cont : ContinuousAt h a :=
      hh.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds ha) Ioo_subset_Icc_self)
    have hb_cont : ContinuousAt h b :=
      hh.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds hb) Ioo_subset_Icc_self)
    obtain ⟨δ₁, hδ₁, hha⟩ := Metric.continuousAt_iff.mp ha_cont ε hε
    obtain ⟨δ₂, hδ₂, hhb⟩ := Metric.continuousAt_iff.mp hb_cont ε hε
    let δ : ℝ := min (min (min a (T - a)) (min b (T - b))) (min δ₁ δ₂) / 2
    have hδ_eq : δ * 2 = min (min (min a (T - a)) (min b (T - b))) (min δ₁ δ₂) := by
      simp only [δ]; ring
    have hδ : 0 < δ := by
      have h1 : 0 < min a (T - a) := lt_min ha.1 (sub_pos.mpr ha.2)
      have h2 : 0 < min b (T - b) := lt_min hb.1 (sub_pos.mpr hb.2)
      have h3 : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
      have h4 : 0 < min (min (min a (T - a)) (min b (T - b))) (min δ₁ δ₂) :=
        lt_min (lt_min h1 h2) h3
      linarith
    have hδ_a : δ < a := by
      have hle : δ * 2 ≤ a := hδ_eq ▸
        le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith
    have hδ_Ta : δ < T - a := by
      have hle : δ * 2 ≤ T - a := hδ_eq ▸
        le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith
    have hδ_b : δ < b := by
      have hle : δ * 2 ≤ b := hδ_eq ▸
        le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith
    have hδ_Tb : δ < T - b := by
      have hle : δ * 2 ≤ T - b := hδ_eq ▸
        le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      linarith
    have hδ_1 : δ < δ₁ := by
      have hle : δ * 2 ≤ δ₁ := hδ_eq ▸ le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hδ_2 : δ < δ₂ := by
      have hle : δ * 2 ≤ δ₂ := hδ_eq ▸ le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
    let η : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by linarith, by linarith⟩
    let ψ : ℝ → ℝ := fun t => η (t - a) - η (t - b)
    have hψ_smooth : ContDiff ℝ ∞ ψ :=
      (η.contDiff.comp (contDiff_id.sub contDiff_const)).sub
        (η.contDiff.comp (contDiff_id.sub contDiff_const))
    have hψ_cont : Continuous ψ := hψ_smooth.continuous
    let φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ψ s
    have hφ_hasDeriv : ∀ t, HasDerivAt φ (ψ t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 t)
        (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hψ_cont.continuousAt
    have hφ_deriv : deriv φ = ψ := funext fun t => (hφ_hasDeriv t).deriv
    have hφ_smooth : ContDiff ℝ ∞ φ :=
      contDiff_infty_iff_deriv.mpr ⟨fun t => (hφ_hasDeriv t).differentiableAt, by
        rw [hφ_deriv]; exact hψ_smooth⟩
    let L : ℝ := min a b - δ
    let R : ℝ := max a b + δ
    have hL_pos : 0 < L := by simp only [L]; linarith [lt_min hδ_a hδ_b]
    have hR_lt : R < T := by
      simp only [R]
      rcases max_choice a b with hmax | hmax <;> linarith
    have hψ_zero : ∀ s, s ∉ Ioo L R → ψ s = 0 := by
      intro s hs
      have h1 : η (s - a) = 0 := η.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, le_abs]
        simp only [mem_Ioo, not_and_or, not_lt, L, R] at hs
        rcases hs with hs | hs
        · right; linarith [min_le_left a b]
        · left; linarith [le_max_left a b])
      have h2 : η (s - b) = 0 := η.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, le_abs]
        simp only [mem_Ioo, not_and_or, not_lt, L, R] at hs
        rcases hs with hs | hs
        · right; linarith [min_le_right a b]
        · left; linarith [le_max_right a b])
      simp [ψ, h1, h2]
    have hη_int : Integrable η volume := η.continuous.integrable_of_hasCompactSupport η.hasCompactSupport
    have hψ_total : ∫ s, ψ s = 0 := by
      rw [integral_sub (hη_int.comp_sub_right a) (hη_int.comp_sub_right b),
        integral_sub_right_eq_self, integral_sub_right_eq_self, sub_self]
    have hφ_supp : Function.support φ ⊆ Icc L R := by
      intro t ht
      by_contra hnot
      apply ht
      simp only [mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with htL | htR
      · change (∫ s in (0 : ℝ)..t, ψ s) = 0
        rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_,
          intervalIntegral.integral_zero]
        refine hψ_zero s ?_
        simp only [mem_uIcc] at hs
        simp only [mem_Ioo, not_and_or, not_lt]
        left
        rcases hs with ⟨_, hs2⟩ | ⟨_, hs2⟩ <;> linarith
      · have h0t : 0 ≤ t := by linarith [le_max_left a b]
        rw [show φ t = ∫ s in (0 : ℝ)..t, ψ s from rfl, intervalIntegral.integral_of_le h0t]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs =>
          hψ_zero s fun hs' => hs (show s ∈ Ioc 0 t from ⟨by linarith [hs'.1], by linarith [hs'.2]⟩)]
        exact hψ_total
    have hφ_tsupp : tsupport φ ⊆ Icc L R := closure_minimal hφ_supp isClosed_Icc
    have hφ_compact : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset isClosed_closure hφ_tsupp
    have hφ_in : tsupport φ ⊆ Ioo 0 T := hφ_tsupp.trans fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hzero := h0 φ hφ_smooth hφ_compact hφ_in
    rw [hφ_deriv] at hzero
    have hηa_int : IntegrableOn (fun t => η (t - a) * h t) (Ioo 0 T) volume :=
      ((η.continuous.comp (continuous_id.sub continuous_const)).continuousOn.mul
        hh).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hηb_int : IntegrableOn (fun t => η (t - b) * h t) (Ioo 0 T) volume :=
      ((η.continuous.comp (continuous_id.sub continuous_const)).continuousOn.mul
        hh).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hsplit : (∫ t in Ioo 0 T, ψ t * h t) =
        (∫ t in Ioo 0 T, η (t - a) * h t) - (∫ t in Ioo 0 T, η (t - b) * h t) := by
      have : (fun t => ψ t * h t) = fun t => η (t - a) * h t - η (t - b) * h t := by
        ext t; simp [ψ, sub_mul]
      rw [this, integral_sub hηa_int hηb_int]
    have hshift : ∀ c ∈ Ioo 0 T, δ < c → δ < T - c →
        (∫ t in Ioo 0 T, η (t - c) * h t) = ∫ t in Icc (-δ) δ, η t * h (t + c) := by
      intro c _ hc1 hc2
      have hsub : Icc (c - δ) (c + δ) ⊆ Ioo 0 T := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hcomp : ∀ t ∈ Ioo 0 T, t ∉ Icc (c - δ) (c + δ) → η (t - c) * h t = 0 := by
        intro t _ ht
        have hz : η (t - c) = 0 := η.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero, le_abs]
          simp only [mem_Icc, not_and_or, not_le] at ht
          rcases ht with ht | ht
          · right; linarith
          · left; linarith)
        simp [hz]
      have heq_set : (∫ t in Ioo 0 T, η (t - c) * h t) =
          ∫ t in Icc (c - δ) (c + δ), η (t - c) * h t := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Icc]
        congr 1; ext t
        by_cases h1 : t ∈ Icc (c - δ) (c + δ)
        · rw [indicator_of_mem (hsub h1), indicator_of_mem h1]
        · by_cases h2 : t ∈ Ioo 0 T
          · rw [indicator_of_mem h2, indicator_of_notMem h1, hcomp t h2 h1]
          · rw [indicator_of_notMem h2, indicator_of_notMem h1]
      rw [heq_set, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le (by linarith),
        show c - δ = -δ + c by ring, show c + δ = δ + c by ring,
        ← intervalIntegral.integral_comp_add_right (fun t => η (t - c) * h t) c]
      simp only [add_sub_cancel_right]
      rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hdiff_eq : (∫ t in Ioo 0 T, ψ t * h t) =
        ∫ t in Icc (-δ) δ, η t * (h (t + a) - h (t + b)) := by
      rw [hsplit, hshift a ha hδ_a hδ_Ta, hshift b hb hδ_b hδ_Tb]
      have hfa : ContinuousOn (fun t => η t * h (t + a)) (Icc (-δ) δ) :=
        η.continuous.continuousOn.mul (hh.comp (continuous_add_const a).continuousOn
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hfb : ContinuousOn (fun t => η t * h (t + b)) (Icc (-δ) δ) :=
        η.continuous.continuousOn.mul (hh.comp (continuous_add_const b).continuousOn
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rw [← integral_sub (hfa.integrableOn_Icc) (hfb.integrableOn_Icc)]
      congr 1; ext t; ring
    have hpos_int : 0 < ∫ t in Icc (-δ) δ, η t * (h (t + a) - h (t + b)) := by
      have hf_cont : ContinuousOn (fun t => η t * (h (t + a) - h (t + b))) (Icc (-δ) δ) :=
        η.continuous.continuousOn.mul
          ((hh.comp (continuous_add_const a).continuousOn
            fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).sub
           (hh.comp (continuous_add_const b).continuousOn
            fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      have hf_nn : ∀ t ∈ Icc (-δ) δ, 0 ≤ η t * (h (t + a) - h (t + b)) := by
        intro t ht
        have ha' : |h (t + a) - h a| < ε := by
          have := hha (show dist (t + a) a < δ₁ by rw [Real.dist_eq]; simp only [add_sub_cancel_right]; rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
          simpa [Real.dist_eq] using this
        have hb' : |h (t + b) - h b| < ε := by
          have := hhb (show dist (t + b) b < δ₂ by rw [Real.dist_eq]; simp only [add_sub_cancel_right]; rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
          simpa [Real.dist_eq] using this
        have hgt : 0 < h (t + a) - h (t + b) := by
          rw [abs_lt] at ha' hb'
          dsimp only [ε] at ha' hb'
          linarith
        exact mul_nonneg η.nonneg hgt.le
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by linarith)]
      refine intervalIntegral.integral_pos (by linarith) hf_cont
        (fun t ht => hf_nn t (Ioc_subset_Icc_self ht)) ⟨0, ⟨by linarith, by linarith⟩, ?_⟩
      have h0η : η 0 = 1 := η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)
      simp [h0η, sub_pos.mpr hlt]
    linarith [hzero, hdiff_eq, hpos_int]
  have h_ioo : ∀ a ∈ Ioo 0 T, h a = h (T / 2) := fun a ha =>
    le_antisymm (h_le a ha (T / 2) ⟨by linarith, by linarith⟩)
      (h_le (T / 2) ⟨by linarith, by linarith⟩ a ha)
  have h_icc : ∀ t ∈ Icc 0 T, h t = h (T / 2) := by
    have hcl : Icc 0 T = closure (Ioo 0 T) := (closure_Ioo (ne_of_lt hT)).symm
    have hclosed : IsClosed (Icc 0 T ∩ h ⁻¹' {h (T / 2)}) :=
      hh.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    intro t ht
    have hsub : Ioo 0 T ⊆ Icc 0 T ∩ h ⁻¹' {h (T / 2)} :=
      fun x hx => ⟨Ioo_subset_Icc_self hx, h_ioo x hx⟩
    have := closure_minimal hsub hclosed
    rw [← hcl] at this
    exact (this ht).2
  intro t₁ ht₁ t₂ ht₂
  rw [h_icc t₁ ht₁, h_icc t₂ ht₂]

private lemma main_proved : type_of% @OMA.S_mo_431231.main := by
  intro N Ω _ hΩ_bdd T hT z z' ⟨hz_cont, hz'_memLp, hweak⟩ hz'_pos t₁ t₂ ht₂ ht₁ hlt
  let μ : Measure (EuclideanSpace ℝ (Fin N)) := volume.restrict Ω
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩ_bdd.measure_lt_top⟩
  let E : Set (EuclideanSpace ℝ (Fin N)) := {x | z t₁ x ≤ z t₂ x}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (Lp.stronglyMeasurable (z t₁)).measurable (Lp.stronglyMeasurable (z t₂)).measurable
  let v : Lp ℝ 2 μ := (memLp_indicator_const 2 hE_meas (1 : ℝ) (Or.inr (measure_ne_top μ E))).toLp _
  have hv_ae : (v : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] E.indicator (fun _ => (1 : ℝ)) :=
    MemLp.coeFn_toLp _
  let L : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ v
  let f : ℝ → ℝ := fun t => L (z t)
  let g : ℝ → ℝ := fun t => L (z' t)
  have hf_cont : ContinuousOn f (Icc 0 T) := L.continuous.comp_continuousOn hz_cont
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hz'_int : IntegrableOn z' (Icc 0 T) volume := hz'_memLp.integrable one_le_two
  have hg_int : IntegrableOn g (Icc 0 T) volume := L.integrable_comp hz'_int
  have hfg_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t in Ioo 0 T, deriv φ t * f t) = -(∫ t in Ioo 0 T, φ t * g t) := by
    intro φ hφ hsupp htsupp
    have hdφ_cont : Continuous (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2.continuous
    have h1_int : IntegrableOn (fun t => deriv φ t • z t) (Ioo 0 T) volume :=
      (hdφ_cont.continuousOn.smul hz_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h2_int : IntegrableOn (fun t => φ t • z' t) (Ioo 0 T) volume := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hφ.continuous.continuousOn (s := Icc 0 T))
      have hz'_ioo : IntegrableOn z' (Ioo 0 T) volume := hz'_int.mono_set Ioo_subset_Icc_self
      refine (hz'_ioo.norm.const_mul C).mono'
        (hφ.continuous.aestronglyMeasurable.smul hz'_ioo.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC t (Ioo_subset_Icc_self ht)) (norm_nonneg _)
    have hL1 : (∫ t in Ioo 0 T, deriv φ t * f t) = L (∫ t in Ioo 0 T, deriv φ t • z t) := by
      rw [← L.integral_comp_comm h1_int]
      congr 1; ext t; simp [f, smul_eq_mul]
    have hL2 : (∫ t in Ioo 0 T, φ t * g t) = L (∫ t in Ioo 0 T, φ t • z' t) := by
      rw [← L.integral_comp_comm h2_int]
      congr 1; ext t; simp [g, smul_eq_mul]
    rw [hL1, hweak φ hφ hsupp htsupp, map_neg, hL2]
  have hg_uIcc : IntegrableOn g (uIcc 0 T) volume := by rwa [uIcc_of_le hT.le]
  have hprim_cont : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, g s) (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval hg_uIcc
  let h : ℝ → ℝ := fun t => f t - ∫ s in (0 : ℝ)..t, g s
  have hh_cont : ContinuousOn h (Icc 0 T) := hf_cont.sub hprim_cont
  have hh_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t in Ioo 0 T, deriv φ t * h t) = 0 := by
    intro φ hφ hsupp htsupp
    have hdφ_cont : Continuous (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2.continuous
    have h_int1 : IntegrableOn (fun t => deriv φ t * f t) (Ioo 0 T) volume :=
      (hdφ_cont.continuousOn.mul hf_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h_int2 : IntegrableOn (fun t => deriv φ t * ∫ s in (0 : ℝ)..t, g s) (Ioo 0 T) volume :=
      (hdφ_cont.continuousOn.mul hprim_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hsub : (fun t => deriv φ t * h t) =
        fun t => deriv φ t * f t - deriv φ t * (∫ s in (0 : ℝ)..t, g s) := by
      ext t; simp [h, mul_sub]
    rw [hsub, integral_sub h_int1 h_int2, hfg_weak φ hφ hsupp htsupp,
      weak_deriv_primitive hT hg_int hφ hsupp htsupp, sub_self]
  have hftc : f t₁ - f t₂ = ∫ s in t₂..t₁, g s := by
    have heq := const_of_integral_deriv_mul_eq_zero hT hh_cont hh_weak t₁ ht₁ t₂ ht₂
    have h1 : IntervalIntegrable g volume 0 t₂ :=
      (hg_int.mono_set (by rw [uIcc_of_le ht₂.1]; exact Icc_subset_Icc_right ht₂.2)).intervalIntegrable
    have h2 : IntervalIntegrable g volume t₂ t₁ :=
      (hg_int.mono_set (by rw [uIcc_of_le hlt.le]; exact Icc_subset_Icc ht₂.1 ht₁.2)).intervalIntegrable
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    dsimp only [h] at heq
    linarith
  have hinner_eq : ∀ w : Lp ℝ 2 μ, L w = ∫ x in E, w x ∂μ := by
    intro w
    change ⟪v, w⟫ = ∫ x in E, w x ∂μ
    rw [L2.inner_def, ← integral_indicator hE_meas]
    refine integral_congr_ae ?_
    filter_upwards [hv_ae] with x hx
    by_cases hmem : x ∈ E <;> simp [hx, hmem]
  have hLHS_le : f t₁ - f t₂ ≤ 0 := by
    let d : Lp ℝ 2 μ := z t₁ - z t₂
    have hd : f t₁ - f t₂ = L d := by simp [f, d]
    rw [hd, hinner_eq d]
    have hsub_ae : (d : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] (z t₁ : _ → ℝ) - (z t₂ : _ → ℝ) :=
      Lp.coeFn_sub (z t₁) (z t₂)
    have hle_ae : (d : EuclideanSpace ℝ (Fin N) → ℝ) ≤ᵐ[μ.restrict E] 0 := by
      filter_upwards [ae_restrict_of_ae hsub_ae, ae_restrict_mem hE_meas] with x hx1 hx2
      rw [hx1, Pi.sub_apply]
      exact sub_nonpos.mpr hx2
    exact integral_nonpos_of_ae hle_ae
  have hE_zero : μ E = 0 := by
    by_contra hE_pos
    have hg_pos : ∀ t ∈ Icc 0 T, 0 < g t := by
      intro t ht
      rw [show g t = L (z' t) from rfl, hinner_eq (z' t)]
      have hpos_ae : ∀ᵐ x ∂(μ.restrict E), 0 < z' t x := ae_restrict_of_ae (hz'_pos t ht)
      have hnn_ae : 0 ≤ᵐ[μ.restrict E] z' t := hpos_ae.mono fun _ h => h.le
      have hint_w : IntegrableOn (z' t) E μ :=
        ((Lp.memLp (z' t)).integrable one_le_two).integrableOn
      rw [setIntegral_pos_iff_support_of_nonneg_ae hnn_ae hint_w]
      have hsupp_ae : ∀ᵐ x ∂(μ.restrict E), x ∈ Function.support (z' t) :=
        hpos_ae.mono fun _ h => ne_of_gt h
      have hmeq : μ (Function.support (z' t) ∩ E) = μ E := by
        rw [← Measure.restrict_apply' hE_meas,
          show (μ.restrict E) (Function.support (z' t)) = (μ.restrict E) univ from
            measure_congr (ae_eq_univ.mpr hsupp_ae),
          Measure.restrict_apply_univ]
      rw [hmeq]
      exact pos_iff_ne_zero.mpr hE_pos
    have hRHS_pos : 0 < ∫ s in t₂..t₁, g s := by
      rw [intervalIntegral.integral_of_le hlt.le]
      have hsub : Ioc t₂ t₁ ⊆ Icc 0 T := fun s hs => ⟨le_trans ht₂.1 hs.1.le, le_trans hs.2 ht₁.2⟩
      have hsupp : Function.support g ∩ Ioc t₂ t₁ = Ioc t₂ t₁ := by
        ext s; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
        intro hs; exact ne_of_gt (hg_pos s (hsub hs))
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => (hg_pos s (hsub hs)).le)
        (hg_int.mono_set hsub), hsupp, Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
    linarith
  rw [ae_iff]
  have hset : {x : EuclideanSpace ℝ (Fin N) | ¬ z t₂ x < z t₁ x} = E := by
    ext x; simp [E, not_lt]
  rw [hset]
  exact hE_zero

end OMA.Mo431231Proof

theorem OMA.solution : type_of% @OMA.S_mo_431231.main := OMA.Mo431231Proof.main_proved
