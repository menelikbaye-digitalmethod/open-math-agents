import OMAStatements.S_mo_138520

open Set Filter
open scoped Topology

namespace ExitSupermartingale

noncomputable section

theorem before_observation (heads : Bool) {s : ℝ} (hs : s<1) : trajectory heads s = 0 := by
  cases heads <;> simp [trajectory, hs, show s<2 by linarith]

theorem first_exit_exists (heads : Bool) (s a b : ℝ) : (exitSet heads s a b).Nonempty := by
  let u := max s (max 2 (3-a))
  have s_le : s ≤ u := le_max_left _ _
  have two : 2 ≤ u := (le_max_left (2:ℝ) _).trans (le_max_right _ _)
  have far : 3-a ≤ u := (le_max_right (2:ℝ) _).trans (le_max_right _ _)
  refine ⟨u,s_le,Or.inl ?_⟩
  cases heads <;> simp [trajectory, show ¬u<1 by linarith, not_lt.mpr two,
    max_eq_right (show 0≤u-2 by linarith)] <;> linarith

theorem earliest_ge (heads : Bool) (s a b : ℝ) : s ≤ firstExit heads s a b :=
  le_csInf (first_exit_exists heads s a b) fun _ h => h.1

theorem immediate_when_outside (heads : Bool) (s a b : ℝ)
    (out : trajectory heads s ≤ a ∨ b ≤ trajectory heads s) : firstExit heads s a b = s := by
  have B : BddBelow (exitSet heads s a b) := ⟨s, fun _ h => h.1⟩
  exact le_antisymm (csInf_le B ⟨le_rfl,out⟩) (earliest_ge heads s a b)

theorem tail_antitone (heads : Bool) {s t : ℝ} (hs : 1≤s) (hst : s≤t) :
    trajectory heads t ≤ trajectory heads s := by
  cases heads with
  | true =>
    simp only [trajectory, if_true, if_neg (not_lt.mpr hs), if_neg (not_lt.mpr (hs.trans hst))]
    have hm : max (0:ℝ) (s-2) ≤ max 0 (t-2) :=
      max_le_max le_rfl (sub_le_sub_right hst _)
    linarith
  | false =>
    by_cases hs2 : s<2
    · by_cases ht2 : t<2
      · simp [trajectory, hs2, ht2]
      · simp [trajectory, hs2, ht2]; linarith
    · have ht2 : ¬t<2 := not_lt.mpr ((le_of_not_gt hs2).trans hst)
      simp [trajectory, hs2, ht2]; linarith

theorem positive_path_le_one (t : ℝ) : trajectory true t ≤ 1 := by
  by_cases ht : t<1
  · simp [trajectory,ht]
  · simp [trajectory,ht]

theorem negative_exit_le_minus_one (s a b : ℝ)
    (ha : a<0) (hb : 0<b) : trajectory false (firstExit false s a b) ≤ -1 := by
  have when : 2 ≤ firstExit false s a b := by
    apply le_csInf (first_exit_exists false s a b)
    intro t h
    by_contra! ht
    have z : trajectory false t = 0 := by simp [trajectory,ht]
    rcases h.2 with h0 | h0 <;> linarith
  simp [trajectory, not_lt.mpr when]
  linarith

theorem exit_inequality (s a b : ℝ) (heads : Bool) :
    observe s (fun z => trajectory z (firstExit z s a b)) heads ≤ trajectory heads s := by
  by_cases hs : s<1
  · rw [observe, if_pos hs, before_observation heads hs]
    by_cases inside : a<0 ∧ 0<b
    · linarith [positive_path_le_one (firstExit true s a b),
        negative_exit_le_minus_one s a b inside.1 inside.2]
    · have out (z : Bool) : trajectory z s ≤ a ∨ b ≤ trajectory z s := by
        rw [before_observation z hs]
        by_cases ha : a<0
        · exact Or.inr (le_of_not_gt fun hb => inside ⟨ha,hb⟩)
        · exact Or.inl (le_of_not_gt ha)
      rw [immediate_when_outside false s a b (out false),
        immediate_when_outside true s a b (out true),
        before_observation false hs, before_observation true hs]
      norm_num
  · simpa [observe, hs] using tail_antitone heads (le_of_not_gt hs) (earliest_ge heads s a b)

theorem time_one_increases :
    0 = (trajectory false 0+trajectory true 0)/2 ∧
    (trajectory false 1+trajectory true 1)/2 = 1/2 := by
  norm_num [trajectory]

theorem right_left_piece (f : ℝ → ℝ) (hf : Continuous f) (j : ℝ) :
    ∀ t, ContinuousWithinAt (fun s => if s<j then 0 else f s) (Ici t) t ∧
      ∃ l : ℝ, Tendsto (fun s => if s<j then 0 else f s) (𝓝[<] t) (𝓝 l) := by
  intro t
  constructor
  · by_cases h : t<j
    · change Tendsto (fun s => if s<j then 0 else f s) (𝓝[Ici t] t)
        (𝓝 (if t<j then 0 else f t))
      rw [if_pos h]
      apply tendsto_const_nhds.congr'
      have ev : ∀ᶠ s in 𝓝[Ici t] t, s<j :=
        nhdsWithin_le_nhds (Iio_mem_nhds h)
      filter_upwards [ev] with s hs using (if_pos hs).symm
    · change Tendsto (fun s => if s<j then 0 else f s) (𝓝[Ici t] t)
        (𝓝 (if t<j then 0 else f t))
      rw [if_neg h]
      apply (hf.continuousAt.continuousWithinAt (s := Ici t)).tendsto.congr'
      filter_upwards [self_mem_nhdsWithin] with s (hts : t≤s)
        using (if_neg (not_lt.mpr ((le_of_not_gt h).trans hts))).symm
  · by_cases h : t≤j
    · refine ⟨0,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hst : s<t)
        using (if_pos (hst.trans_le h)).symm
    · refine ⟨f t,(hf.continuousAt.continuousWithinAt (s := Iio t)).tendsto.congr' ?_⟩
      have ev : ∀ᶠ s in 𝓝[<] t, j<s :=
        nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge h))
      filter_upwards [ev] with s hs using (if_neg (not_lt.mpr hs.le)).symm

theorem trajectory_cadlag (heads : Bool) (t : ℝ) :
    ContinuousWithinAt (trajectory heads) (Ici t) t ∧
      ∃ l : ℝ, Tendsto (trajectory heads) (𝓝[<] t) (𝓝 l) := by
  cases heads
  · have hc : Continuous (fun s : ℝ => 1-s) := continuous_const.sub continuous_id
    have same : trajectory false = (fun s : ℝ => if s<2 then 0 else 1-s) := rfl
    rw [same]
    exact right_left_piece _ hc 2 t
  · have hc : Continuous (fun s : ℝ => 1-max 0 (s-2)) :=
      continuous_const.sub (continuous_const.max (continuous_id.sub continuous_const))
    have same : trajectory true = (fun s : ℝ => if s<1 then 0 else 1-max 0 (s-2)) := rfl
    rw [same]
    exact right_left_piece _ hc 1 t

theorem first_exit_isLeast (heads : Bool) (s a b : ℝ) :
    IsLeast (exitSet heads s a b) (firstExit heads s a b) := by
  let S := exitSet heads s a b
  let u := firstExit heads s a b
  have B : BddBelow S := ⟨s, fun _ h => h.1⟩
  have minimal (t : ℝ) (h : t∈S) : u ≤ t := csInf_le B h
  refine ⟨⟨earliest_ge heads s a b, ?_⟩, fun _ h => minimal _ h⟩
  have reg : ContinuousWithinAt (trajectory heads) S u :=
    (trajectory_cadlag heads u).1.mono (fun t ht => minimal t ht)
  have ucl : u∈closure S := csInf_mem_closure (first_exit_exists heads s a b) B
  have H : trajectory heads u ∈ closure (Iic a ∪ Ici b) :=
    reg.mem_closure ucl (fun t ht => ht.2)
  rw [(isClosed_Iic.union isClosed_Ici).closure_eq] at H
  exact H


end

end ExitSupermartingale

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ExitSupermartingale

noncomputable section

instance : IsProbabilityMeasure fairCoin := by
  constructor
  change (1/2 : ℝ≥0∞) * ((Measure.dirac false + Measure.dirac true) (univ : Set Bool)) = 1
  rw [Measure.add_apply _ _ _, Measure.dirac_apply_of_mem (mem_univ _),
    Measure.dirac_apply_of_mem (mem_univ _)]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem natural_equals_observation (s : ℝ) : naturalObservation s = observation s := by
  by_cases hs : s<1
  · rw [observation, if_pos hs]
    apply bot_unique
    apply iSup_le
    intro t
    have heq : (fun h : Bool => trajectory h t) = fun _ => 0 := by
      funext h
      exact before_observation h (t.property.trans_lt hs)
    rw [heq, MeasurableSpace.comap_const]
  · rw [observation, if_neg hs]
    apply top_unique
    let f := fun h : Bool => trajectory h 1
    have inj : Function.Injective f := by
      intro a b he
      cases a <;> cases b <;> norm_num [f,trajectory] at *
    have full : MeasurableSpace.comap f (borel ℝ) = ⊤ := by
      apply top_unique
      intro S _
      refine ⟨f '' S, (S.toFinite.image f).measurableSet, ?_⟩
      exact Set.preimage_image_eq _ inj
    change ⊤ ≤ ⨆ t : Iic s, MeasurableSpace.comap (fun h : Bool => trajectory h t) (borel ℝ)
    rw [← full]
    exact le_iSup (fun t : Iic s => MeasurableSpace.comap (fun h : Bool => trajectory h t) (borel ℝ))
      (⟨1,le_of_not_gt hs⟩ : Iic s)

theorem strongly_measurable_coin (f : Bool → ℝ) : StronglyMeasurable f :=
  Measurable.of_discrete.stronglyMeasurable

theorem fair_integral (f : Bool → ℝ) : (∫ b, f b ∂fairCoin) = (f false+f true)/2 := by
  have iF : Integrable f (Measure.dirac false) :=
    integrable_dirac (by simp)
  have iT : Integrable f (Measure.dirac true) :=
    integrable_dirac (by simp)
  rw [fairCoin, integral_smul_measure, integral_add_measure iF iT, integral_dirac, integral_dirac]
  norm_num [smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem conditional_is_observation (s : ℝ) (f : Bool → ℝ) :
    fairCoin[f|observation s] = observe s f := by
  by_cases hs : s<1
  · rw [observation, if_pos hs, condExp_bot, fair_integral]
    funext b
    simp [observe, hs]
  · have full : observation s = (inferInstance : MeasurableSpace Bool) := by
      change observation s = ⊤
      exact if_neg hs
    rw [full, condExp_of_stronglyMeasurable le_rfl (strongly_measurable_coin f)]
    · funext b
      simp [observe, hs]
    · have bounded (b : Bool) : ‖f b‖ ≤ ‖f false‖ + ‖f true‖ := by
        cases b <;> simp
      exact Integrable.of_bound (strongly_measurable_coin f).aestronglyMeasurable _ (ae_of_all _ bounded)

theorem conditional_exit (s a b : ℝ) :
    fairCoin[(fun h => trajectory h (firstExit h s a b))|observation s] ≤ᵐ[fairCoin]
      fun h => trajectory h s := by
  rw [conditional_is_observation]
  exact ae_of_all _ (exit_inequality s a b)

theorem natural_conditional_exit (s a b : ℝ) :
    fairCoin[(fun h => trajectory h (firstExit h s a b))|naturalObservation s] ≤ᵐ[fairCoin]
      fun h => trajectory h s := by
  rw [natural_equals_observation]
  exact conditional_exit s a b

theorem expectations : (∫ b, trajectory b 0 ∂fairCoin) = 0 ∧
     (∫ b, trajectory b 1 ∂fairCoin) = 1/2 := by
  rw [fair_integral, fair_integral]
  exact ⟨time_one_increases.1.symm,time_one_increases.2⟩

theorem finite_time_localization_fails (σ : ℕ → Bool → ℝ)
    (large : ∀ b, Tendsto (fun n => σ n b) atTop atTop) :
    ∃ n, (∫ b, trajectory b (min 0 (σ n b)) ∂fairCoin) <
      ∫ b, trajectory b (min 1 (σ n b)) ∂fairCoin := by
  have both : ∀ᶠ n in atTop, 1 ≤ σ n false ∧ 1 ≤ σ n true :=
    (((tendsto_atTop.1 (large false)) 1)).and (((tendsto_atTop.1 (large true)) 1))
  obtain ⟨n,hn⟩ := both.exists
  have h (b : Bool) : 1 ≤ σ n b := by
    cases b
    · exact hn.1
    · exact hn.2
  have h0 : (fun b => trajectory b (min 0 (σ n b))) = (fun b => trajectory b 0) := by
    funext b
    rw [min_eq_left ((by norm_num : (0:ℝ)≤1).trans (h b))]
  have h1 : (fun b => trajectory b (min 1 (σ n b))) = (fun b => trajectory b 1) := by
    funext b
    rw [min_eq_left (h b)]
  refine ⟨n,?_⟩
  rw [h0,h1,expectations.1,expectations.2]
  norm_num


end

end ExitSupermartingale

namespace SpatialExit

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

theorem shift_start_preserves_exit (x : ℝ → ℝ) (a b s u : ℝ) (hExit : IsExit x a b s u)
    (hInside : x s ∈ Ioo a b) (round : ℕ → ℝ) (hRound : Tendsto round atTop (𝓝 s))
    (hAfter : ∀ k, s ≤ round k) :
    ∀ᶠ k in atTop, IsExit x a b (round k) u ∧ x (round k) ∈ Ioo a b := by
  have hs : s < u := lt_of_le_of_ne hExit.1 (fun h => hExit.2.1 (h ▸ hInside))
  filter_upwards [hRound.eventually (Iio_mem_nhds hs)] with k hk
  have hBefore : round k < u := hk
  exact ⟨⟨hBefore.le, hExit.2.1, fun t ht => hExit.2.2 t ⟨(hAfter k).trans ht.1, ht.2⟩⟩,
    hExit.2.2 (round k) ⟨hAfter k, hBefore⟩⟩

theorem continuous_exit_value (x : ℝ → ℝ) (hx : Continuous x) (a b s u : ℝ)
    (hExit : IsExit x a b s u) (hInside : x s ∈ Ioo a b) :
    x u ∈ Icc a b ∧ (x u = a ∨ x u = b) := by
  have hs : s < u := lt_of_le_of_ne hExit.1 (fun h => hExit.2.1 (h ▸ hInside))
  have hClosure : u ∈ closure (Ico s u) := by
    rw [closure_Ico hs.ne]
    exact ⟨hs.le, le_rfl⟩
  have hSub : Ico s u ⊆ x ⁻¹' Icc a b := fun t ht => Ioo_subset_Icc_self (hExit.2.2 t ht)
  have hClosed : IsClosed (x ⁻¹' Icc a b) := isClosed_Icc.preimage hx
  have hEnd : x u ∈ Icc a b := (hClosed.closure_subset_iff.2 hSub) hClosure
  refine ⟨hEnd, ?_⟩
  by_contra! hAway
  apply hExit.2.1
  exact ⟨lt_of_le_of_ne hEnd.1 (Ne.symm hAway.1), lt_of_le_of_ne hEnd.2 hAway.2⟩

theorem exit_grid_error (x : ℝ → ℝ) (a b s t u δ : ℝ) (hExit : IsExit x a b s u)
    (hStart : s ≤ t) (hEnd : t ≤ u) (hBoundary : x u ∈ Icc a b)
    (hWidth : b - a ≤ δ) : |x u - x t| ≤ δ := by
  have hx : x t ∈ Icc a b := by
    rcases hEnd.eq_or_lt with h | h
    · exact h.symm ▸ hBoundary
    · exact Ioo_subset_Icc_self (hExit.2.2 t ⟨hStart, h⟩)
  exact abs_le.2 ⟨by linarith [hBoundary.1, hx.2], by linarith [hBoundary.2, hx.1]⟩

theorem finite_grid_crossings (x : ℝ → ℝ) (s t ε : ℝ) (hε : 0 < ε)
    (hx : ContinuousOn x (Icc s t)) (clock : ℕ → ℝ) (hClock : Monotone clock)
    (hStep : ∀ k, ε ≤ |x (clock (k + 1)) - x (clock k)|) :
    ¬ ∀ k, clock k ∈ Icc s t := by
  intro hTime
  have hUniform := isCompact_Icc.uniformContinuousOn_of_continuous hx
  obtain ⟨η, hη, hSmall⟩ := Metric.uniformContinuousOn_iff.1 hUniform ε hε
  have hGap (k : ℕ) : η ≤ clock (k + 1) - clock k := by
    by_contra! h
    have hMono : 0 ≤ clock (k + 1) - clock k := sub_nonneg.mpr (hClock (Nat.le_succ k))
    have hDist : dist (clock (k + 1)) (clock k) < η := by simpa [Real.dist_eq, abs_of_nonneg hMono] using h
    have hClose : dist (x (clock (k + 1))) (x (clock k)) < ε :=
      hSmall _ (hTime _) _ (hTime _) hDist
    exact (not_lt_of_ge (hStep k)) (by simpa [Real.dist_eq] using hClose)
  have hLine (k : ℕ) : clock 0 + (k : ℝ) * η ≤ clock k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [hGap k]
  obtain ⟨k, hk⟩ := exists_nat_gt ((t - clock 0) / η)
  have hk' := (div_lt_iff₀ hη).1 hk
  linarith [hLine k, (hTime k).2]

theorem mean_transfer_of_uniform_exit_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f g : Ω → ℝ) (hg : Integrable g μ)
    (hApprox : ∀ δ : ℝ, 0 < δ → ∃ h : Ω → ℝ, Integrable h μ ∧
      (∀ᵐ ω ∂μ, |g ω - h ω| ≤ δ) ∧ (∫ ω, h ω ∂μ) ≤ ∫ ω, f ω ∂μ) :
    (∫ ω, g ω ∂μ) ≤ ∫ ω, f ω ∂μ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let m := μ.real univ
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let δ := ε / (m + 1)
  have hd : 0 < δ := div_pos hε (by linarith)
  obtain ⟨h, hh, hClose, hMean⟩ := hApprox δ hd
  have hLE : ∀ᵐ ω ∂μ, g ω ≤ h ω + δ := by
    filter_upwards [hClose] with ω hω
    linarith [(abs_le.mp hω).2]
  have hInt := integral_mono_ae hg (hh.add (integrable_const δ)) hLE
  change (∫ ω, g ω ∂μ) ≤ ∫ ω, h ω + δ ∂μ at hInt
  rw [integral_add hh (integrable_const δ), integral_const, smul_eq_mul] at hInt
  have hProd : m * δ ≤ ε := by
    have hEq : δ * (m + 1) = ε := div_mul_cancel₀ ε (by linarith)
    nlinarith
  change (∫ ω, g ω ∂μ) ≤ (∫ ω, h ω ∂μ) + m * δ at hInt
  linarith

end

end SpatialExit

namespace SpatialExit

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

theorem expected_at_ladder_stop {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : ℕ → Ω → ℝ) (N : Ω → ℕ) (hN : Measurable N)
    (hY : ∀ k, Integrable (Y k) μ) (B : Ω → ℝ) (hB : Integrable B μ)
    (hBound : ∀ k ω, |Y k ω| ≤ B ω)
    (hStep : ∀ k, (∫ ω in {ω | k < N ω}, Y (k + 1) ω ∂μ) ≤
      ∫ ω in {ω | k < N ω}, Y k ω ∂μ) :
    (∫ ω, Y (N ω) ω ∂μ) ≤ ∫ ω, Y 0 ω ∂μ := by
  let Z (k : ℕ) (ω : Ω) := Y (min k (N ω)) ω
  let D (k : ℕ) : Set Ω := {ω | k < N ω}
  have hD (k : ℕ) : MeasurableSet (D k) := measurableSet_lt measurable_const hN
  have hZero : Z 0 = Y 0 := by
    funext ω
    simp [Z]
  have hPiece (k : ℕ) : Z (k + 1) = (D k).piecewise (Y (k + 1)) (Z k) := by
    funext ω
    by_cases hk : k < N ω
    · have hm : min (k + 1) (N ω) = k + 1 := min_eq_left (Nat.succ_le_of_lt hk)
      simp only [Z, D, Set.piecewise, Set.mem_ofPred_eq, if_pos hk, hm]
    · have hle : N ω ≤ k := le_of_not_gt hk
      simp [Z, D, hk, min_eq_right hle, min_eq_right (hle.trans (Nat.le_succ k))]
  have hInt (k : ℕ) : Integrable (Z k) μ := by
    induction k with
    | zero => exact hZero.symm ▸ hY 0
    | succ k ih =>
      rw [hPiece]
      exact Integrable.piecewise (hD k) (hY (k + 1)).integrableOn ih.integrableOn
  have hDiff (k : ℕ) : (fun ω => Z (k + 1) ω - Z k ω) =
      (D k).indicator (fun ω => Y (k + 1) ω - Y k ω) := by
    funext ω
    by_cases hk : k < N ω
    · have hm : min (k + 1) (N ω) = k + 1 := min_eq_left (Nat.succ_le_of_lt hk)
      simp only [Z, D, Set.indicator, Set.mem_ofPred_eq, if_pos hk, hm, min_eq_left hk.le]
    · have hle : N ω ≤ k := le_of_not_gt hk
      simp [Z, D, hk, min_eq_right hle, min_eq_right (hle.trans (Nat.le_succ k))]
  have hZmono (k : ℕ) : (∫ ω, Z (k + 1) ω ∂μ) ≤ ∫ ω, Z k ω ∂μ := by
    apply sub_nonpos.mp
    rw [← integral_sub (hInt (k + 1)) (hInt k), hDiff, integral_indicator (hD k),
      integral_sub (hY (k + 1)).integrableOn (hY k).integrableOn]
    exact sub_nonpos.mpr (hStep k)
  have hZmean (k : ℕ) : (∫ ω, Z k ω ∂μ) ≤ ∫ ω, Y 0 ω ∂μ := by
    induction k with
    | zero => rw [hZero]
    | succ k ih => exact (hZmono k).trans ih
  have hNorm (k : ℕ) : ∀ᵐ ω ∂μ, ‖Z k ω‖ ≤ B ω :=
    ae_of_all μ (fun ω => by simpa only [Real.norm_eq_abs] using hBound (min k (N ω)) ω)
  have hLimit : ∀ᵐ ω ∂μ, Tendsto (fun k => Z k ω) atTop (𝓝 (Y (N ω) ω)) := by
    apply ae_of_all
    intro ω
    apply tendsto_nhds_of_eventually_eq
    exact eventually_atTop.2 ⟨N ω, fun k hk => by simp [Z, min_eq_right hk]⟩
  have hConv := tendsto_integral_of_dominated_convergence B
    (fun k => (hInt k).aestronglyMeasurable) hB hNorm hLimit
  exact le_of_tendsto hConv (Eventually.of_forall hZmean)

end

end SpatialExit

namespace SpatialExit

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

theorem first_exit_unique (x : ℝ → ℝ) (a b start u v : ℝ)
    (hu : IsExit x a b start u) (hv : IsExit x a b start v) : u = v := by
  apply le_antisymm
  · by_contra! h
    exact hv.2.1 (hu.2.2 v ⟨hv.1, h⟩)
  · by_contra! h
    exact hu.2.1 (hv.2.2 u ⟨hu.1, h⟩)

private theorem abs_interval_le (a b y : ℝ) (hy : y ∈ Icc a b) :
    |y| ≤ |a| + |b| := by
  exact abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b, hy.1],
    by linarith [le_abs_self b, abs_nonneg a, hy.2]⟩

theorem transfer_rounded_exit_inequality {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X : ℝ → Ω → ℝ) (a b : ℝ) (S U : Ω → ℝ)
    (roundStart roundExit : ℕ → Ω → ℝ)
    (hPath : ∀ᵐ ω ∂μ,
      Continuous (fun t => X t ω) ∧ X (S ω) ω ∈ Ioo a b ∧
      IsExit (fun t => X t ω) a b (S ω) (U ω) ∧
      Tendsto (fun k => roundStart k ω) atTop (𝓝 (S ω)) ∧
      (∀ k, S ω ≤ roundStart k ω) ∧
      ∀ k, IsExit (fun t => X t ω) a b (roundStart k ω) (roundExit k ω))
    (hStartMeas : ∀ k,
      AEStronglyMeasurable (fun ω => insideValue a b (X (roundStart k ω) ω) (X (roundStart k ω) ω)) μ)
    (hExitMeas : ∀ k,
      AEStronglyMeasurable (fun ω => insideValue a b (X (roundStart k ω) ω) (X (roundExit k ω) ω)) μ)
    (hMeans : ∀ k, (∫ ω, insideValue a b (X (roundStart k ω) ω) (X (roundExit k ω) ω) ∂μ) ≤
      ∫ ω, insideValue a b (X (roundStart k ω) ω) (X (roundStart k ω) ω) ∂μ) :
    (∫ ω, X (U ω) ω ∂μ) ≤ ∫ ω, X (S ω) ω ∂μ := by
  classical
  let f (k : ℕ) (ω : Ω) := insideValue a b (X (roundStart k ω) ω) (X (roundExit k ω) ω)
  let g (k : ℕ) (ω : Ω) := insideValue a b (X (roundStart k ω) ω) (X (roundStart k ω) ω)
  have hfBound (k : ℕ) : ∀ᵐ ω ∂μ, ‖f k ω‖ ≤ |a| + |b| := by
    filter_upwards [hPath] with ω hω
    by_cases hk : X (roundStart k ω) ω ∈ Ioo a b
    · have he := (continuous_exit_value (fun t => X t ω) hω.1 a b
        (roundStart k ω) (roundExit k ω) (hω.2.2.2.2.2 k) hk).1
      simpa only [f, insideValue, if_pos hk, Real.norm_eq_abs] using abs_interval_le a b _ he
    · simpa only [f, insideValue, if_neg hk, norm_zero] using
        add_nonneg (abs_nonneg a) (abs_nonneg b)
  have hgBound (k : ℕ) : ∀ᵐ ω ∂μ, ‖g k ω‖ ≤ |a| + |b| := by
    filter_upwards [hPath] with ω _
    by_cases hk : X (roundStart k ω) ω ∈ Ioo a b
    · simpa only [g, insideValue, if_pos hk, Real.norm_eq_abs] using
        abs_interval_le a b _ (Ioo_subset_Icc_self hk)
    · simpa only [g, insideValue, if_neg hk, norm_zero] using
        add_nonneg (abs_nonneg a) (abs_nonneg b)
  have hStable (ω : Ω) (hp : X (S ω) ω ∈ Ioo a b)
      (he : IsExit (fun t => X t ω) a b (S ω) (U ω))
      (ht : Tendsto (fun k => roundStart k ω) atTop (𝓝 (S ω))) (ha : ∀ k, S ω ≤ roundStart k ω) :
      ∀ᶠ k in atTop,
        IsExit (fun t => X t ω) a b (roundStart k ω) (U ω) ∧
          X (roundStart k ω) ω ∈ Ioo a b :=
    shift_start_preserves_exit (fun t => X t ω) a b (S ω) (U ω) he hp _ ht ha
  have hfLimit : ∀ᵐ ω ∂μ, Tendsto (fun k => f k ω) atTop (𝓝 (X (U ω) ω)) := by
    filter_upwards [hPath] with ω hω
    apply tendsto_nhds_of_eventually_eq
    obtain ⟨_, hInside, hExit, hRound, hAfter, hNext⟩ := hω
    filter_upwards [hStable ω hInside hExit hRound hAfter] with k hk
    have hEq := first_exit_unique (fun t => X t ω) a b (roundStart k ω)
      (roundExit k ω) (U ω) (hNext k) hk.1
    simp only [f, insideValue, if_pos hk.2, hEq]
  have hgLimit : ∀ᵐ ω ∂μ, Tendsto (fun k => g k ω) atTop (𝓝 (X (S ω) ω)) := by
    filter_upwards [hPath] with ω hω
    obtain ⟨hCont, hInside, hExit, hRound, hAfter, _⟩ := hω
    have hConv := (hCont.continuousAt (x := S ω)).tendsto.comp hRound
    apply hConv.congr'
    filter_upwards [hStable ω hInside hExit hRound hAfter] with k hk
    simp only [g, insideValue, if_pos hk.2, Function.comp_apply]
  have hf := tendsto_integral_of_dominated_convergence (fun _ => |a| + |b|)
    hExitMeas (integrable_const _) hfBound hfLimit
  have hg := tendsto_integral_of_dominated_convergence (fun _ => |a| + |b|)
    hStartMeas (integrable_const _) hgBound hgLimit
  exact le_of_tendsto_of_tendsto' hf hg hMeans

end

end SpatialExit

open ExitSupermartingale SpatialExit in
theorem OMA.solution : type_of% @OMA.S_mo_138520.main :=
  ⟨trajectory_cadlag, first_exit_isLeast, natural_conditional_exit,
    finite_time_localization_fails, shift_start_preserves_exit, continuous_exit_value,
    exit_grid_error, finite_grid_crossings,
    fun Ω _ => @mean_transfer_of_uniform_exit_error Ω _,
    fun Ω _ => @expected_at_ladder_stop Ω _,
    fun Ω _ => @transfer_rounded_exit_inequality Ω _⟩
