import OMAStatements.S_mo_235272

open Set Filter Topology OMA.S_mo_235272

private lemma tendsto_inv_add_one_nnreal :
    Tendsto (fun n : ℕ => (1 : NNReal) / (n + 1 : NNReal)) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (by positivity)]
  have h1 : ε⁻¹ < (n : ℝ) + 1 :=
    lt_of_lt_of_le hN (by exact_mod_cast le_trans hn (Nat.le_succ n))
  have h2 : (1 : ℝ) / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h3 := mul_lt_mul_of_pos_left h1 hε
    rwa [mul_inv_cancel₀ hε.ne'] at h3
  simpa using h2

private lemma tendsto_tsub_inv_nhdsLT {t : NNReal} (ht : 0 < t) :
    Tendsto (fun n : ℕ => t - (1 : NNReal) / (n + 1 : NNReal)) atTop (𝓝[<] t) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n => ?_⟩
  · simpa using tendsto_const_nhds.sub tendsto_inv_add_one_nnreal
  · exact tsub_lt_self ht (by positivity)

private lemma shift_inJ {f : Path} (hf : InJ f) (δ : NNReal) :
    InJ (fun t => f (t - δ)) := by
  have hcont : Continuous (fun s : NNReal => s - δ) := continuous_id.sub continuous_const
  refine ⟨fun t => ?_, fun t ht => ?_⟩
  · exact ContinuousWithinAt.comp (f := fun s : NNReal => s - δ) (hf.1 (t - δ))
      hcont.continuousWithinAt (fun _ hs => tsub_le_tsub_right hs δ)
  · rcases le_or_gt t δ with htδ | hδt
    · refine ⟨f 0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
      rw [tsub_eq_zero_of_le (le_trans (le_of_lt hs) htδ)]
    · obtain ⟨l, hl⟩ := hf.2 (t - δ) (tsub_pos_of_lt hδt)
      refine ⟨l, hl.comp ?_⟩
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
      rcases le_or_gt s δ with hsδ | hδs
      · rw [tsub_eq_zero_of_le hsδ]
        exact tsub_pos_of_lt hδt
      · exact tsub_lt_tsub_right_of_le (le_of_lt hδs) hs

private lemma characterization (f g : Path) (hf : InJ f) (hg : InJ g) :
    AdditionPreservesAt f g ↔
      ∀ t, ContinuousAt (f + g) t → ContinuousAt f t ∧ ContinuousAt g t := by
  constructor
  · intro hadd t₀ hfg
    have hfc : ContinuousAt f t₀ := by
      by_contra hnc
      have ht₀ : 0 < t₀ := by
        rcases eq_or_lt_of_le (zero_le (a := t₀)) with rfl | hpos
        · exfalso
          have h0 : ContinuousWithinAt f (Ici 0) 0 := hf.1 0
          have huniv : Ici (0 : NNReal) = univ := by ext x; simp
          rw [huniv, continuousWithinAt_univ] at h0
          exact hnc h0
        · exact hpos
      obtain ⟨l, hl⟩ := hf.2 t₀ ht₀
      have hl_ne : l ≠ f t₀ := by
        rintro rfl
        apply hnc
        change Tendsto f (𝓝 t₀) (𝓝 (f t₀))
        have hnhds : 𝓝 t₀ = 𝓝[<] t₀ ⊔ 𝓝[≥] t₀ := by
          rw [← nhdsWithin_union, Iio_union_Ici, nhdsWithin_univ]
        rw [hnhds]
        exact hl.sup (hf.1 t₀)
      let u : ℕ → Path := fun n t => f (t - (1 : NNReal) / (n + 1 : NNReal))
      have hu_inJ : ∀ n, InJ (u n) := fun n => shift_inJ hf _
      have hu_conv : Converges u f := by
        intro t hct
        have hsub : Tendsto (fun n : ℕ => t - (1 : NNReal) / (n + 1 : NNReal)) atTop (𝓝 t) := by
          simpa using tendsto_const_nhds.sub tendsto_inv_add_one_nnreal
        exact hct.tendsto.comp hsub
      have hsum : Tendsto (fun n => u n t₀ + g t₀) atTop (𝓝 (f t₀ + g t₀)) :=
        hadd u (fun _ => g) hu_inJ (fun _ => hg) hu_conv (fun _ _ => tendsto_const_nhds) t₀ hfg
      have hlim1 : Tendsto (fun n => u n t₀) atTop (𝓝 (f t₀)) := by
        simpa using hsum.sub (tendsto_const_nhds (x := g t₀))
      have hlim2 : Tendsto (fun n => u n t₀) atTop (𝓝 l) :=
        hl.comp (tendsto_tsub_inv_nhdsLT ht₀)
      exact hl_ne (tendsto_nhds_unique hlim2 hlim1)
    refine ⟨hfc, ?_⟩
    have hgeq : g = fun t => (f + g) t - f t := by
      ext t
      simp
    rw [hgeq]
    exact hfg.sub hfc
  · intro h u v _ _ hu hv t hfg
    obtain ⟨hfc, hgc⟩ := h t hfg
    exact (hu t hfc).add (hv t hgc)

theorem OMA.solution : type_of% @OMA.S_mo_235272.main := by
  refine ⟨?_, characterization⟩
  intro hall
  let f : Path := fun t => if (1 : NNReal) ≤ t then 1 else 0
  let g : Path := -f
  have hf : InJ f := by
    refine ⟨fun t => ?_, fun t ht => ?_⟩
    · rcases le_or_gt (1 : NNReal) t with h1t | ht1
      · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun s hs => ?_) (by simp [f, h1t])
        simp [f, le_trans h1t hs]
      · have hct : ContinuousAt f t := by
          refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [isOpen_Iio.mem_nhds ht1] with s (hs : s < 1)
          simp [f, not_le.mpr hs]
        exact hct.continuousWithinAt
    · rcases le_or_gt t (1 : NNReal) with ht1 | h1t
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        simp [f, not_le.mpr (lt_of_lt_of_le hs ht1)]
      · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
        have hmem : Ioi (1 : NNReal) ∈ 𝓝[<] t := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds h1t)
        filter_upwards [hmem] with s (hs : 1 < s)
        simp [f, le_of_lt hs]
  have hg : InJ g := ⟨fun t => (hf.1 t).neg, fun t ht =>
    let ⟨l, hl⟩ := hf.2 t ht
    ⟨-l, hl.neg⟩⟩
  have hadd : AdditionPreservesAt f g := hall f g hf hg
  have hchar := (characterization f g hf hg).mp hadd
  have hfg_cont : ContinuousAt (f + g) 1 := by
    have hzero : f + g = 0 := add_neg_cancel f
    rw [hzero]
    exact continuousAt_const
  have hf_cont : ContinuousAt f 1 := (hchar 1 hfg_cont).1
  have hseq : Tendsto (fun n : ℕ => (1 : NNReal) - 1 / (n + 1 : NNReal)) atTop (𝓝[<] 1) :=
    tendsto_tsub_inv_nhdsLT zero_lt_one
  have hlim1 : Tendsto (fun n : ℕ => f ((1 : NNReal) - 1 / (n + 1 : NNReal))) atTop (𝓝 1) := by
    have hcomp : Tendsto (fun n : ℕ => f ((1 : NNReal) - 1 / (n + 1 : NNReal))) atTop (𝓝 (f 1)) :=
      hf_cont.tendsto.comp (hseq.mono_right nhdsWithin_le_nhds)
    simpa [f] using hcomp
  have hlim0 : Tendsto (fun n : ℕ => f ((1 : NNReal) - 1 / (n + 1 : NNReal))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun n => ?_
    simp [f]
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim0 hlim1
  norm_num at h01
