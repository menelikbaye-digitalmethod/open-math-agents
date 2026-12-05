import OMAStatements.S_mo_172962

namespace OMA.S_mo_172962

open Set MeasureTheory
open scoped ENNReal BigOperators

private theorem square_compact (D : ℝ) : IsCompact (square D) := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  have hc : IsCompact (Set.univ.pi (fun _ : Fin 2 => Icc (0 : ℝ) D)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have he : e.symm '' (Set.univ.pi (fun _ : Fin 2 => Icc (0 : ℝ) D)) = square D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_univ_pi.mp hy
    · intro hx
      exact ⟨e x, mem_univ_pi.mpr hx, e.symm_apply_apply x⟩
  rw [← he]
  exact hc.image e.symm.continuous

private theorem admissible_compact (D T : ℝ) :
    IsCompact {γ : Path D T | admissible γ} := by
  have : CompactSpace (square D) := isCompact_iff_compactSpace.mp (square_compact D)
  apply BoundedContinuousFunction.arzela_ascoli₁
  · have hf : Continuous (fun γ : Path D T => (γ : Time T → square D)) :=
      BoundedContinuousFunction.continuous_coe
    exact (isClosed_setOfPred_lipschitzWith (α := Time T) (β := square D) 1).preimage hf
  · intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun u hu γ => ?_⟩
    have hγ := γ.property.dist_le_mul t u
    rw [NNReal.coe_one, one_mul] at hγ
    exact hγ.trans_lt (by simpa [dist_comm] using hu)

private theorem feasible_closed {N : ℕ} (D T d : ℝ) (s : Finset (Fin N)) :
    IsClosed {x : Fin N → Point | feasible D T d x s} := by
  let Routes := {γ : Path D T | admissible γ}
  have : CompactSpace Routes := isCompact_iff_compactSpace.mp (admissible_compact D T)
  have : CompactSpace (Time T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Visit (i : Fin N) : Set ((Fin N → Point) × Routes) :=
    Prod.fst '' {z : ((Fin N → Point) × Routes) × Time T |
      dist (z.1.1 i) ((z.1.2.val z.2).val) ≤ d}
  have hv (i : Fin N) : IsClosed (Visit i) := by
    apply isClosedMap_fst_of_compactSpace
    have hx : Continuous (fun z : ((Fin N → Point) × Routes) × Time T => z.1.1 i) :=
      (continuous_apply i).comp (continuous_fst.comp continuous_fst)
    have hγ : Continuous (fun z : ((Fin N → Point) × Routes) × Time T =>
        (z.1.2.val z.2).val) :=
      continuous_subtype_val.comp <| Continuous.eval
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)) continuous_snd
    exact isClosed_le (hx.dist hγ) continuous_const
  have he : {x : Fin N → Point | feasible D T d x s} =
      Prod.fst '' (⋂ i ∈ s, Visit i) := by
    ext x
    constructor
    · rintro ⟨γ, hγ, h⟩
      refine ⟨(x, ⟨γ, hγ⟩), mem_iInter.2 fun i => mem_iInter.2 fun hi => ?_, rfl⟩
      obtain ⟨t, ht⟩ := h i hi
      exact ⟨((x, ⟨γ, hγ⟩), t), ht, rfl⟩
    · rintro ⟨⟨y, γ⟩, hy, rfl⟩
      refine ⟨γ.val, γ.property, fun i hi => ?_⟩
      have hi' := mem_iInter.1 (mem_iInter.1 hy i) hi
      change (y, γ) ∈ Visit i at hi'
      rcases hi' with ⟨⟨⟨w, η⟩, t⟩, ht, hEq⟩
      change (w, η) = (y, γ) at hEq
      cases hEq
      exact ⟨t, ht⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_iInter fun i => isClosed_iInter fun _ => hv i)

private theorem optimal_measurable {N : ℕ} (D T d : ℝ) :
    Measurable (optimalCoverage (N := N) D T d) := by
  classical
  let S := (Finset.univ : Finset (Fin N)).powerset
  have hS : S.Nonempty := ⟨∅, by simp [S]⟩
  let f (s : Finset (Fin N)) (x : Fin N → Point) : ℕ :=
    if feasible D T d x s then s.card else 0
  have he : optimalCoverage (N := N) D T d = S.sup' hS f := by
    ext x
    rw [Finset.sup'_eq_sup]
    simpa only [Finset.sup_apply] using (show optimalCoverage D T d x = S.sup (fun s => f s x) from rfl)
  rw [he]
  apply Finset.measurable_sup' hS
  intro s _
  exact Measurable.ite (feasible_closed D T d s).measurableSet measurable_const measurable_const

private theorem optimal_le {N : ℕ} {D T d : ℝ} {x : Fin N → Point} {n : ℕ}
    (h : ∀ s, feasible D T d x s → s.card ≤ n) : optimalCoverage D T d x ≤ n := by
  classical
  unfold optimalCoverage
  exact Finset.sup_le fun s _ => by
    split_ifs with hs
    · exact h s hs
    · exact Nat.zero_le _

private theorem optimal_le_nodes {N : ℕ} (D T d : ℝ) (x : Fin N → Point) :
    optimalCoverage D T d x ≤ N :=
  optimal_le fun s _ => (Finset.card_le_univ s).trans_eq (Fintype.card_fin N)

private theorem coordProbability (D : ℝ) (hD : 0 < D) :
    IsProbabilityMeasure (uniformCoord D) := by
  constructor
  simp only [uniformCoord, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero]
  exact ENNReal.inv_mul_cancel (by simp [hD]) ENNReal.ofReal_ne_top

private theorem toLp_measurable : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → Point) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable

private theorem nodeProbability (D : ℝ) (hD : 0 < D) :
    IsProbabilityMeasure (uniformNode D) := by
  have := coordProbability D hD
  constructor
  rw [uniformNode, Measure.map_apply toLp_measurable MeasurableSet.univ, preimage_univ,
    measure_univ]

private def box {m : ℕ} (h r : ℝ) (g : Fin 2 → Fin (m + 1)) : Set Point :=
  {x | ∀ i, x i ∈ Icc ((g i : ℕ) * h - r) ((g i : ℕ) * h + r)}

private theorem box_measurable {m : ℕ} (h r : ℝ) (g : Fin 2 → Fin (m + 1)) :
    MeasurableSet (box h r g) := by
  have he : box h r g = ⋂ i : Fin 2, (fun x : Point => x i) ⁻¹'
      Icc ((g i : ℕ) * h - r) ((g i : ℕ) * h + r) := by
    ext x
    simp [box]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable

private theorem box_probability {m : ℕ} (D h r : ℝ) (hD : 0 < D)
    (g : Fin 2 → Fin (m + 1)) :
    uniformNode D (box h r g) ≤ (ENNReal.ofReal (2 * r) / ENNReal.ofReal D) ^ 2 := by
  have := coordProbability D hD
  let I (i : Fin 2) := Icc ((g i : ℕ) * h - r) ((g i : ℕ) * h + r)
  have he : (WithLp.toLp 2 : (Fin 2 → ℝ) → Point) ⁻¹' box h r g = Set.univ.pi I := by
    ext x
    simp only [mem_preimage, mem_univ_pi, box, mem_ofPred_eq, I]
  rw [uniformNode, Measure.map_apply toLp_measurable (box_measurable h r g), he, Measure.pi_pi]
  calc
    _ ≤ ∏ _i : Fin 2, (ENNReal.ofReal (2 * r) / ENNReal.ofReal D) := by
      apply Finset.prod_le_prod'
      intro i _
      change uniformCoord D (I i) ≤ _
      simp only [uniformCoord, Measure.smul_apply, smul_eq_mul, div_eq_mul_inv]
      rw [mul_comm (ENNReal.ofReal (2 * r))]
      gcongr
      calc
        volume.restrict (Icc 0 D) (I i) ≤ volume (I i) :=
          Measure.restrict_le_self _
        _ = ENNReal.ofReal (2 * r) := by
          rw [Real.volume_Icc]
          congr 1
          ring
    _ = _ := by simp

private noncomputable def occupants {N : ℕ} (x : Fin N → Point) (B : Set Point) : Finset (Fin N) :=
  open Classical in
  Finset.univ.filter fun i => x i ∈ B

private def overfull (N m k : ℕ) (h r : ℝ) : Set (Fin N → Point) :=
  ⋃ g : Fin 2 → Fin (m + 1),
    ⋃ s ∈ (Finset.univ : Finset (Fin N)).powersetCard (k + 1),
      (s : Set (Fin N)).pi (fun _ => box h r g)

private theorem overfull_measurable (N m k : ℕ) (h r : ℝ) :
    MeasurableSet (overfull N m k h r) := by
  unfold overfull
  refine MeasurableSet.iUnion fun g => Finset.measurableSet_biUnion _ fun s _ => ?_
  exact MeasurableSet.pi (s : Set (Fin N)).to_countable fun _ _ => box_measurable h r g

private theorem overfull_probability (N m k : ℕ) (D h r : ℝ) (hD : 0 < D) :
    placement N D (overfull N m k h r) ≤
      (↑((m + 1) ^ 2 * N.choose (k + 1) : ℕ) : ℝ≥0∞) *
      ((ENNReal.ofReal (2 * r) / ENNReal.ofReal D) ^ 2) ^ (k + 1) := by
  classical
  have := nodeProbability D hD
  let q := (ENNReal.ofReal (2 * r) / ENNReal.ofReal D) ^ 2
  let S := (Finset.univ : Finset (Fin N)).powersetCard (k + 1)
  have hS : S.card = N.choose (k + 1) := by simp [S]
  unfold overfull
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _g : Fin 2 → Fin (m + 1), (↑(S.card) : ℝ≥0∞) * q ^ (k + 1) := by
      apply Finset.sum_le_sum
      intro g _
      refine (measure_biUnion_finset_le S _).trans ?_
      calc
        _ ≤ ∑ _s ∈ S, q ^ (k + 1) := by
          apply Finset.sum_le_sum
          intro s hs
          have hsc : s.card = k + 1 := (Finset.mem_powersetCard.mp hs).2
          rw [placement, Measure.pi_pi_finset, Finset.prod_const, hsc]
          exact pow_le_pow_left' (box_probability D h r hD g) _
        _ = _ := by simp
    _ = _ := by
      simp [hS, q, mul_assoc]

private theorem occupants_le {N m k : ℕ} {h r : ℝ} {x : Fin N → Point}
    (hx : x ∉ overfull N m k h r) (g : Fin 2 → Fin (m + 1)) :
    (occupants x (box h r g)).card ≤ k := by
  classical
  by_contra! h
  obtain ⟨s, hsub, hc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
  apply hx
  refine mem_iUnion.2 ⟨g, mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨?_, ?_⟩⟩⟩
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩
  · intro i hi
    exact (Finset.mem_filter.mp (hsub hi)).2

private theorem floor_step {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) :
    0 ≤ a - (⌊a / h⌋₊ : ℝ) * h ∧ a - (⌊a / h⌋₊ : ℝ) * h < h := by
  constructor
  · exact sub_nonneg.mpr <| (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ha hh.le))
  · have hlt := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (a / h))
    linarith [add_mul (⌊a / h⌋₊ : ℝ) 1 h]

private theorem feasible_card_le_of_occupants_le {N m k : ℕ} {D T d h : ℝ}
    (hh : 0 < h) (hmul : (m : ℝ) * h = D) (hT : 0 ≤ T)
    {x : Fin N → Point} {s : Finset (Fin N)} (hs : feasible D T d x s)
    (hbox : ∀ g : Fin 2 → Fin (m + 1), (occupants x (box h (d + 2 * h) g)).card ≤ k) :
    s.card ≤ (⌊T / h⌋₊ + 1) * k := by
  classical
  obtain ⟨γ, hγ, hv⟩ := hs
  let K := ⌊T / h⌋₊ + 1
  have hsample (j : Fin K) : (j : ℝ) * h ≤ T := by
    have hj : (j : ℕ) ≤ ⌊T / h⌋₊ := Nat.le_of_lt_succ j.isLt
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh.le).trans
      ((le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hT hh.le)))
  let sample (j : Fin K) : Time T := ⟨(j : ℝ) * h, mul_nonneg (Nat.cast_nonneg _) hh.le, hsample j⟩
  let g (j : Fin K) (a : Fin 2) : Fin (m + 1) :=
    ⟨⌊(γ (sample j)).val a / h⌋₊, Nat.lt_succ_of_le <| Nat.floor_le_of_le <|
      (div_le_iff₀ hh).mpr (by rw [hmul]; exact ((γ (sample j)).property a).2)⟩
  let B (j : Fin K) := occupants x (box h (d + 2 * h) (g j))
  have hsub : s ⊆ (Finset.univ : Finset (Fin K)).biUnion B := by
    intro i hi
    obtain ⟨t, ht⟩ := hv i hi
    let j : Fin K := ⟨⌊(t : ℝ) / h⌋₊,
      Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right t.property.2 hh.le))⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have htimeBounds := floor_step t.property.1 hh
    have htime : dist t (sample j) ≤ h := by
      change dist (t : ℝ) ((⌊(t : ℝ) / h⌋₊ : ℝ) * h) ≤ h
      rw [Real.dist_eq, abs_of_nonneg htimeBounds.1]
      exact htimeBounds.2.le
    have hmove : dist (γ t).val (γ (sample j)).val ≤ h := by
      have hmove := hγ.dist_le_mul t (sample j)
      rw [NNReal.coe_one, one_mul] at hmove
      exact hmove.trans htime
    have hnear : dist (x i) (γ (sample j)).val ≤ d + h :=
      (dist_triangle _ (γ t).val _).trans (add_le_add ht hmove)
    intro a
    have hcoord := (PiLp.dist_apply_le (x i) (γ (sample j)).val a).trans hnear
    rw [Real.dist_eq, abs_le] at hcoord
    have hround := floor_step ((γ (sample j)).property a).1 hh
    change (g j a : ℝ) * h - (d + 2 * h) ≤ x i a ∧
      x i a ≤ (g j a : ℝ) * h + (d + 2 * h)
    change 0 ≤ (γ (sample j)).val a - (g j a : ℝ) * h ∧
      (γ (sample j)).val a - (g j a : ℝ) * h < h at hround
    exact ⟨by linarith [hcoord.1, hround.1], by linarith [hcoord.2, hround.2]⟩
  exact (Finset.card_le_card hsub).trans <| by
    simpa using Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin K)) B k
      (fun j _ => hbox (g j))

end OMA.S_mo_172962

open OMA.S_mo_172962 Set MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_172962.main := by
  classical
  intro N m k D T d hm hD hT _
  dsimp only
  let h := D / (m : ℝ)
  let K := ⌊T / h⌋₊ + 1
  let q := (ENNReal.ofReal (2 * (d + 2 * h)) / ENNReal.ofReal D) ^ 2
  let E := overfull N m k h (d + 2 * h)
  let μ := placement N D
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hh : 0 < h := div_pos hD hm'
  have hmul : (m : ℝ) * h = D := by
    simp [h, mul_div_cancel₀ _ (ne_of_gt hm')]
  have := nodeProbability D hD
  have : IsProbabilityMeasure μ := by
    dsimp [μ, placement]
    infer_instance
  have hE : MeasurableSet E := overfull_measurable _ _ _ _ _
  let X (x : Fin N → Point) : ℝ≥0∞ := optimalCoverage D T d x
  have hX (x : Fin N → Point) : X x ≤ (N : ℝ≥0∞) := by
    dsimp [X]
    exact_mod_cast optimal_le_nodes D T d x
  change Measurable (optimalCoverage (N := N) D T d) ∧
    (∫⁻ x, X x ∂μ) ≤ min (N : ℝ≥0∞)
      ((↑(K * k : ℕ) : ℝ≥0∞) + (N : ℝ≥0∞) *
        min 1 ((↑((m + 1) ^ 2 * N.choose (k + 1) : ℕ) : ℝ≥0∞) * q ^ (k + 1)))
  refine ⟨optimal_measurable D T d, le_min ?_ ?_⟩
  · calc
      (∫⁻ x, X x ∂μ) ≤ ∫⁻ _, (N : ℝ≥0∞) ∂μ :=
        lintegral_mono hX
      _ = N := by rw [lintegral_const, measure_univ, mul_one]
  · have hpoint (x : Fin N → Point) :
        X x ≤ (↑(K * k : ℕ) : ℝ≥0∞) + E.indicator (fun _ => (N : ℝ≥0∞)) x := by
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]
        exact (hX x).trans (self_le_add_left _ _)
      · rw [Set.indicator_of_notMem hx, add_zero]
        have hx' : optimalCoverage D T d x ≤ K * k :=
          optimal_le fun s hs =>
            feasible_card_le_of_occupants_le hh hmul hT hs (occupants_le hx)
        dsimp [X]
        exact_mod_cast hx'
    calc
      (∫⁻ x, X x ∂μ) ≤ ∫⁻ x, (↑(K * k : ℕ) : ℝ≥0∞) +
          E.indicator (fun _ => (N : ℝ≥0∞)) x ∂μ :=
        lintegral_mono hpoint
      _ = (↑(K * k : ℕ) : ℝ≥0∞) + (N : ℝ≥0∞) * μ E := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_const hE]
      _ ≤ _ := by
        gcongr
        exact le_min (by rw [← measure_univ (μ := μ)]; exact measure_mono (subset_univ E))
          (overfull_probability N m k D h (d + 2 * h) hD)
