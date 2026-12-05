import OMAStatements.S_mo_24073

open Set Filter Topology TopologicalSpace MeasureTheory
open OMA.S_mo_24073

namespace WeakLowerSemicontinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform boundedness on the dual gives a norm bound for a weakly convergent sequence. -/
private theorem norm_bound_of_tendsto {s : ℕ → WeakSpace ℝ E} {x : WeakSpace ℝ E}
    (hs : Tendsto s atTop (𝓝 x)) : ∃ R : ℝ, ∀ n, originalNorm (s n) ≤ R := by
  let D := NormedSpace.inclusionInDoubleDualWeak ℝ E
  let g (n : ℕ) := (D (s n)).toStrongDual
  have hpoint (l : StrongDual ℝ E) : ∃ R : ℝ, ∀ n, ‖g n l‖ ≤ R := by
    have hlim := ((WeakDual.eval_continuous l).comp D.continuous).continuousAt.tendsto.comp hs
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto _ hlim)
    exact ⟨R, forall_mem_range.mp hR⟩
  obtain ⟨R, hR⟩ := banach_steinhaus (g := g) hpoint
  refine ⟨R, fun n ↦ ?_⟩
  rw [originalNorm, ← (NormedSpace.inclusionInDoubleDualLi ℝ).norm_map]
  exact hR n

private theorem local_bound_of_metric (Y : Set (WeakSpace ℝ E)) [MetrizableSpace Y] :
    LocallyNormBounded Y := by
  intro y
  obtain ⟨U, hU⟩ := (𝓝 y).exists_antitone_basis
  by_contra h
  have choosePoint (n : ℕ) : ∃ z ∈ U n, (n : ℝ) < originalNorm z.val := by
    by_contra! hn
    exact h ⟨n, mem_of_superset (hU.mem n) (fun z hz ↦ hn z hz)⟩
  choose z hz hlarge using choosePoint
  obtain ⟨R, hR⟩ := norm_bound_of_tendsto (continuous_subtype_val.continuousAt.tendsto.comp
    (hU.tendsto hz))
  obtain ⟨n, hn⟩ := exists_nat_gt R
  exact (hn.trans (hlarge n)).not_ge (hR n)

variable [SeparableSpace (StrongDual ℝ E)]

/-- A bounded piece embeds into a compact metrizable weak-star bidual ball. -/
private theorem bounded_piece {X : Type*} [TopologicalSpace X] {j : X → WeakSpace ℝ E}
    (hj : IsEmbedding j) (R : ℝ) (hR : ∀ x, originalNorm (j x) ≤ R) :
    MetrizableSpace X ∧ SecondCountableTopology X := by
  let D := NormedSpace.inclusionInDoubleDualWeak ℝ E
  let K : Set (WeakDual ℝ (StrongDual ℝ E)) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R
  have hc : IsCompact K := WeakDual.isCompact_closedBall _ _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let : MetrizableSpace K := WeakDual.metrizable_of_isCompact ℝ _ K hc
  let : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  have he := (NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ E).comp hj
  have hK (x : X) : (D ∘ j) x ∈ K := by
    let w := (toWeakSpace ℝ E).symm (j x)
    exact (dist_zero_right (NormedSpace.inclusionInDoubleDual ℝ E w)).le.trans
      ((NormedSpace.double_dual_bound ℝ E w).trans (hR x))
  have h := he.codRestrict K hK
  exact ⟨h.metrizableSpace, h.secondCountableTopology⟩

private theorem metric_of_local_bound (Y : Set (WeakSpace ℝ E)) (hb : LocallyNormBounded Y) :
    MetrizableSpace Y := by
  let U (n : ℕ) := interior {z : Y | originalNorm z.val ≤ n}
  have (n : ℕ) : SecondCountableTopology (U n) :=
    (bounded_piece (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) (n : ℝ)
      (fun z : U n ↦ interior_subset (s := {u : Y | originalNorm u.val ≤ n}) z.property)).2
  have hcover : ⋃ n, U n = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨R, hR⟩ := hb y
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact mem_iUnion.mpr ⟨n, mem_interior_iff_mem_nhds.mpr (hR.mono fun _ h ↦ h.trans hn)⟩
  have :=  secondCountableTopology_of_countable_cover (U := U) (fun _ ↦ isOpen_interior) hcover
  infer_instance

/-- A norm bound puts the whole sublevel inside a relatively weakly closed metrizable ball. -/
private theorem closed_of_bounded_seqClosed (Y : Set (WeakSpace ℝ E)) (S : Set Y)
    (hs : IsSeqClosed S) (R : ℝ) (hR : ∀ y ∈ S, originalNorm y.val ≤ R) :
    IsClosed S := by
  let B : Set Y := {y | originalNorm y.val ≤ R}
  have hc : IsClosed B := by
    have hball := (convex_closedBall (0 : E) R).toWeakSpace_closure ℝ
    rw [Metric.isClosed_closedBall.closure_eq] at hball
    have hw := closure_eq_iff_isClosed.mp hball.symm
    convert (hw.preimage (continuous_subtype_val (p := (· ∈ Y)))) using 1
    ext y
    simp [B, originalNorm, LinearEquiv.image_eq_preimage_symm, Metric.mem_closedBall, dist_zero_right]
  have : MetrizableSpace B :=
    (bounded_piece (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) R
      (fun z : B ↦ z.property)).1
  have hsB : IsClosed (((↑) : B → Y) ⁻¹' S) :=
    IsSeqClosed.isClosed fun _ _ hu hlim ↦
      hs hu (continuous_subtype_val.continuousAt.tendsto.comp hlim)
  have him := hc.isClosedMap_subtype_val _ hsB
  rwa [Subtype.image_preimage_coe, inter_eq_right.mpr (show S ⊆ B from fun y hy ↦ hR y hy)] at him

private theorem lsc_iff (Y : Set (WeakSpace ℝ E)) (F : Y → ℝ)
    (h : LocallyNormBounded Y ∨
      ∀ a : ℝ, ∃ R : ℝ, ∀ u : Y, F u ≤ a → originalNorm u.val ≤ R) :
    LowerSemicontinuous F ↔ SeqLSC F := by
  refine ⟨fun hf a ↦ (hf.isClosed_preimage a).isSeqClosed, fun hs ↦ ?_⟩
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro a
  rcases h with hloc | hsub
  · have :=  metric_of_local_bound Y hloc
    exact (hs a).isClosed
  · obtain ⟨R, hR⟩ := hsub a
    exact closed_of_bounded_seqClosed Y _ (hs a) R hR

private theorem integral_iff (Y : Set (WeakSpace ℝ E))
    {Ω V : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : E →ₗᵢ[ℝ] Lp V 2 μ) (f : Ω → V → ℝ)
    (hint : ∀ u : Y, Integrable (fun x ↦ f x (J ((toWeakSpace ℝ E).symm u.val) x)) μ)
    (hgrowth : ∃ c b : ℝ, 0 < c ∧ ∀ᵐ x ∂μ, ∀ v : V, c * ‖v‖ ^ 2 - b ≤ f x v) :
    LowerSemicontinuous (integralEnergy μ J Y f) ↔ SeqLSC (integralEnergy μ J Y f) := by
  obtain ⟨c, b, hc, hcb⟩ := hgrowth
  apply lsc_iff Y _ (Or.inr ?_)
  intro a
  refine ⟨Real.sqrt ((a + ∫ _ : Ω, b ∂μ) / c), fun u hu ↦ ?_⟩
  let v := J ((toWeakSpace ℝ E).symm u.val)
  have hsq : Integrable (fun x ↦ ‖v x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hnorm : (∫ x, ‖v x‖ ^ 2 ∂μ) = ‖v‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) v v).symm
  have hle := integral_mono_ae ((hsq.const_mul c).sub (integrable_const b)) (hint u)
    (hcb.mono fun x hx ↦ hx (v x))
  change (∫ x, c * ‖v x‖ ^ 2 - b ∂μ) ≤ integralEnergy μ J Y f u at hle
  rw [integral_sub (hsq.const_mul c) (integrable_const b), integral_const_mul, hnorm,
    show ‖v‖ = originalNorm u.val from J.norm_map _] at hle
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hc).mpr
  linarith [hle.trans hu]

end WeakLowerSemicontinuity

theorem OMA.solution : type_of% @OMA.S_mo_24073.main := by
  intro E _ _ _ Y
  exact ⟨⟨fun _ ↦ WeakLowerSemicontinuity.local_bound_of_metric Y,
      WeakLowerSemicontinuity.metric_of_local_bound Y⟩,
    WeakLowerSemicontinuity.lsc_iff Y,
    fun _ _ _ μ _ _ _ J f ↦ WeakLowerSemicontinuity.integral_iff Y μ J f⟩
