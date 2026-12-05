import OMAStatements.S_mo_211704

open Filter Set Topology TopologicalSpace
open OMA.S_mo_211704

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211704.main) := by
  classical
  let E := C(unitInterval, ℝ)
  let B : Set E := {f | ‖f‖ ≤ 1}
  let normTopology : TopologicalSpace E := inferInstance
  have normAdd : @IsTopologicalAddGroup E normTopology _ := inferInstance
  have normSMul : @ContinuousSMul ℝ E _ _ normTopology := inferInstance
  have normLindelof : @HereditarilyLindelofSpace E normTopology := inferInstance
  rintro ⟨τ, hAdd, hSMul, hCompact, hLimits⟩
  letI : TopologicalSpace E := τ
  letI : IsTopologicalAddGroup E := hAdd
  letI : ContinuousSMul ℝ E := hSMul
  have hB : IsCompact B := hCompact
  -- Compactness makes the unit ball von Neumann bounded in the proposed topology.
  have hId : @Continuous E E normTopology τ id := by
    let L := @LinearMap.clmOfExistsBoundedImage ℝ ℝ E E _ normTopology normAdd
      _ τ _ _ normSMul _ _ (RingHom.id ℝ) _ hAdd LinearMap.id
      (by
        refine ⟨B, ?_, ?_⟩
        · exact Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, fun f hf => by
            simpa [B, Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hf).le⟩
        · simpa only [LinearMap.id_coe, image_id] using hB.isVonNBounded ℝ)
    exact @ContinuousLinearMap.continuous ℝ ℝ _ _ (RingHom.id ℝ) E normTopology _ E τ _ _ _ L
  -- Countably many open sets suffice to cover the union of the open sets
  -- whose closures avoid a given point. Compactness then gives a neighborhood basis on B.
  have countableWithin (x : E) : (𝓝[B] x).IsCountablyGenerated := by
    let I := {W : Set E // IsOpen W ∧ x ∉ closure W}
    let V : I → Set E := Subtype.val
    let S := ⋃ i, V i
    have hS : IsLindelof S := by
      have h := @HereditarilyLindelofSpace.isLindelof E normTopology normLindelof S
      simpa only [image_id] using @IsLindelof.image E E normTopology τ S id h hId
    obtain ⟨r, hr, hCover⟩ := hS.elim_countable_subcover V (fun i => i.2.1) subset_rfl
    letI : Countable r := hr.to_subtype
    let N : r → Set E := fun i => (closure (V i.1))ᶜ
    let F := (⨅ i : r, 𝓟 (N i)) ⊓ 𝓟 B
    have hF : 𝓝[B] x = F := by
      apply le_antisymm
      · exact le_inf (le_iInf fun i => le_principal_iff.mpr
          (mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds i.1.2.2)))
          inf_le_right
      · rw [nhdsWithin]
        refine le_inf ((nhds_basis_opens x).ge_iff.mpr ?_) inf_le_right
        intro U hU
        obtain ⟨W, ⟨hxW, hWo⟩, hWU⟩ :=
          (hasBasis_opens_closure x).mem_iff.mp (hU.2.mem_nhds hU.1)
        have hW : x ∉ closure ((closure W)ᶜ) :=
          fun hx => (closure_minimal (compl_subset_compl.mpr subset_closure) hWo.isClosed_compl
            hx) hxW
        have hSub : B ∩ Uᶜ ⊆ ⋃ i : r, V i.1 := by
          intro y hy
          have hyS : y ∈ S :=
            mem_iUnion.mpr ⟨⟨(closure W)ᶜ, isClosed_closure.isOpen_compl, hW⟩,
              fun hyW => hy.2 (hWU hyW)⟩
          obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hCover hyS)
          exact mem_iUnion.mpr ⟨⟨i, hi⟩, hyi⟩
        obtain ⟨t, ht⟩ := (hB.inter_right hU.2.isClosed_compl).elim_finite_subcover
          (fun i : r => V i.1) (fun i => i.1.2.1) hSub
        have hNB : B ∈ F := le_principal_iff.mp inf_le_right
        have hNt : (⋂ i ∈ t, N i) ∈ F :=
          (biInter_finset_mem t).mpr fun i _ =>
            le_principal_iff.mp (inf_le_left.trans (iInf_le (fun j => 𝓟 (N j)) i))
        refine mem_of_superset (inter_mem hNB hNt) ?_
        intro y hy
        by_contra hyU
        obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht ⟨hy.1, hyU⟩)
        exact (mem_iInter₂.mp hy.2 i hi) (subset_closure hyi)
    rw [hF]
    dsimp only [F]
    infer_instance
  haveI : FirstCountableTopology B := ⟨fun x => by
    rw [nhds_subtype_eq_comap_nhdsWithin]
    letI := countableWithin x.1
    infer_instance⟩
  haveI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  -- The integrals of these unit-ball functions approach 1 while their values at 1 stay 0.
  -- This uses the endpoint and integral obstruction in YCor's MathOverflow comment.
  -- https://mathoverflow.net/questions/211704#comment524563_211704
  let u : ℕ → E := fun n =>
    ⟨fun t => 1 - (t : ℝ) ^ (n + 1), continuous_const.sub (continuous_subtype_val.pow _)⟩
  have hu (n : ℕ) : u n ∈ B := by
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro t
    change ‖(1 : ℝ) - (t : ℝ) ^ (n + 1)‖ ≤ 1
    have ht0 := pow_nonneg t.2.1 (n + 1)
    have ht1 := pow_le_one₀ t.2.1 t.2.2 (n := n + 1)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1)]
    exact sub_le_self 1 ht0
  have huIntegral (n : ℕ) : unitIntervalIntegral (u n) = 1 - 1 / ((n : ℝ) + 1 + 1) := by
    calc
      _ = ∫ t in (0 : ℝ)..1, (1 - t ^ (n + 1)) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le zero_le_one]
        intro t ht
        change 1 - ((projIcc 0 1 zero_le_one t : unitInterval) : ℝ) ^ (n + 1) =
          1 - t ^ (n + 1)
        rw [projIcc_of_mem _ ht]
      _ = _ := by
        have hConst : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
        have hPow : Continuous (fun t : ℝ => t ^ (n + 1)) := continuous_id.pow _
        rw [intervalIntegral.integral_sub
          (hConst.intervalIntegrable 0 1) (hPow.intervalIntegrable 0 1), integral_pow]
        simp [intervalIntegral.integral_const, Nat.cast_add]
  have huLimit : Tendsto (fun n => unitIntervalIntegral (u n)) atTop (𝓝 1) := by
    have hReciprocal : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1 + 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id)
    simpa only [huIntegral, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hReciprocal
  obtain ⟨f, φ, hφ, hφLimit⟩ := CompactSpace.tendsto_subseq (fun n => (⟨u n, hu n⟩ : B))
  have hConv : Tendsto (u ∘ φ) atTop (𝓝 (f : E)) :=
    (continuous_subtype_val.tendsto f).comp hφLimit
  obtain ⟨_, hEval, hIntegral⟩ := hLimits (u ∘ φ) f hConv
  have hfOne : (f : E) 1 = 0 := by
    refine tendsto_nhds_unique hEval ?_
    simpa [Function.comp_def, u] using (tendsto_const_nhds (x := (0 : ℝ)) :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hfIntegral : unitIntervalIntegral f = 1 :=
    tendsto_nhds_unique hIntegral (huLimit.comp hφ.tendsto_atTop)
  have hfLt : unitIntervalIntegral f < 1 := by
    have hLt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun t => (f : E) (projIcc 0 1 zero_le_one t)) (g := fun _ => (1 : ℝ))
      zero_lt_one ((f : E).continuous.comp continuous_projIcc).continuousOn
      continuousOn_const (fun t _ => ((f : E).apply_le_norm _).trans f.2)
      (by
        refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        simpa [projIcc_right, hfOne] using (zero_lt_one : (0 : ℝ) < 1))
    simpa [unitIntervalIntegral, intervalIntegral.integral_const] using hLt
  exact (ne_of_lt hfLt) hfIntegral
