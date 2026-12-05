import OMAStatements.S_mo_499430

open OMA.S_mo_499430 Filter Set TopologicalSpace MeasureTheory MeasureTheory.Measure.haar
open scoped Topology ENNReal NNReal Pointwise

namespace HaarUpper

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G]

abbrev Nhd (G : Type*) [Group G] [TopologicalSpace G] := OpenNhdsOf (1:G)

noncomputable def net (A : PositiveCompacts G) (U : Nhd G) (K : Compacts G) : ℝ :=
  prehaar (A : Set G) (U : Set G) K

theorem hasInterior (U : Nhd G) : (interior (U : Set G)).Nonempty :=
  U.1.isOpen.interior_eq.symm ▸ ⟨1,U.2⟩

structure Witness (A : PositiveCompacts G) where
  u : Ultrafilter (Nhd G)
  fine : (u : Filter (Nhd G)) ≤ atBot
  value : Compacts G → ℝ
  tends : ∀ K, Tendsto (fun U => net A U K) u (𝓝 (value K))

theorem all_coordinates (A : PositiveCompacts G) (u : Ultrafilter (Nhd G)) :
    ∃ c : Compacts G → ℝ, ∀ K, Tendsto (fun U => net A U K) u (𝓝 (c K)) := by
  classical
  have H (K : Compacts G) : ∃ t : ℝ, Tendsto (fun U => net A U K) u (𝓝 t) := by
    let V := u.map (fun U => net A U K)
    have hV : Icc (0:ℝ) (index (K : Set G) (A : Set G)) ∈ V := by
      change ∀ᶠ U in (u : Filter (Nhd G)), net A U K ∈ Icc (0:ℝ) _
      apply Filter.Eventually.of_forall
      intro U; exact (mem_prehaar_empty.mp (prehaar_mem_haarProduct A (hasInterior U))) K
    obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' V hV
    exact ⟨x,hx⟩
  choose c hc using H
  exact ⟨c,hc⟩

theorem attains (A : PositiveCompacts G) (K : Compacts G) :
    ∃ w : Witness A, ENNReal.ofReal (w.value K) = upper A K := by
  have hc : MapClusterPt (upper A K) atBot (fun U => ENNReal.ofReal (net A U K)) := MapClusterPt.limsup
  obtain ⟨u,hu,ht⟩ := mapClusterPt_iff_ultrafilter.mp hc
  obtain ⟨c,hc⟩ := all_coordinates A u
  exact ⟨⟨u,hu,c,hc⟩,tendsto_nhds_unique ((ENNReal.continuous_ofReal.tendsto _).comp (hc K)) ht⟩

theorem value_le_upper {A : PositiveCompacts G} (w : Witness A) (K : Compacts G) :
    ENNReal.ofReal (w.value K) ≤ upper A K := by
  have H : MapClusterPt (ENNReal.ofReal (w.value K)) atBot (fun U => ENNReal.ofReal (net A U K)) :=
    mapClusterPt_iff_ultrafilter.mpr ⟨w.u,w.fine,(ENNReal.continuous_ofReal.tendsto _).comp (w.tends K)⟩
  exact H.le_limsup

theorem value_nn {A : PositiveCompacts G} (w : Witness A) (K : Compacts G) : 0 ≤ w.value K :=
  ge_of_tendsto' (w.tends K) fun U => prehaar_nonneg A _

theorem value_le {A : PositiveCompacts G} (w : Witness A) (K : Compacts G) :
    w.value K ≤ (index (K : Set G) (A : Set G) : ℝ) :=
  le_of_tendsto' (w.tends K) fun U => (mem_prehaar_empty.mp (prehaar_mem_haarProduct A (hasInterior U))) K |>.2

theorem eventually_add {A : PositiveCompacts G} {K L : Compacts G} (h : Disjoint (K : Set G) L) :
    ∀ᶠ U : Nhd G in atBot, net A U (K ⊔ L) = net A U K + net A U L := by
  obtain ⟨O,P,ho,hp,hko,hlp,hop⟩ := SeparatedNhds.of_isCompact_isCompact_isClosed K.isCompact L.isCompact L.isCompact.isClosed h
  obtain ⟨V,hV,hKV⟩ := compact_open_separated_mul_right K.isCompact ho hko
  obtain ⟨W,hW,hLW⟩ := compact_open_separated_mul_right L.isCompact hp hlp
  obtain ⟨U,hUsub,hUopen,hUmem⟩ := mem_nhds_iff.mp (Filter.inter_mem hV hW)
  let Z : Nhd G := ⟨⟨U⁻¹,hUopen.preimage continuous_inv⟩,by simpa using hUmem⟩
  filter_upwards [eventually_le_atBot Z] with T hT
  have H : (T : Set G)⁻¹ ⊆ U := by
    change (T : Set G) ⊆ U⁻¹ at hT
    simpa using (inv_subset_inv.mpr hT)
  apply prehaar_sup_eq (hasInterior T)
  exact hop.mono ((mul_subset_mul_left (H.trans (hUsub.trans inter_subset_left))).trans hKV)
    ((mul_subset_mul_left (H.trans (hUsub.trans inter_subset_right))).trans hLW)

noncomputable def content {A : PositiveCompacts G} (w : Witness A) : Content G where
  toFun K := ⟨w.value K,value_nn w K⟩
  mono' K L h := by
    change w.value K ≤ w.value L
    exact le_of_tendsto_of_tendsto' (w.tends K) (w.tends L) fun U => prehaar_mono (hasInterior U) h
  sup_le' K L := by
    change w.value (K ⊔ L) ≤ w.value K + w.value L
    exact le_of_tendsto_of_tendsto' (w.tends _) ((w.tends K).add (w.tends L)) fun U =>
      prehaar_sup_le K L (hasInterior U)
  sup_disjoint' K L h _ _ := by
    apply Subtype.ext
    exact tendsto_nhds_unique_of_eventuallyEq (w.tends _) ((w.tends K).add (w.tends L))
      ((eventually_add h).filter_mono w.fine)

theorem content_val {A : PositiveCompacts G} (w : Witness A) (K : Compacts G) :
    content w K = ENNReal.ofReal (w.value K) := by
  exact (@ENNReal.ofReal_coe_nnreal (⟨w.value K,value_nn w K⟩ : NNReal)).symm

theorem content_invariant {A : PositiveCompacts G} (w : Witness A) (g : G) (K : Compacts G) :
    content w (K.map _ (continuous_const_mul g)) = content w K := by
  rw [content_val,content_val]
  congr 1
  exact tendsto_nhds_unique_of_eventuallyEq (w.tends _) (w.tends _)
    (Eventually.of_forall fun U => is_left_invariant_prehaar (hasInterior U) g K)

theorem content_self {A : PositiveCompacts G} (w : Witness A) : content w A.toCompacts = 1 := by
  have H : w.value A.toCompacts = 1 := tendsto_nhds_unique_of_eventuallyEq (w.tends _) tendsto_const_nhds
    (Eventually.of_forall fun U => prehaar_self (hasInterior U))
  rw [content_val,H,ENNReal.ofReal_one]

variable [MeasurableSpace G] [BorelSpace G]

theorem measure_invariant {A : PositiveCompacts G} (w : Witness A) :
    (content w).measure.IsMulLeftInvariant := by
  apply (forall_measure_preimage_mul_iff _).mp
  intro g s hs
  rw [(content w).measure_apply (measurable_const_mul g hs),(content w).measure_apply hs]
  exact (content w).is_mul_left_invariant_outerMeasure (fun g {_} => content_invariant w g _) g s

noncomputable def scale {A : PositiveCompacts G} (w : Witness A) := (content w).measure (A : Set G)

theorem scaled {A : PositiveCompacts G} (w : Witness A) :
    (content w).measure = scale w • Measure.haarMeasure A := by
  letI := measure_invariant w
  have he := Measure.isMulLeftInvariant_eq_smul_of_regular (content w).measure (Measure.haarMeasure A)
  have he' := congrArg (fun m : Measure G => m (A : Set G)) he
  change scale w = _ at he'
  simp only [Measure.smul_apply,Measure.haarMeasure_self,ENNReal.smul_one] at he'
  rw [he']
  exact he.trans (ENNReal.smul_def _ _)

theorem sandwich {A : PositiveCompacts G} (w : Witness A) (K : Compacts G) :
    scale w * Measure.haarMeasure A (interior (K : Set G)) ≤ ENNReal.ofReal (w.value K) ∧
    ENNReal.ofReal (w.value K) ≤ scale w * Measure.haarMeasure A (K : Set G) := by
  have h₁ := (content w).outerMeasure_interior_compacts K
  have h₂ := (content w).le_outerMeasure_compacts K
  rw [← (content w).measure_apply isOpen_interior.measurableSet,scaled,Measure.smul_apply,
    smul_eq_mul,content_val] at h₁
  rw [← (content w).measure_apply K.isCompact.isClosed.measurableSet,scaled,Measure.smul_apply,
    smul_eq_mul,content_val] at h₂
  exact ⟨h₁,h₂⟩

noncomputable def maxScale (A : PositiveCompacts G) : ℝ≥0∞ := ⨆ w : Witness A, scale w

theorem scale_bounds (A : PositiveCompacts G) : 0 < maxScale A ∧ maxScale A < ⊤ := by
  obtain ⟨w,hw⟩ := attains A A.toCompacts
  have h := (sandwich w A.toCompacts).2
  rw [← content_val,content_self] at h
  change 1 ≤ scale w * Measure.haarMeasure A (A : Set G) at h
  rw [Measure.haarMeasure_self,mul_one] at h
  refine ⟨zero_lt_one.trans_le (h.trans (le_iSup scale w)),?_⟩
  obtain ⟨L,hL,hAL,_⟩ := exists_compact_between A.isCompact isOpen_univ (subset_univ _)
  let B : Compacts G := ⟨L,hL⟩
  have bound (z : Witness A) : scale z ≤ ENNReal.ofReal (index (B : Set G) (A : Set G)) := by
    calc
      _ = scale z * Measure.haarMeasure A (A : Set G) := by rw [Measure.haarMeasure_self,mul_one]
      _ ≤ scale z * Measure.haarMeasure A (interior (B : Set G)) := mul_le_mul' le_rfl (measure_mono hAL)
      _ ≤ _ := (sandwich z B).1.trans (ENNReal.ofReal_le_ofReal (value_le z B))
  exact (iSup_le bound).trans_lt ENNReal.ofReal_lt_top

theorem compact_inf (A : PositiveCompacts G) (K : Compacts G) :
    Measure.haarMeasure A (K : Set G) =
      ⨅ (B : Compacts G) (_ : (K : Set G) ⊆ interior (B : Set G)), Measure.haarMeasure A (B : Set G) := by
  apply le_antisymm
  · exact le_iInf fun B => le_iInf fun h => measure_mono (h.trans interior_subset)
  · rw [Set.measure_eq_iInf_isOpen (K : Set G) (Measure.haarMeasure A)]
    refine le_iInf fun U => le_iInf fun hKU => le_iInf fun hU => ?_
    obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between K.isCompact hU hKU
    exact (iInf₂_le ⟨L,hL⟩ hKL).trans (measure_mono hLU)

theorem regularized_eq (A : PositiveCompacts G) (K : Compacts G) :
    regularized A K = maxScale A * Measure.haarMeasure A (K : Set G) := by
  obtain ⟨hp,hf⟩ := scale_bounds A
  apply le_antisymm
  · rw [compact_inf A K,ENNReal.mul_iInf_of_ne hp.ne' hf.ne]
    apply le_iInf; intro B
    rw [ENNReal.mul_iInf_of_ne hp.ne' hf.ne]
    apply le_iInf; intro hKB
    obtain ⟨w,hw⟩ := attains A B
    calc
      _ ≤ upper A B := iInf₂_le B hKB
      _ = _ := hw.symm
      _ ≤ scale w * Measure.haarMeasure A (B : Set G) := (sandwich w B).2
      _ ≤ _ := mul_le_mul' (le_iSup scale w) le_rfl
  · unfold regularized
    apply le_iInf; intro B; apply le_iInf; intro hKB
    rw [maxScale,ENNReal.iSup_mul]
    apply iSup_le; intro w
    calc
      _ ≤ scale w * Measure.haarMeasure A (interior (B : Set G)) := mul_le_mul' le_rfl (measure_mono hKB)
      _ ≤ _ := (sandwich w B).1
      _ ≤ _ := value_le_upper w B

end HaarUpper

theorem OMA.solution : type_of% @OMA.S_mo_499430.main := by
  intro G _ _ _ _ _ _ _ A
  have h₀ : regularized A A.toCompacts = HaarUpper.maxScale A := by
    rw [HaarUpper.regularized_eq]
    change _ * Measure.haarMeasure A (A : Set G) = _
    rw [Measure.haarMeasure_self,mul_one]
  rw [h₀]
  obtain ⟨hp,hf⟩ := HaarUpper.scale_bounds A
  refine ⟨hp,hf,?_⟩
  intro K
  rw [HaarUpper.regularized_eq,mul_comm,ENNReal.mul_div_cancel_right hp.ne' hf.ne]
