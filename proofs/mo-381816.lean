import OMAStatements.S_mo_381816

open Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal

private def eventuallyZero : Submodule ℝ (ℕ → ℝ) where
  carrier := {x | ∃ n : ℕ, ∀ k ≥ n, x k = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, fun k hk => by
      change x k + y k = 0
      rw [hn k (le_max_left .. |>.trans hk), hm k (le_max_right .. |>.trans hk), add_zero]⟩
  smul_mem' := by
    rintro r x ⟨n, hn⟩
    exact ⟨n, fun k hk => by change r * x k = 0; rw [hn k hk, mul_zero]⟩

private def boundedSupport (n : ℕ) : Submodule ℝ eventuallyZero where
  carrier := {x | ∀ k ≥ n, x.val k = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy k hk
    change x.val k + y.val k = 0
    rw [hx k hk, hy k hk, add_zero]
  smul_mem' := by
    intro r x hx k hk
    change r * x.val k = 0
    rw [hx k hk, mul_zero]

private theorem meagreEventuallyZero : IsMeagre (univ : Set eventuallyZero) := by
  refine (isMeagre_iUnion (f := fun n => (boundedSupport n : Set eventuallyZero)) ?_).mono ?_
  · intro n
    have hc : IsClosed (boundedSupport n : Set eventuallyZero) := by
      change IsClosed {x : eventuallyZero | ∀ k ≥ n, x.val k = 0}
      simp only [ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply k).comp continuous_subtype_val) continuous_const
    refine (hc.isNowhereDense_iff.mpr ?_).isMeagre
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hi
    have ht := (boundedSupport n).eq_top_of_nonempty_interior' hi
    let e : eventuallyZero := ⟨fun i => if i = n then 1 else 0,
      ⟨n + 1, fun i hi => if_neg (by omega)⟩⟩
    have he : e ∈ boundedSupport n := ht ▸ Submodule.mem_top
    have hz := (show ∀ k ≥ n, e.val k = 0 from he) n le_rfl
    simp [e] at hz
  · intro x _
    obtain ⟨n, hn⟩ := x.property
    exact Set.mem_iUnion.mpr ⟨n, hn⟩

theorem OMA.solution : type_of% @OMA.S_mo_381816.main := by
  constructor
  · intro X _ _ _ _ A hA
    classical
    obtain ⟨x, hx⟩ : Aᶜ.Nonempty := nonempty_compl.mpr hA
    letI : (Measure.dirac x).OuterRegular := ⟨by
      intro S _ r hr
      by_cases hs : x ∈ S
      · exact ⟨univ, subset_univ S, isOpen_univ, by simpa [hs] using hr⟩
      · refine ⟨{x}ᶜ, ?_, isClosed_singleton.isOpen_compl, ?_⟩
        · intro y hy hxy
          exact hs (mem_singleton_iff.mp hxy ▸ hy)
        · simpa using (show 0 < r by simpa [hs] using hr)⟩
    have reg : (Measure.dirac x).Regular := by
      refine { innerRegular := ?_ }
      intro U _ r hr
      have hu : x ∈ U := by
        by_contra h
        simp [h] at hr
      exact ⟨{x}, singleton_subset_iff.mpr hu, isCompact_singleton, by simpa [hu] using hr⟩
    exact ⟨Measure.dirac x, inferInstance, reg, by simp [show x ∉ A from hx]⟩
  · constructor
    · letI : MeasurableSpace eventuallyZero := borel _
      letI : BorelSpace eventuallyZero := ⟨rfl⟩
      have hmet : MetrizableSpace (↥eventuallyZero) :=
        Topology.IsEmbedding.subtypeVal.metrizableSpace
      refine ⟨eventuallyZero, inferInstance, hmet, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        meagreEventuallyZero, ?_⟩
      rintro ⟨μ, hμ, _, h⟩
      have := @measure_univ _ _ μ hμ
      simp [h] at this
    · let μ := gaussianReal 0 1
      letI : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
      obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable (by simp : (1 : ℝ≥0∞) ≠ 0) ℚ
      have cover (q : ℚ) : ∃ U : Set ℝ, {(q : ℝ)} ⊆ U ∧ IsOpen U ∧ μ U < δ q :=
        Set.exists_isOpen_lt_of_lt (μ := μ) {(q : ℝ)} (δ q) (by simpa using hδ q)
      choose U hU hOpen hsmall using cover
      let V := ⋃ q, U q
      have hV : IsOpen V := isOpen_iUnion hOpen
      have hd : Dense V := Rat.denseRange_cast.mono (by
        rintro _ ⟨q, rfl⟩
        exact mem_iUnion.mpr ⟨q, hU q (mem_singleton _)⟩)
      have hlt : μ V < 1 :=
        (measure_iUnion_le U).trans_lt ((ENNReal.tsum_le_tsum fun q => (hsmall q).le).trans_lt hsum)
      refine ⟨Vᶜ, hV.isClosed_compl, ?_, ?_⟩
      · apply IsNowhereDense.isMeagre
        exact (isClosed_isNowhereDense_iff_compl.mpr (by simpa using And.intro hV hd)).2
      · rw [measure_compl hV.measurableSet (ne_of_lt (hlt.trans ENNReal.one_lt_top)), measure_univ]
        exact tsub_pos_of_lt hlt
