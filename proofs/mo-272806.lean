import OMAStatements.S_mo_272806

-- Credit: @menelikbaye-digitalmethod

open MeasureTheory ProbabilityTheory unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_272806.main := by
  intro V _ H p
  classical
  haveI : MeasurableSingletonClass (SimpleGraph V) := ⟨fun G => by
    have h := SimpleGraph.measurable_edgeSet (V := V) (measurableSet_singleton G.edgeSet)
    convert h using 1
    ext K
    exact SimpleGraph.edgeSet_injective.eq_iff.symm⟩
  let available : Set (Sym2 V) := Sym2.diagSetᶜ \ H.edgeSet
  let μ := setBernoulli available p
  let plant (s : Set (Sym2 V)) := H ⊔ SimpleGraph.fromEdgeSet s
  have hm : Measurable plant := .of_discrete
  refine ⟨μ.map plant, Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_⟩
  · apply (ae_map_iff hm.aemeasurable .of_discrete).2
    exact Filter.Eventually.of_forall fun _ => le_sup_left
  · rw [Measure.map_map (.of_discrete) hm]
    have hsub : ∀ᵐ s ∂μ, s ⊆ available := setBernoulli_ae_subset
    calc
      _ = μ.map id := by
        apply Measure.map_congr
        filter_upwards [hsub] with s hs
        change (H ⊔ SimpleGraph.fromEdgeSet s).edgeSet \ H.edgeSet = s
        rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet]
        ext e
        change (e ∈ H.edgeSet ∨ e ∈ s ∧ e ∉ Sym2.diagSet) ∧ e ∉ H.edgeSet ↔ e ∈ s
        constructor
        · rintro ⟨h | h, he⟩
          · exact (he h).elim
          · exact h.1
        · intro he
          exact ⟨Or.inr ⟨he, (hs he).1⟩, (hs he).2⟩
      _ = μ := Measure.map_id
