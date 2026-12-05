import OMAStatements.S_mo_19750

open OMA.S_mo_19750 MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_19750.main := by
  classical
  intro Ω S T _ _ _ _ μ _ Y π hY
  dsimp only
  have hblock (s n : ℕ) (w : Fin n → T) :
      blockProb μ (fun n x => π (Y n x)) s w = liftedProb μ Y π s w := by
    let event : {v : Fin n → S // ∀ i, π (v i) = w i} → Set Ω :=
      fun v => blockEvent Y s v.val
    have hdis : Pairwise (Function.onFun Disjoint event) := by
      intro a b hab
      apply Set.disjoint_left.mpr
      intro x hxa hxb
      apply hab
      apply Subtype.ext
      funext i
      exact (hxa i).symm.trans (hxb i)
    have hmeas : ∀ v, MeasurableSet (event v) := by
      intro v
      have : event v = ⋂ i : Fin n, (Y (s + i.val)) ⁻¹' {v.val i} := by
        ext x
        simp [event, blockEvent]
      rw [this]
      exact MeasurableSet.iInter fun i => (measurableSet_singleton _).preimage (hY _)
    have hunion : blockEvent (fun n x => π (Y n x)) s w = ⋃ v, event v := by
      ext x
      simp only [Set.mem_iUnion, blockEvent, Set.mem_setOf_eq, event]
      constructor
      · intro hx
        refine ⟨⟨fun i => Y (s + i.val) x, hx⟩, ?_⟩
        intro i
        rfl
      · rintro ⟨v, hv⟩ i
        rw [hv i]
        exact v.property i
    unfold blockProb liftedProb
    rw [hunion, measure_iUnion hdis hmeas]
    rfl
  refine ⟨hblock, ?_⟩
  unfold isMarkov
  simp only [hblock]


