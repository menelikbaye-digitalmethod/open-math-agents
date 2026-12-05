import OMAStatements.S_opg_order_invariant_queries

namespace OMA.S_opg_order_invariant_queries.Disproof

open FirstOrder

/-- Sentence asserting that there exist vertices `x, y` with `less x y` and `color 0 x`. -/
private def phi : (OrderedGraphLanguage 1).Sentence :=
  Language.BoundedFormula.ex
    (Language.BoundedFormula.ex
      ((Language.BoundedFormula.rel OrderedGraphRelation.less
          ![Language.Term.var (Sum.inr 0), Language.Term.var (Sum.inr 1)]) ⊓
       (Language.BoundedFormula.rel (OrderedGraphRelation.graph (GraphRelation.color 0))
          ![Language.Term.var (Sum.inr 0)])))

private lemma isOrderInvariant_phi : IsOrderInvariant phi := by
  intro n G labels o₁ o₂
  rfl

private def labels₀ : Fin 1 → Set (Fin 2) := fun _ => {(0 : Fin 2)}
private def labels₁ : Fin 1 → Set (Fin 2) := fun _ => {(1 : Fin 2)}

private lemma hasTreewidthAtMost_bot_fin2 :
    HasTreewidthAtMost (⊥ : SimpleGraph (Fin 2)) 0 := by
  refine ⟨2, ⊤, fun i => {i}, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨0, fun v => ?_⟩
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (by decide)
    · intro v c hc
      have hlen := hc.three_le_length
      have hnodup := hc.support_nodup
      have hcard : c.support.tail.length ≤ Fintype.card (Fin 2) := by
        calc c.support.tail.length
            = c.support.tail.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
          _ ≤ Finset.univ.card := Finset.card_le_univ _
          _ = Fintype.card (Fin 2) := Finset.card_univ
      have htail : c.support.tail.length = c.length := by
        simp [SimpleGraph.Walk.length_support]
      rw [Fintype.card_fin] at hcard
      omega
  · intro i
    simp
  · intro v
    exact ⟨v, Finset.mem_singleton_self v⟩
  · intro v w h
    exact False.elim h
  · intro v
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨v, Finset.mem_singleton_self v⟩, ?_⟩
    rintro ⟨i, hi⟩
    have hiv : i = v := (Finset.mem_singleton.mp hi).symm
    subst hiv
    exact SimpleGraph.Reachable.refl _

private lemma holds_phi_labels₀ :
    HoldsInOrderedGraph (⊥ : SimpleGraph (Fin 2)) labels₀ inferInstance phi := by
  unfold HoldsInOrderedGraph
  letI := orderedGraphStructure (⊥ : SimpleGraph (Fin 2)) labels₀ inferInstance
  change Language.Sentence.Realize (Fin 2) phi
  simp only [Language.Sentence.Realize, Language.Formula.Realize, phi,
    Language.BoundedFormula.realize_ex, Language.BoundedFormula.realize_inf,
    Language.BoundedFormula.realize_rel, Language.Term.realize_var]
  refine ⟨(0 : Fin 2), (1 : Fin 2), ?_, ?_⟩
  · change ((0 : Fin 2) < (1 : Fin 2))
    decide
  · change ((0 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2)))
    rfl

private lemma not_holds_phi_labels₁ :
    ¬ HoldsInOrderedGraph (⊥ : SimpleGraph (Fin 2)) labels₁ inferInstance phi := by
  unfold HoldsInOrderedGraph
  letI := orderedGraphStructure (⊥ : SimpleGraph (Fin 2)) labels₁ inferInstance
  change ¬ Language.Sentence.Realize (Fin 2) phi
  simp only [Language.Sentence.Realize, Language.Formula.Realize, phi,
    Language.BoundedFormula.realize_ex, Language.BoundedFormula.realize_inf,
    Language.BoundedFormula.realize_rel, Language.Term.realize_var]
  rintro ⟨x, y, hxy, hx⟩
  change (x < y) at hxy
  change (x ∈ ({(1 : Fin 2)} : Set (Fin 2))) at hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  fin_cases y <;> revert hxy <;> decide

private def V₀ := Fin 2
private def V₁ := Fin 2

private lemma holdsInGraph_equiv (ψ : (GraphLanguage 1).Sentence) :
    HoldsInGraph (⊥ : SimpleGraph (Fin 2)) labels₀ ψ ↔
      HoldsInGraph (⊥ : SimpleGraph (Fin 2)) labels₁ ψ := by
  letI : (GraphLanguage 1).Structure V₀ := graphStructure (⊥ : SimpleGraph (Fin 2)) labels₀
  letI : (GraphLanguage 1).Structure V₁ := graphStructure (⊥ : SimpleGraph (Fin 2)) labels₁
  let e : (GraphLanguage 1).Equiv V₀ V₁ :=
    { toEquiv := (Equiv.swap (0 : Fin 2) 1 : Fin 2 ≃ Fin 2)
      map_fun' := fun f => f.elim
      map_rel' := by
        intro n r xs
        cases r with
        | edge =>
          change (⊥ : SimpleGraph (Fin 2)).Adj (Equiv.swap (0 : Fin 2) 1 (xs 0))
              (Equiv.swap (0 : Fin 2) 1 (xs 1)) ↔
            (⊥ : SimpleGraph (Fin 2)).Adj (xs 0) (xs 1)
          rfl
        | color i =>
          change Equiv.swap (0 : Fin 2) 1 (xs 0) ∈ ({(1 : Fin 2)} : Set (Fin 2)) ↔
            xs 0 ∈ ({(0 : Fin 2)} : Set (Fin 2))
          simp only [Set.mem_singleton_iff]
          have hswap : ∀ y : Fin 2, Equiv.swap (0 : Fin 2) 1 y = 1 ↔ y = 0 := by decide
          exact hswap (xs 0) }
  exact FirstOrder.Language.StrongHomClass.realize_sentence e ψ

end OMA.S_opg_order_invariant_queries.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_order_invariant_queries.main) := by
  intro h
  obtain ⟨ψ, hψ⟩ := h 1 0 OMA.S_opg_order_invariant_queries.Disproof.phi
    OMA.S_opg_order_invariant_queries.Disproof.isOrderInvariant_phi
  have h0 := (hψ 2 ⊥ OMA.S_opg_order_invariant_queries.Disproof.labels₀
    OMA.S_opg_order_invariant_queries.Disproof.hasTreewidthAtMost_bot_fin2 inferInstance).mp
    OMA.S_opg_order_invariant_queries.Disproof.holds_phi_labels₀
  have h1 := (OMA.S_opg_order_invariant_queries.Disproof.holdsInGraph_equiv ψ).mp h0
  have h2 := (hψ 2 ⊥ OMA.S_opg_order_invariant_queries.Disproof.labels₁
    OMA.S_opg_order_invariant_queries.Disproof.hasTreewidthAtMost_bot_fin2 inferInstance).mpr h1
  exact OMA.S_opg_order_invariant_queries.Disproof.not_holds_phi_labels₁ h2
