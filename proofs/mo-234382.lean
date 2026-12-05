import OMAStatements.S_mo_234382
import Mathlib

open OMA.S_mo_234382 Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_234382.main := by
  intro X _ n I _ ε f p q
  letI : TopologicalSpace I := ⊥
  dsimp only
  letI : DiscreteTopology I := ⟨rfl⟩
  letI : CompactSpace (Simplex (n+1)) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex _ _)
  have cp (m : Matching ε f) : CompactSpace (Realization m) := by infer_instance
  letI := cp p
  letI := cp q
  have cw : CompactSpace (Bordism p q) := by infer_instance
  have hbase : Continuous (fun a : I × Simplex (n+1) => f a.1 a.2) := by
    rw [continuous_prod_of_discrete_left]
    exact fun i => (f i).continuous
  have he (m : Matching ε f) : ∀ a b, FaceRel m a b → f a.1 a.2 = f b.1 b.2 := by
    intro a b h
    cases h with
    | glue a x => exact m.agrees a x
  let A (m : Matching ε f) : C(Realization m, X) :=
    ⟨Quot.lift (fun a => f a.1 a.2) (he m), continuous_quot_lift (he m) hbase⟩
  let B : Realization p × unitInterval ⊕ Realization q × unitInterval → X :=
    Sum.elim (fun z => A p z.1) (fun z => A q z.1)
  have hB : Continuous B := ((A p).continuous.comp continuous_fst).sumElim
    ((A q).continuous.comp continuous_fst)
  have hS : ∀ a b, Seam p q a b → B a = B b := by
    intro a b h
    cases h
    rfl
  let F : C(Bordism p q, X) := ⟨Quot.lift B hS, continuous_quot_lift hS hB⟩
  let D := Realization p × unitInterval ⊕ Realization q × unitInterval
  let tOf : D → unitInterval := Sum.elim Prod.snd Prod.snd
  have hs (a b : D) (h : Seam p q a b) : tOf a = 1 ∧ tOf b = 1 := by
    cases h
    exact ⟨rfl, rfl⟩
  have isolated (a b : D) (h : Relation.EqvGen (Seam p q) a b) :
      (tOf a ≠ 1 → a = b) ∧ (tOf b ≠ 1 → a = b) := by
    induction h with
    | rel a b h => exact ⟨fun ha => (ha (hs a b h).1).elim, fun hb => (hb (hs a b h).2).elim⟩
    | refl a => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | symm a b _ ih => exact ⟨fun hb => (ih.2 hb).symm, fun ha => (ih.1 ha).symm⟩
    | trans a b c _ _ ih₁ ih₂ =>
      constructor
      · intro ha
        have hab := ih₁.1 ha
        exact hab.trans (ih₂.1 (hab ▸ ha))
      · intro hc
        have hbc := ih₂.2 hc
        exact (ih₁.2 (hbc.symm ▸ hc)).trans hbc
  have embed {Z : Type} [TopologicalSpace Z] (g : Z → D) (hg : IsOpenEmbedding g)
      (ht : ∀ z, tOf (g z) ≠ 1) : IsOpenEmbedding (Quot.mk (Seam p q) ∘ g) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact continuous_quot_mk.comp hg.continuous
    · intro a b hab
      exact hg.injective ((isolated _ _ (Quot.eq.mp hab)).1 (ht a))
    · intro U hU
      apply isQuotientMap_quot_mk.isCoinducing.isOpen_preimage.mp
      have hpre : Quot.mk (Seam p q) ⁻¹' ((Quot.mk (Seam p q) ∘ g) '' U) = g '' U := by
        ext a
        constructor
        · rintro ⟨b, hb, eq⟩
          exact ⟨b, hb, (isolated _ _ (Quot.eq.mp eq)).1 (ht b)⟩
        · rintro ⟨b, hb, rfl⟩
          exact ⟨b, hb, rfl⟩
      rw [hpre]
      exact hg.isOpenMap U hU
  have hsub : IsOpenEmbedding (Subtype.val : Collar → unitInterval) :=
    isOpen_ne.isOpenEmbedding_subtypeVal
  let l : Realization p × Collar → D := fun z => .inl (z.1, z.2.val)
  let r : Realization q × Collar → D := fun z => .inr (z.1, z.2.val)
  have hl : IsOpenEmbedding l := IsOpenEmbedding.inl.comp (IsOpenEmbedding.id.prodMap hsub)
  have hr : IsOpenEmbedding r := IsOpenEmbedding.inr.comp (IsOpenEmbedding.id.prodMap hsub)
  refine ⟨cw, embed l hl (fun z => z.2.property), embed r hr (fun z => z.2.property), ?_, F, ?_⟩
  · rw [Set.disjoint_left]
    rintro w ⟨a, rfl⟩ ⟨b, hb⟩
    exact Sum.inr_ne_inl ((isolated _ _ (Quot.eq.mp hb)).1 b.2.property)
  · intro i x t
    exact ⟨rfl, rfl⟩
