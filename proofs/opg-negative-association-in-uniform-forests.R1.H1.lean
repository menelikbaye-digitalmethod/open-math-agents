import OMAReductions.R_opg_negative_association_in_uniform_forests_R1

-- Credit: @Oceanswave
/-! Direct proof of `opg-negative-association-in-uniform-forests.R1.H1`: every edge subset of an
acyclic graph `G` is acyclic, so `(F₁, F₂) ↦ (if f ∈ F₂ then F₁ else F₁ \ {f}, insert f F₂)`
injects the product of `{e, f}`-forests and all forests into the product of `{e}`-forests and
`{f}`-forests. -/

open scoped Classical in
theorem OMA.solution : OMA.R_opg_negative_association_in_uniform_forests_R1.H1 := by
  intro V _ G e f _ hf hef hG
  have hacyc : ∀ F : Set (Sym2 V), F ⊆ G.edgeSet → (SimpleGraph.fromEdgeSet F).IsAcyclic :=
    fun F hF => hG.anti (fun _ _ h => G.mem_edgeSet.mp (hF h.1))
  unfold OMA.S_opg_negative_association_in_uniform_forests.numForests
  rw [← Set.ncard_prod, ← Set.ncard_prod]
  let φ : Set (Sym2 V) × Set (Sym2 V) → Set (Sym2 V) × Set (Sym2 V) :=
    fun p => (if f ∈ p.2 then p.1 else p.1 \ {f}, insert f p.2)
  have hinv : ∀ p ∈
      {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsAcyclic ∧ {e, f} ⊆ F} ×ˢ
      {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsAcyclic ∧ ∅ ⊆ F},
      (insert f (φ p).1, if f ∈ (φ p).1 then (φ p).2 else (φ p).2 \ {f}) = p := by
    rintro ⟨F₁, F₂⟩ ⟨⟨_, _, hef₁⟩, _⟩
    have hf₁ : f ∈ F₁ := hef₁ (Set.mem_insert_of_mem e (Set.mem_singleton f))
    dsimp only [φ]
    by_cases h : f ∈ F₂
    · simp only [if_pos h, if_pos hf₁, Set.insert_eq_of_mem hf₁, Set.insert_eq_of_mem h]
    · have hfnot : ¬ f ∈ F₁ \ {f} := fun hx => hx.2 rfl
      simp only [if_neg h, if_neg hfnot]
      refine Prod.ext (Set.ext fun x => ?_) (Set.ext fun x => ?_)
      · exact ⟨fun hx => hx.elim (by rintro rfl; exact hf₁) And.left,
          fun hx => if hxf : x = f then Or.inl hxf else Or.inr ⟨hx, hxf⟩⟩
      · exact ⟨fun hx => hx.1.elim (fun hxf => (hx.2 hxf).elim) id,
          fun hx => ⟨Or.inr hx, by rintro rfl; exact h hx⟩⟩
  refine Set.ncard_le_ncard_of_injOn φ ?_
    (fun p₁ hp₁ p₂ hp₂ hEq => by rw [← hinv p₁ hp₁, ← hinv p₂ hp₂, hEq]) (Set.toFinite _)
  rintro ⟨F₁, F₂⟩ ⟨⟨hF₁, _, hef₁⟩, ⟨hF₂, _, _⟩⟩
  have he₁ : e ∈ F₁ := hef₁ (Set.mem_insert e {f})
  have h1sub : (if f ∈ F₂ then F₁ else F₁ \ {f}) ⊆ G.edgeSet := by
    split_ifs
    · exact hF₁
    · exact Set.sdiff_subset.trans hF₁
  have h2sub : insert f F₂ ⊆ G.edgeSet := Set.insert_subset hf hF₂
  refine ⟨⟨h1sub, hacyc _ h1sub, Set.singleton_subset_iff.mpr ?_⟩,
    ⟨h2sub, hacyc _ h2sub, Set.singleton_subset_iff.mpr (Set.mem_insert f F₂)⟩⟩
  dsimp only [φ]
  split_ifs
  · exact he₁
  · exact ⟨he₁, hef⟩
