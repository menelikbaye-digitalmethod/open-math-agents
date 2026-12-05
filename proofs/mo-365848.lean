import OMAStatements.S_mo_365848

-- Proof. A cycle of three implications. FewIsolated -> no embedding of N: the range of an
-- embedding is homeomorphic to N, so all of its infinitely many points are isolated in it.
-- No embedding -> RedundantOpen: otherwise pick x n in U n and in no other U i; then x is
-- injective and induces the discrete topology. RedundantOpen -> FewIsolated: infinitely many
-- isolated points y i of A give open U i with U i meeting {y j} only for j = i.

open Set Topology OMA.S_mo_365848

theorem OMA.solution : type_of% @OMA.S_mo_365848.main := by
  intro X _ _ _
  classical
  have h1 : FewIsolated X → ¬ ∃ f : ℕ → X, IsEmbedding f := by
    rintro hF ⟨f, hf⟩
    let e := hf.toHomeomorph
    exact (infinite_range_of_injective e.injective).mono
      (by rintro _ ⟨i, rfl⟩; simpa using e.isOpenMap {i} (isOpen_discrete _)) (hF (range f))
  have h2 : (¬ ∃ f : ℕ → X, IsEmbedding f) → RedundantOpen X := by
    intro hn U hU
    by_contra h
    choose x hx hother using fun n => not_subset.mp fun hs => h ⟨n, hs⟩
    have heq (i j : ℕ) : x j ∈ U i ↔ j = i :=
      ⟨fun hm => by_contra fun hji => hother j (mem_iUnion.mpr ⟨⟨i, Ne.symm hji⟩, hm⟩), fun hji => hji ▸ hx i⟩
    refine hn ⟨x, ⟨⟨?_⟩, fun i j hij => ((heq i j).mp (hij ▸ hx i)).symm⟩⟩
    ext s
    refine ⟨fun _ => isOpen_induced_iff.mpr ⟨⋃ i : s, U i, isOpen_iUnion fun i => hU i, ?_⟩,
      fun _ => isOpen_discrete _⟩
    ext j
    simp [heq]
  have h3 : RedundantOpen X → FewIsolated X := by
    intro hr A
    by_contra hn
    let y := Set.Infinite.natEmbedding _ hn
    choose U hU hpre using fun i => isOpen_induced_iff.mp (y i).property
    obtain ⟨k, hk⟩ := hr U hU
    have hmem (i j : ℕ) : ((y j).val).val ∈ U i ↔ j = i := by
      change (y j).val ∈ Subtype.val ⁻¹' U i ↔ _
      rw [hpre i, mem_singleton_iff]
      exact ⟨fun h => y.injective (Subtype.ext h), fun h => congrArg (fun n => (y n).val) h⟩
    obtain ⟨⟨j, hj⟩, hm⟩ := mem_iUnion.mp (hk ((hmem k k).mpr rfl))
    exact hj ((hmem j k).mp hm).symm
  exact ⟨⟨h1, h3 ∘ h2⟩, h2 ∘ h1, h3⟩
