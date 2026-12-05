import OMAStatements.S_arxiv_2511_14514

namespace OMA.P_arxiv_2511_14514

open SimpleGraph OMA.S_arxiv_2511_14514

lemma del_adj {n m : ℕ} {S : Set (Sym2 (Fin n ⊕ Fin m))} {a b : Fin n ⊕ Fin m} :
    ((completeBipartiteGraph (Fin n) (Fin m)).deleteEdges S).Adj a b ↔
      (completeBipartiteGraph (Fin n) (Fin m)).Adj a b ∧ s(a, b) ∉ S := by
  simp [deleteEdges_adj]

lemma deg_inl {n m : ℕ} {S : Set (Sym2 (Fin n ⊕ Fin m))} (i : Fin n)
    (hi : ∀ j : Fin m, s(Sum.inl i, Sum.inr j) ∉ S) :
    (((completeBipartiteGraph (Fin n) (Fin m)).deleteEdges S).neighborSet
      (Sum.inl i)).ncard = m := by
  have : ((completeBipartiteGraph (Fin n) (Fin m)).deleteEdges S).neighborSet (Sum.inl i) =
      Set.range Sum.inr := by
    ext w
    rcases w with i' | j
    · simp
    · simp [hi j]
  rw [this, Set.ncard_range_of_injective Sum.inr_injective]
  simp

lemma deg_inr {n m : ℕ} {S : Set (Sym2 (Fin n ⊕ Fin m))} (j : Fin m)
    (hj : ∀ i : Fin n, s(Sum.inl i, Sum.inr j) ∉ S) :
    (((completeBipartiteGraph (Fin n) (Fin m)).deleteEdges S).neighborSet
      (Sum.inr j)).ncard = n := by
  have : ((completeBipartiteGraph (Fin n) (Fin m)).deleteEdges S).neighborSet (Sum.inr j) =
      Set.range Sum.inl := by
    ext w
    rcases w with i | j'
    · have := hj i
      rw [Sym2.eq_swap] at this
      simp [this]
    · simp
  rw [this, Set.ncard_range_of_injective Sum.inl_injective]
  simp

lemma noadj_ll {n m : ℕ} {S : Set (Sym2 (Fin n ⊕ Fin m))} {i i' : Fin n} :
    ¬ ((completeBipartiteGraph (Fin n) (Fin m)).deleteEdges S).Adj (Sum.inl i) (Sum.inl i') := by
  simp

lemma noadj_rr {n m : ℕ} {S : Set (Sym2 (Fin n ⊕ Fin m))} {j j' : Fin m} :
    ¬ ((completeBipartiteGraph (Fin n) (Fin m)).deleteEdges S).Adj (Sum.inr j) (Sum.inr j') := by
  simp

/-- With fewer than `n` deleted edges, some left vertex is untouched. -/
lemma exists_free_left {n m : ℕ} {S : Set (Sym2 (Fin n ⊕ Fin m))} (hS : S.ncard < n) :
    ∃ i : Fin n, ∀ j : Fin m, s(Sum.inl i, Sum.inr j) ∉ S := by
  by_contra h
  push Not at h
  choose f hf using h
  have hinj : Function.Injective (fun i : Fin n => s(Sum.inl i, Sum.inr (f i))) := by
    intro a b hab
    simp only [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Sum.inl_injective h1
    · exact absurd h1 (by simp)
  have hsub : Set.range (fun i : Fin n => s(Sum.inl i, Sum.inr (f i))) ⊆ S := by
    rintro _ ⟨i, rfl⟩
    exact hf i
  have := Set.ncard_le_ncard hsub (Set.toFinite S)
  rw [Set.ncard_range_of_injective hinj] at this
  simp at this
  omega

lemma exists_free_right {n m : ℕ} {S : Set (Sym2 (Fin n ⊕ Fin m))} (hS : S.ncard < m) :
    ∃ j : Fin m, ∀ i : Fin n, s(Sum.inl i, Sum.inr j) ∉ S := by
  by_contra h
  push Not at h
  choose f hf using h
  have hinj : Function.Injective (fun j : Fin m => s(Sum.inl (f j), Sum.inr j)) := by
    intro a b hab
    simp only [Sym2.eq_iff] at hab
    rcases hab with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact Sum.inr_injective h1
    · exact absurd h1 (by simp)
  have hsub : Set.range (fun j : Fin m => s(Sum.inl (f j), Sum.inr j)) ⊆ S := by
    rintro _ ⟨j, rfl⟩
    exact hf j
  have := Set.ncard_le_ncard hsub (Set.toFinite S)
  rw [Set.ncard_range_of_injective hinj] at this
  simp at this
  omega

theorem main_proof : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
    edgeIrregulator (completeBipartiteGraph (Fin n) (Fin m)) = if n = m then n else 0 := by
  intro n m hn hm
  split_ifs with hnm
  · subst hnm
    -- the star at the left vertex `0`
    let i0 : Fin n := ⟨0, hn⟩
    let S0 : Set (Sym2 (Fin n ⊕ Fin n)) := Set.range (fun j : Fin n => s(Sum.inl i0, Sum.inr j))
    have hS0inj : Function.Injective (fun j : Fin n => s(Sum.inl i0, Sum.inr j)) := by
      intro a b hab
      simp only [Sym2.eq_iff] at hab
      rcases hab with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact Sum.inr_injective h1
      · exact absurd h1 (by simp)
    have hS0card : S0.ncard = n := by
      rw [Set.ncard_range_of_injective hS0inj]; simp
    have hS0sub : S0 ⊆ (completeBipartiteGraph (Fin n) (Fin n)).edgeSet := by
      rintro _ ⟨j, rfl⟩
      simp
    have hmemS0 : ∀ i j, s(Sum.inl i, Sum.inr j) ∈ S0 → i = i0 := by
      rintro i j ⟨j', hj'⟩
      simp only [Sym2.eq_iff] at hj'
      rcases hj' with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact (Sum.inl_injective h1).symm
      · exact absurd h1 (by simp)
    have hdegR : ∀ j : Fin n,
        (((completeBipartiteGraph (Fin n) (Fin n)).deleteEdges S0).neighborSet
          (Sum.inr j)).ncard < n := by
      intro j
      have hss : ((completeBipartiteGraph (Fin n) (Fin n)).deleteEdges S0).neighborSet
          (Sum.inr j) ⊂ Set.range Sum.inl := by
        refine ⟨?_, ?_⟩
        · intro w hw
          rcases w with i | j'
          · exact ⟨i, rfl⟩
          · exact absurd hw noadj_rr
        · intro h
          have hmem : (Sum.inl i0 : Fin n ⊕ Fin n) ∈
              ((completeBipartiteGraph (Fin n) (Fin n)).deleteEdges S0).neighborSet
                (Sum.inr j) := h ⟨i0, rfl⟩
          rw [mem_neighborSet, del_adj] at hmem
          apply hmem.2
          rw [Sym2.eq_swap]
          exact ⟨j, rfl⟩
      have := Set.ncard_lt_ncard hss (Set.toFinite _)
      rwa [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
        Fintype.card_fin] at this
    have hirr : LocallyIrregular ((completeBipartiteGraph (Fin n) (Fin n)).deleteEdges S0) := by
      intro u v huv
      rcases u with i | j <;> rcases v with i' | j'
      · exact absurd huv noadj_ll
      · have hi : i ≠ i0 := by
          intro hi
          rw [del_adj] at huv
          exact huv.2 (by rw [hi]; exact ⟨j', rfl⟩)
        have hfree : ∀ j : Fin n, s(Sum.inl i, Sum.inr j) ∉ S0 :=
          fun j hj => hi (hmemS0 i j hj)
        rw [deg_inl i hfree]
        exact (hdegR j').ne'
      · have hi : i' ≠ i0 := by
          intro hi
          rw [del_adj] at huv
          exact huv.2 (by rw [hi, Sym2.eq_swap]; exact ⟨j, rfl⟩)
        have hfree : ∀ j : Fin n, s(Sum.inl i', Sum.inr j) ∉ S0 :=
          fun j hj => hi (hmemS0 i' j hj)
        rw [deg_inl i' hfree]
        exact (hdegR j).ne
      · exact absurd huv noadj_rr
    apply le_antisymm
    · exact Nat.sInf_le ⟨S0, hS0sub, hS0card, hirr⟩
    · refine le_csInf ⟨n, S0, hS0sub, hS0card, hirr⟩ ?_
      rintro k ⟨S, -, rfl, hS⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨i, hi⟩ := exists_free_left hlt
      obtain ⟨j, hj⟩ := exists_free_right (n := n) hlt
      have hadj : ((completeBipartiteGraph (Fin n) (Fin n)).deleteEdges S).Adj
          (Sum.inl i) (Sum.inr j) := by
        rw [del_adj]
        exact ⟨by simp, hi j⟩
      exact hS _ _ hadj (by rw [deg_inl i hi, deg_inr j hj])
  · apply Nat.sInf_eq_zero.2
    left
    refine ⟨∅, Set.empty_subset _, Set.ncard_empty _, ?_⟩
    intro u v huv
    rcases u with i | j <;> rcases v with i' | j'
    · exact absurd huv noadj_ll
    · rw [deg_inl i (fun _ h => by simp at h), deg_inr j' (fun _ h => by simp at h)]
      exact fun h => hnm h.symm
    · rw [deg_inl i' (fun _ h => by simp at h), deg_inr j (fun _ h => by simp at h)]
      exact hnm
    · exact absurd huv noadj_rr

end OMA.P_arxiv_2511_14514

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_14514.main := by
  exact OMA.P_arxiv_2511_14514.main_proof
