import OMAStatements.S_arxiv_2305_07301

open OMA.S_arxiv_2305_07301

private theorem closure_commutative {G : Type} [Group G] {S : Set G}
    (h : (commutingGraph G).IsClique S) : IsMulCommutative (Subgroup.closure S) := by
  apply Subgroup.isMulCommutative_closure
  intro a ha b hb
  by_cases hab : a = b
  · subst b
    rfl
  · exact (h ha hb hab).2

private theorem commutative_clique {G : Type} [Group G] {H : Subgroup G}
    (h : IsMulCommutative H) : (commutingGraph G).IsClique (H : Set G) := by
  intro a ha b hb hab
  exact ⟨hab, congrArg Subtype.val (h.is_comm.comm (⟨a, ha⟩ : H) ⟨b, hb⟩)⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_07301.main := by
  intro G _ _
  have he : {S : Set G | Maximal (commutingGraph G).IsClique S} =
      maximalAbelianCarriers G := by
    ext S
    change Maximal (commutingGraph G).IsClique S ↔
      ∃ H : Subgroup G, Maximal (fun K : Subgroup G => IsMulCommutative K) H ∧
        (H : Set G) = S
    constructor
    · intro hs
      let H := Subgroup.closure S
      have hc : IsMulCommutative H := closure_commutative hs.1
      have heq : (H : Set G) = S :=
        (hs.2 (commutative_clique hc) Subgroup.subset_closure).antisymm Subgroup.subset_closure
      refine ⟨H, ⟨hc, ?_⟩, heq⟩
      intro K hk hHK
      have hSK : S ⊆ (K : Set G) := heq ▸ hHK
      have hKS := hs.2 (commutative_clique hk) hSK
      change (K : Set G) ⊆ (H : Set G)
      rwa [heq]
    · rintro ⟨H, hh, rfl⟩
      refine ⟨commutative_clique hh.1, ?_⟩
      intro S hs hHS
      have hHC : H ≤ Subgroup.closure S := hHS.trans Subgroup.subset_closure
      exact Subgroup.subset_closure.trans (hh.2 (closure_commutative hs) hHC)
  refine ⟨he, ?_⟩
  intro a b
  rw [← he]
  constructor
  · intro hab
    have hp : (commutingGraph G).IsClique {a, b} :=
      SimpleGraph.isClique_pair.mpr (fun _ => hab)
    obtain ⟨S, hsub, hS⟩ := Finite.exists_le_maximal hp
    exact ⟨hab.1, S, hS, hsub (by simp), hsub (by simp)⟩
  · rintro ⟨hne, S, hS, ha, hb⟩
    exact hS.1 ha hb hne
