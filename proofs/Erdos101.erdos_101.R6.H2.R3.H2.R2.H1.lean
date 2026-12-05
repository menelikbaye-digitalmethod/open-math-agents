import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3_H2_R2

/-!
# Proof of `Erdos101.erdos_101.R6.H2.R3.H2.R2.H1`

Greedy 1/5-matching extraction for max-degree-3 bipartite incidence maps.
Given a finite family `B` and maps `f1, f2` whose fibers in `B` all have size at most 3,
selecting any `b₀ ∈ B` and deleting all elements sharing `f1 b₀` or `f2 b₀` removes at most
`3 + 3 - 1 = 5` elements (since `b₀` lies in both fibers), yielding a subfamily `M ⊆ B`
with `B.card ≤ 5 * M.card` on which both `f1` and `f2` are injective.
-/

-- Step Erdos101.erdos_101.R6.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R6.H2.R3.H2.R2
-- Credit: @dicksonsam

open scoped Classical

private lemma greedy_match {α : Type*} (n : ℕ) :
    ∀ (B : Finset α) (f1 f2 : α → α),
      B.card ≤ n →
      (∀ q : α, (B.filter (fun b => f1 b = q)).card ≤ 3) →
      (∀ q : α, (B.filter (fun b => f2 b = q)).card ≤ 3) →
      ∃ M : Finset α, M ⊆ B ∧ B.card ≤ 5 * M.card ∧
        Set.InjOn f1 (M : Set α) ∧ Set.InjOn f2 (M : Set α) := by
  induction n with
  | zero =>
    intro B f1 f2 hcard _ _
    have hB : B = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hB
    exact ⟨∅, Finset.Subset.refl _, by simp, by simp, by simp⟩
  | succ n ih =>
    intro B f1 f2 hcard hf1 hf2
    rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp, by simp⟩
    · let S1 : Finset α := B.filter (fun b => f1 b = f1 b₀)
      let S2 : Finset α := B.filter (fun b => f2 b = f2 b₀)
      let K : Finset α := S1 ∪ S2
      have hb₀_S1 : b₀ ∈ S1 := Finset.mem_filter.mpr ⟨hb₀, rfl⟩
      have hb₀_S2 : b₀ ∈ S2 := Finset.mem_filter.mpr ⟨hb₀, rfl⟩
      have h_inter_pos : 0 < (S1 ∩ S2).card :=
        Finset.card_pos.mpr ⟨b₀, Finset.mem_inter.mpr ⟨hb₀_S1, hb₀_S2⟩⟩
      have h_union : K.card + (S1 ∩ S2).card = S1.card + S2.card :=
        Finset.card_union_add_card_inter S1 S2
      have hS1 : S1.card ≤ 3 := hf1 (f1 b₀)
      have hS2 : S2.card ≤ 3 := hf2 (f2 b₀)
      have hK_card : K.card ≤ 5 := by omega
      have hK_sub : K ⊆ B :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hb₀_K : b₀ ∈ K := Finset.mem_union_left _ hb₀_S1
      have hK_pos : 0 < K.card := Finset.card_pos.mpr ⟨b₀, hb₀_K⟩
      let B' : Finset α := B \ K
      have hB'_sub : B' ⊆ B := Finset.sdiff_subset
      have hB_card : B'.card + K.card = B.card := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset hK_sub]
      have hB'_le : B'.card ≤ n := by omega
      have hf1' : ∀ q : α, (B'.filter (fun b => f1 b = q)).card ≤ 3 := fun q =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hB'_sub)).trans (hf1 q)
      have hf2' : ∀ q : α, (B'.filter (fun b => f2 b = q)).card ≤ 3 := fun q =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hB'_sub)).trans (hf2 q)
      obtain ⟨M', hM'sub, hM'card, hM'inj1, hM'inj2⟩ := ih B' f1 f2 hB'_le hf1' hf2'
      have hb₀_not_M' : b₀ ∉ M' := fun h => (Finset.mem_sdiff.mp (hM'sub h)).2 hb₀_K
      have hM_card : (insert b₀ M').card = M'.card + 1 := by simp [hb₀_not_M']
      refine ⟨insert b₀ M', Finset.insert_subset hb₀ (hM'sub.trans hB'_sub), ?_, ?_, ?_⟩
      · omega
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
        · rfl
        · exfalso
          have hyB' := Finset.mem_sdiff.mp (hM'sub hy')
          exact hyB'.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyB'.1, hxy.symm⟩))
        · exfalso
          have hxB' := Finset.mem_sdiff.mp (hM'sub hx')
          exact hxB'.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxB'.1, hxy⟩))
        · exact hM'inj1 hx' hy' hxy
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
        · rfl
        · exfalso
          have hyB' := Finset.mem_sdiff.mp (hM'sub hy')
          exact hyB'.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyB'.1, hxy.symm⟩))
        · exfalso
          have hxB' := Finset.mem_sdiff.mp (hM'sub hx')
          exact hxB'.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxB'.1, hxy⟩))
        · exact hM'inj2 hx' hy' hxy

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R2.H1 := by
  intro B f1 f2 hf1 hf2
  exact greedy_match B.card B f1 f2 le_rfl (fun q => by convert hf1 q) (fun q => by convert hf2 q)
