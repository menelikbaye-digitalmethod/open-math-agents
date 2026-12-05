import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R3
-- Credit: @Oceanswave

/-!
Pencil bound for four-point lines through a point `p ∈ S`: each line `L ∈ A` passing through `p`
contains exactly 3 other points of `S` in `Q L := (S.erase p).filter (· ∈ L)`. Distinct lines
through `p` cannot share any second point, so the sets `Q L` are pairwise disjoint subsets of
`S.erase p`, giving `3 * (A.filter (fun L => p ∈ L)).card ≤ (S.erase p).card = S.card - 1`.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R3.H1 := by
  classical
  intro S _ A hA p hpS
  let Ap := A.filter (fun L => p ∈ L)
  let Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) →
      Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun L => (S.erase p).filter (fun q => q ∈ L)
  have hQcard : ∀ L ∈ Ap, (Q L).card = 3 := by
    intro L hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
    have hpL : p ∈ L := (Finset.mem_filter.mp hL).2
    have hL' := hA L hLA
    dsimp only [EuclideanGeometry.linesWithPointsFor] at hL'
    have hset : ((S.filter (fun q => q ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) =
        (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext q
      simp only [Finset.mem_filter, Set.mem_inter_iff, SetLike.mem_coe]
      exact and_comm
    have hcard4 : (S.filter (fun q => q ∈ L)).card = 4 := by
      rw [← Set.ncard_coe_finset, hset]
      exact hL'.2
    have hQeq : Q L = (S.filter (fun q => q ∈ L)).erase p := by
      ext q
      simp only [Q, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, hqS⟩, hqL⟩
        exact ⟨hne, hqS, hqL⟩
      · rintro ⟨hne, hqS, hqL⟩
        exact ⟨⟨hne, hqS⟩, hqL⟩
    have hp_in : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpS, hpL⟩
    rw [hQeq, Finset.card_erase_of_mem hp_in, hcard4]
  have hdisj :
      (Ap : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint Q := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (Q L₁) (Q L₂)
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    have hL₁' := Finset.mem_filter.mp (Finset.mem_coe.mp hL₁)
    have hL₂' := Finset.mem_filter.mp (Finset.mem_coe.mp hL₂)
    have hq₁' := Finset.mem_filter.mp hq₁
    have hq₂' := Finset.mem_filter.mp hq₂
    have hpq : p ≠ q := (Finset.mem_erase.mp hq₁'.1).1.symm
    have h1mem := hA L₁ hL₁'.1
    have h2mem := hA L₂ hL₂'.1
    dsimp only [EuclideanGeometry.linesWithPointsFor] at h1mem h2mem
    obtain ⟨⟨a₁, _, b₁, _, _, hL₁eq⟩, _⟩ := h1mem
    obtain ⟨⟨a₂, _, b₂, _, _, hL₂eq⟩, _⟩ := h2mem
    have heq₁ : affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) = L₁ := by
      rw [← hL₁eq]
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne
        (by rw [hL₁eq]; exact hL₁'.2) (by rw [hL₁eq]; exact hq₁'.2) hpq
    have heq₂ : affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) = L₂ := by
      rw [← hL₂eq]
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne
        (by rw [hL₂eq]; exact hL₂'.2) (by rw [hL₂eq]; exact hq₂'.2) hpq
    exact hne (heq₁.symm.trans heq₂)
  have hsub : Ap.biUnion Q ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hqL).1
  have hle : 3 * Ap.card ≤ (S.erase p).card := by
    calc
      3 * Ap.card = Ap.card * 3 := mul_comm _ _
      _ = ∑ _L ∈ Ap, 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ L ∈ Ap, (Q L).card := Finset.sum_congr rfl (fun L hL => (hQcard L hL).symm)
      _ = (Ap.biUnion Q).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (S.erase p).card := Finset.card_le_card hsub
  have herase : (S.erase p).card + 1 = S.card := by
    rw [Finset.card_erase_of_mem hpS]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p, hpS⟩)
  change 3 * Ap.card + 1 ≤ S.card
  omega
