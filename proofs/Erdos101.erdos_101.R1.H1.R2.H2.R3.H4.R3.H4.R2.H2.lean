import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R2
-- Credit: @Oceanswave

/-!
Double-counting incidences `(p, L) ∈ S × A` yields `∑ p ∈ S, d(p) = 4 |A|` since each line in `A`
contains four points of `S`. For any `p ∈ S`, distinct lines in `A` through `p` meet only at `p`,
so their remaining triples in `S.erase p` are pairwise disjoint, giving `3 * d(p) ≤ |S| - 1`.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R2.H2 := by
  classical
  intro S A hA
  have hfour : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have he : ((S.filter (fun p => p ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) =
        (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext p
      simp only [Finset.mem_filter, Set.mem_inter_iff, SetLike.mem_coe, and_comm]
    rw [← Set.ncard_coe_finset, he]
    exact (hA L hL).2
  have hline : ∀ L ∈ A, ∀ {p q : EuclideanSpace ℝ (Fin 2)},
      p ∈ L → q ∈ L → p ≠ q → line[ℝ, p, q] = L := by
    intro L hL p q hp hq hne
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hA L hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne
  refine ⟨?_, ?_⟩
  · calc ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card
        = ∑ p ∈ S, ∑ L ∈ A, if p ∈ L then 1 else 0 :=
            Finset.sum_congr rfl fun p _ => Finset.card_filter (fun L => p ∈ L) A
      _ = ∑ L ∈ A, ∑ p ∈ S, if p ∈ L then 1 else 0 := Finset.sum_comm
      _ = ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card :=
            Finset.sum_congr rfl fun L _ => (Finset.card_filter (fun p => p ∈ L) S).symm
      _ = ∑ _L ∈ A, 4 := Finset.sum_congr rfl fun L hL => hfour L hL
      _ = 4 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p hp
    let P := A.filter (fun L => p ∈ L)
    let f : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)) :=
      fun L => (S.filter (fun q => q ∈ L)).erase p
    have hdisj : (P : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint f := by
      intro L hL M hM hne
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL)
      obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hM)
      refine Finset.disjoint_left.mpr fun q hqL hqM => ?_
      obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
      have hqM' := (Finset.mem_erase.mp hqM).2
      exact hne ((hline L hLA hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
        (hline M hMA hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
    have hsub : P.biUnion f ⊆ S.erase p := by
      intro q hq
      obtain ⟨L, _, hqf⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqp, hqS⟩ := Finset.mem_erase.mp hqf
      exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqS).1⟩
    calc 3 * P.card
        = ∑ _L ∈ P, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ L ∈ P, (f L).card := Finset.sum_congr rfl fun L hL => by
            obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
            dsimp only [f]
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), hfour L hLA]
      _ = (P.biUnion f).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (S.erase p).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hp
