import OMAStatements.S_oeis_a367119

open Finset OMA.S_oeis_a367119
namespace OMA.P_oeis_a367119

lemma point_card (n : ℕ) : Fintype.card (Point n) = 3*n+3 := by
  simp [Point]; omega

lemma side_card (n : ℕ) (i : Fin 3) : (side n i).card = n+2 := by
  simp [side]; omega

lemma side_inter_card (n : ℕ) (i j : Fin 3) (h : i ≠ j) :
    (side n i ∩ side n j).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      simp [side] at hp hq
      congr 1
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      have hp' := p.isLt
      have hq' := q.isLt
      have hij : i.val ≠ j.val := fun hh => h (Fin.ext hh)
      have hip : p.val ≠ i.val := fun hh => hp.1 (Fin.ext hh)
      have hjp : p.val ≠ j.val := fun hh => hp.2 (Fin.ext hh)
      have hiq : q.val ≠ i.val := fun hh => hq.1 (Fin.ext hh)
      have hjq : q.val ≠ j.val := fun hh => hq.2 (Fin.ext hh)
      omega
    | inr q =>
      simp only [mem_inter, side, inr_mem_disjSum, mem_product, mem_singleton, mem_univ, and_true] at hq
      exact False.elim (h (hq.1.symm.trans hq.2))
  | inr p =>
    simp only [mem_inter, side, inr_mem_disjSum, mem_product, mem_singleton, mem_univ, and_true] at hp
    exact False.elim (h (hp.1.symm.trans hp.2))

lemma card_split {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (k l : ℕ) :
    ((univ.powersetCard (k+l)).filter fun q => (q ∩ s).card = k).card =
      s.card.choose k * (Fintype.card α - s.card).choose l := by
  classical
  have h : ((univ.powersetCard (k+l)).filter fun q => (q ∩ s).card = k).card =
      (s.powersetCard k ×ˢ (univ \ s).powersetCard l).card := by
    apply card_bij (fun q _ => (q ∩ s, q \ s))
    · intro q hq
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hq
      simp only [mem_product, mem_powersetCard]
      refine ⟨⟨inter_subset_right, hq.2⟩, ⟨?_, ?_⟩⟩
      · intro x hx
        simp only [mem_sdiff, mem_univ, true_and]
        exact (mem_sdiff.mp hx).2
      · have := card_inter_add_card_sdiff q s
        omega
    · intro q hq r hr he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      ext x
      have h1' := congrArg (fun t => x ∈ t) h1
      have h2' := congrArg (fun t => x ∈ t) h2
      simp only [mem_inter, mem_sdiff] at h1' h2'
      tauto
    · rintro ⟨u,v⟩ huv
      simp only [mem_product, mem_powersetCard] at huv
      have hd : Disjoint u v := by
        apply disjoint_left.mpr
        intro x hx hxv
        exact (mem_sdiff.mp (huv.2.1 hxv)).2 (huv.1.1 hx)
      have hu : (u ∪ v) ∩ s = u := by
        ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx, hs⟩
          rcases hx with hx | hx
          · exact hx
          · exact False.elim ((mem_sdiff.mp (huv.2.1 hx)).2 hs)
        · intro hx
          exact ⟨Or.inl hx, huv.1.1 hx⟩
      have hv : (u ∪ v) \ s = v := by
        ext x
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hx, hs⟩
          exact hx.resolve_left (fun hx => hs (huv.1.1 hx))
        · intro hx
          exact ⟨Or.inr hx, (mem_sdiff.mp (huv.2.1 hx)).2⟩
      refine ⟨u ∪ v, ?_, ?_⟩
      · simp only [mem_filter, mem_powersetCard, subset_univ, true_and, hu]
        rw [card_union_of_disjoint hd, huv.1.2, huv.2.2]
        exact ⟨rfl, rfl⟩
      · exact Prod.ext hu hv
  rw [h, card_product, card_powersetCard, card_powersetCard,
    card_sdiff_of_subset (subset_univ _), card_univ]

lemma bad_card {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    ((univ.powersetCard 4).filter fun q => 2 < (q ∩ s).card).card =
      s.card.choose 4 + s.card.choose 3 * (Fintype.card α - s.card) := by
  classical
  have he : (univ.powersetCard 4).filter (fun q => 2 < (q ∩ s).card) =
      ((univ.powersetCard 4).filter fun q => (q ∩ s).card = 3) ∪
      ((univ.powersetCard 4).filter fun q => (q ∩ s).card = 4) := by
    ext q
    simp only [mem_filter, mem_union]
    have hh : q ∈ (univ : Finset α).powersetCard 4 → (q ∩ s).card ≤ 4 := by
      intro hq
      simpa [(mem_powersetCard.mp hq).2] using card_le_card (inter_subset_left : q ∩ s ⊆ q)
    by_cases hq : q ∈ (univ : Finset α).powersetCard 4
    · have hhq := hh hq
      simp only [hq, true_and]
      omega
    · simp [hq]
  rw [he, card_union_of_disjoint]
  · have h3 := card_split s 3 1
    have h4 := card_split s 4 0
    norm_num only [Nat.add_zero, Nat.reduceAdd, Nat.choose_one_right, Nat.choose_zero_right,
      mul_one] at h3 h4
    rw [h3, h4, add_comm]
  · apply disjoint_left.mpr
    intro q h3 h4
    simp only [mem_filter] at h3 h4
    omega

lemma chords_count (n : ℕ) :
    (chords n).card + 3 * (n+2).choose 2 = (3*n+3).choose 2 := by
  classical
  have hd : ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
      (fun i => (side n i).powersetCard 2) := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro c hc hc'
    have hci := mem_powersetCard.mp hc
    have hcj := mem_powersetCard.mp hc'
    have hh := card_le_card (subset_inter hci.1 hcj.1)
    have := side_inter_card n i j hij
    omega
  have he : ((univ.powersetCard 2).filter fun c => ¬ ∀ i : Fin 3, ¬ c ⊆ side n i) =
      univ.biUnion (fun i => (side n i).powersetCard 2) := by
    ext c
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, not_forall,
      not_not, mem_biUnion, mem_univ, true_and]
    tauto
  have hh := card_filter_add_card_filter_not (s := (univ : Finset (Point n)).powersetCard 2)
    (fun c => ∀ i : Fin 3, ¬ c ⊆ side n i)
  rw [he, card_biUnion hd] at hh
  simpa [chords, card_powersetCard, side_card, point_card, add_comm] using hh

lemma crossings_count (n : ℕ) :
    (crossings n).card + 3 * ((n+2).choose 4 + (n+2).choose 3 * (2*n+1)) =
      (3*n+3).choose 4 := by
  classical
  let B := fun i : Fin 3 => (univ.powersetCard 4).filter
    fun q : Finset (Point n) => 2 < (q ∩ side n i).card
  have hd : ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint B := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro q hqi hqj
    simp only [B, mem_filter, mem_powersetCard, subset_univ, true_and] at hqi hqj
    have hu : (q ∩ side n i) ∪ (q ∩ side n j) ⊆ q :=
      union_subset inter_subset_left inter_subset_left
    have hI : (q ∩ side n i) ∩ (q ∩ side n j) ⊆ side n i ∩ side n j := by
      intro x hx
      simp only [mem_inter] at hx ⊢
      exact ⟨hx.1.2, hx.2.2⟩
    have huc := card_le_card hu
    have hic := card_le_card hI
    have hs := side_inter_card n i j hij
    have hcard := card_union_add_card_inter (q ∩ side n i) (q ∩ side n j)
    omega
  have he : ((univ.powersetCard 4).filter fun q =>
      ¬ ∀ i : Fin 3, (q ∩ side n i).card ≤ 2) = univ.biUnion B := by
    ext q
    simp only [B, mem_filter, mem_biUnion, mem_univ, true_and, not_forall, not_le]
    tauto
  have hB : ∀ i : Fin 3, (B i).card =
      (n+2).choose 4 + (n+2).choose 3 * (2*n+1) := by
    intro i
    dsimp [B]
    rw [bad_card, side_card, point_card]
    congr 2
    omega
  have hh := card_filter_add_card_filter_not (s := (univ : Finset (Point n)).powersetCard 4)
    (fun q => ∀ i : Fin 3, (q ∩ side n i).card ≤ 2)
  rw [he, card_biUnion hd] at hh
  simpa [crossings, card_powersetCard, hB, point_card, add_comm] using hh

lemma result (n : ℕ) :
    (a n : ℚ) = (3 / 2 : ℚ) * (3 * (n : ℚ)^4 + 4 * (n : ℚ)^3 +
      3 * (n : ℚ)^2 + 4 * (n : ℚ) + 2) := by
  have hd : ((chords n).card : ℚ) + 3 * ((n+2).choose 2 : ℚ) =
      ((3*n+3).choose 2 : ℚ) := by exact_mod_cast chords_count n
  have hx : ((crossings n).card : ℚ) +
      3 * (((n+2).choose 4 : ℚ) + ((n+2).choose 3 : ℚ) * (2*(n:ℚ)+1)) =
      ((3*n+3).choose 4 : ℚ) := by exact_mod_cast crossings_count n
  norm_num [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right] at hd hx
  simp only [a, point_card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

end OMA.P_oeis_a367119

theorem OMA.solution : type_of% @OMA.S_oeis_a367119.main := by
  intro n
  exact OMA.P_oeis_a367119.result n
