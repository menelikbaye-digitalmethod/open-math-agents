import FormalConjectures.Wikipedia.VizingConjecture

/-!
Suen and Tarr, *An improved inequality related to Vizing's conjecture* (2012),
https://www.combinatorics.org/ojs/index.php/eljc/article/view/v19i1p8.

This proof adapts the cell argument from the prior Left to Solve proof
(PRs #1237 and #78148). In each row, the centers that occur in the product
dominating set already belong to the retained centers. The replacement count
therefore charges the uncovered cells directly to the other vertices.
-/

open SimpleGraph Finset

set_option maxHeartbeats 2000000 in
private lemma cell_count {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (D : Finset (α × β))
    (hD : (G □ H).IsDominating (D : Set (α × β))) (U : Finset α)
    (hU : G.IsNDominatingSet G.dominationNumber U) :
    ∃ W : α → Finset β, (∀ u ∈ U, H.IsDominating (W u : Set β) ∧ W u ⊆ D.image Prod.snd) ∧
      (∑ u ∈ U, (W u).card) ≤ D.card + (D.filter fun p => p.1 ∉ U).card := by
  classical
  have assign (x : α) : ∃ u ∈ U, (x ∈ U → x = u) ∧ (x = u ∨ G.Adj x u) :=
    if hx : x ∈ U then ⟨x, hx, fun _ => rfl, .inl rfl⟩
    else (hU.isDominating x).elim (fun h => (hx h).elim)
      fun ⟨u, hu, hadj⟩ => ⟨u, hu, fun h => (hx h).elim, .inr hadj⟩
  choose c hc hfix hadj using assign
  let P (u : α) := (D.filter fun p => c p.1 = u).image Prod.snd
  let C (u : α) := univ.filter fun y => y ∉ P u ∧ ∀ z ∈ P u, ¬ H.Adj y z
  let W (u : α) := P u ∪ C u
  let outside := D.filter fun p => p.1 ∉ U
  have projection (p : α × β) (hp : p ∈ D) : p.2 ∈ P (c p.1) :=
    mem_image_of_mem Prod.snd (mem_filter.mpr ⟨hp, rfl⟩)
  have horizontal (x : α) (y : β) (hy : y ∈ C (c x)) :
      ∃ z : α, (z, y) ∈ D ∧ G.Adj x z := by
    have hn := (mem_filter.mp hy).2
    rcases hD (x, y) with hp | ⟨⟨z, w⟩, hp, ha⟩
    · exact (hn.1 (projection (x, y) hp)).elim
    · rcases boxProd_adj.mp ha with ⟨ha, he⟩ | ⟨ha, he⟩
      · change y = w at he
        subst w
        exact ⟨z, hp, ha⟩
      · change x = z at he
        subst z
        exact (hn.2 w (projection (x, w) hp) ha).elim
  have row (y : β) : (U.filter fun u => y ∈ C u).card ≤
      (outside.filter fun p => p.2 = y).card := by
    let T := U.filter fun u => y ∈ C u
    let F := (outside.filter fun p => p.2 = y).image Prod.fst
    have hdom : G.IsDominating ((F ∪ (U \ T) : Finset α) : Set α) := fun x => by
      by_cases hx : c x ∈ T
      · obtain ⟨z, hz, hadjxz⟩ := horizontal x y (mem_filter.mp hx).2
        refine .inr ⟨z, ?_, hadjxz⟩
        by_cases hzU : z ∈ U
        · have hP : y ∈ P z := by simpa only [← hfix z hzU] using projection (z, y) hz
          have hzT : z ∉ T := fun h => (mem_filter.mp (mem_filter.mp h).2).2.1 hP
          exact mem_union_right _ (mem_sdiff.mpr ⟨hzU, hzT⟩)
        · have hrow : (z, y) ∈ outside.filter (fun p => p.2 = y) :=
            mem_filter.mpr ⟨mem_filter.mpr ⟨hz, hzU⟩, rfl⟩
          have hzF : z ∈ F := mem_image_of_mem Prod.fst hrow
          exact mem_union_left _ hzF
      · have hm : c x ∈ F ∪ (U \ T) := mem_union_right _ (mem_sdiff.mpr ⟨hc x, hx⟩)
        exact (hadj x).elim (fun h => .inl (h.symm ▸ hm)) (fun h => .inr ⟨c x, hm, h⟩)
    have hmin := (dominationNumber_le_of_isDominating G _ hdom).trans (card_union_le _ _)
    have hsplit : (U \ T).card + T.card = U.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have himage : F.card ≤ (outside.filter fun p => p.2 = y).card := card_image_le
    have hUc := hU.card_eq
    change T.card ≤ _
    omega
  refine ⟨W, ?_, ?_⟩
  · intro u hu
    constructor
    · intro y
      by_cases hy : y ∈ W u
      · exact .inl hy
      · right
        by_contra! hn
        exact hy (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun hp => hy (mem_union_left _ hp),
          fun z hz => hn z (mem_union_left _ hz)⟩))
    · intro y hy
      rcases mem_union.mp hy with hp | hp
      · exact (Finset.image_subset_image (f := Prod.snd)
          (Finset.filter_subset (fun p : α × β => c p.1 = u) D)) hp
      · obtain ⟨z, hz, -⟩ := horizontal u y (by simpa only [← hfix u hu] using hp)
        exact mem_image_of_mem Prod.snd hz
  · have hP : ∑ u ∈ U, (P u).card ≤ D.card :=
      (sum_le_sum fun u _ => card_image_le).trans
        (card_eq_sum_card_fiberwise fun p _ => hc p.1).ge
    have hC : ∑ u ∈ U, (C u).card ≤ outside.card := calc
      _ = ∑ y : β, (U.filter fun u => y ∈ C u).card := by
        simp only [card_eq_sum_ones, C, sum_filter, mem_filter, mem_univ, true_and]
        rw [sum_comm]
      _ ≤ ∑ y : β, (outside.filter fun p => p.2 = y).card := sum_le_sum fun y _ => row y
      _ = _ := (card_eq_sum_card_fiberwise fun p _ => mem_univ p.2).symm
    exact (sum_le_sum fun u _ => card_union_le (P u) (C u)).trans <| by
      rw [sum_add_distrib]
      exact Nat.add_le_add hP hC

private lemma sum_lower {α : Type} (U : Finset α) (f : α → ℕ) (a : ℕ)
    (h : ∀ u ∈ U, a ≤ f u) : U.card * a ≤ ∑ u ∈ U, f u := by
  simpa [sum_const, smul_eq_mul] using (sum_le_sum h)

theorem OMA.solution : type_of% @VizingConjecture.vizing_conjecture.variants.suen_tarr := by
  intro α β _ _ _ _ G H
  classical
  obtain ⟨D, hD, hDc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  obtain ⟨U, hU⟩ := exists_isNDominatingSet_dominationNumber G
  obtain ⟨W, hW, hsum⟩ := cell_count G H D hD U hU
  have hleft := min_le_left G.dominationNumber H.dominationNumber
  have hright := min_le_right G.dominationNumber H.dominationNumber
  by_cases hex : ∃ u ∈ U, (W u).card ≤ H.dominationNumber
  · obtain ⟨u, hu, hle⟩ := hex
    let T := W u
    have hT : H.IsNDominatingSet H.dominationNumber T :=
      ⟨(hW u hu).1, le_antisymm hle (dominationNumber_le_of_isDominating H T (hW u hu).1)⟩
    let E := D.image Prod.swap
    have hE : (H □ G).IsDominating (E : Set (β × α)) := by
      rintro ⟨y, x⟩
      rcases hD (x, y) with h | ⟨p, hp, ha⟩
      · exact .inl (mem_image_of_mem Prod.swap h)
      · exact .inr ⟨p.swap, mem_image_of_mem Prod.swap hp, (boxProdComm G H).map_adj_iff.mpr ha⟩
    obtain ⟨Z, hZ, hsum'⟩ := cell_count H G E hE T hT
    have count : T.card ≤ (E.filter fun p => p.1 ∈ T).card := by
      apply card_le_card_of_surjOn Prod.fst
      intro v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ((hW u hu).2 hv)
      exact ⟨p.swap, mem_filter.mpr ⟨mem_image_of_mem Prod.swap hp, hv⟩, rfl⟩
    have hlower := sum_lower T (fun y => (Z y).card) G.dominationNumber
      (fun y hy => dominationNumber_le_of_isDominating G _ (hZ y hy).1)
    have hsplit := card_filter_add_card_filter_not (s := E) (p := fun p => p.1 ∈ T)
    have hEcard : E.card = D.card := card_image_of_injective _ Prod.swap_injective
    rw [hT.card_eq, Nat.mul_comm] at hlower
    rw [hEcard] at hsum' hsplit
    have hTc := hT.card_eq
    omega
  · have hlow := sum_lower U (fun u => (W u).card) (H.dominationNumber + 1)
      (fun u hu => Nat.succ_le_of_lt (lt_of_not_ge fun h => hex ⟨u, hu, h⟩))
    rw [hU.card_eq, Nat.mul_add, Nat.mul_one] at hlow
    have hout := card_filter_le D (fun p => p.1 ∉ U)
    omega
