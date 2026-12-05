import OMAStatements.S_mo_118135

namespace OMA.X_mo_118135

open Finset OMA.S_mo_118135

private theorem count_eq (n d m : ℕ) (B : Finset (V n)) :
    exactCount n d m B =
      (((flats n d).powersetCard m).filter
        (fun H ↦ univ \ H.biUnion id = B)).card := by
  classical
  let T := (flats n d).powersetCard m
  have hsub (C : Finset (V n)) :
      (avoid n d (B ∪ C)).powersetCard m =
        T.filter (fun H ↦ Disjoint (H.biUnion id) (B ∪ C)) := by
    ext H
    simp only [avoid, T, mem_powersetCard, mem_filter, subset_iff, disjoint_left, mem_biUnion, id_eq]
    constructor
    · rintro ⟨h, hc⟩
      exact ⟨⟨fun F hF ↦ (h hF).1, hc⟩, fun x ⟨F, hF, hx⟩ ↦ (h hF).2 hx⟩
    · rintro ⟨⟨h, hc⟩, hd⟩
      exact ⟨fun F hF ↦ ⟨h hF, fun x hx ↦ hd ⟨F, hF, hx⟩⟩, hc⟩
  have hexpand (C : Finset (V n)) :
      ((avoid n d (B ∪ C)).card.choose m : ℤ) =
        ∑ H ∈ T, if Disjoint (H.biUnion id) (B ∪ C) then (1 : ℤ) else 0 := by
    rw [← card_powersetCard, hsub, ← sum_filter]
    simp
  have hinner (H : Finset (Finset (V n))) :
      (∑ C ∈ (univ \ B).powerset,
        if Disjoint (H.biUnion id) (B ∪ C) then (-1 : ℤ) ^ C.card else 0) =
        if univ \ H.biUnion id = B then 1 else 0 := by
    let S := H.biUnion id
    change (∑ C ∈ (univ \ B).powerset, if Disjoint S (B ∪ C) then (-1 : ℤ) ^ C.card else 0) =
      if univ \ S = B then 1 else 0
    by_cases hd : Disjoint S B
    · have hfilter : ((univ \ B).powerset.filter fun C ↦ Disjoint S (B ∪ C)) =
          ((univ \ B) \ S).powerset := by
        ext C
        simp only [mem_filter, mem_powerset, disjoint_union_right]
        rw [and_iff_right hd]
        constructor
        · rintro ⟨hC, hS⟩ x hx
          exact mem_sdiff.2 ⟨hC hx, fun hxs ↦ disjoint_left.1 hS hxs hx⟩
        · intro hC
          exact ⟨fun x hx ↦ (mem_sdiff.1 (hC hx)).1,
            disjoint_left.2 fun x hxs hx ↦ (mem_sdiff.1 (hC hx)).2 hxs⟩
      have heq : (univ \ B) \ S = ∅ ↔ univ \ S = B := by
        rw [eq_empty_iff_forall_notMem]
        constructor
        · intro h
          ext x
          simp only [mem_sdiff, mem_univ, true_and]
          exact ⟨fun hx ↦ by
            by_contra hxb
            exact h x (by simp [hx, hxb]), fun hb hs ↦ disjoint_left.1 hd hs hb⟩
        · intro h x hx
          have hxs := (mem_sdiff.1 hx).2
          have hxb := (mem_sdiff.1 (mem_sdiff.1 hx).1).2
          exact hxb (h ▸ mem_sdiff.2 ⟨mem_univ x, hxs⟩)
      rw [← sum_filter, hfilter, sum_powerset_neg_one_pow_card]
      simp only [heq]
    · have hn (C : Finset (V n)) : ¬ Disjoint S (B ∪ C) :=
        fun h ↦ hd (h.mono_right subset_union_left)
      have hne : univ \ S ≠ B := by
        intro h
        exact hd (h ▸ disjoint_sdiff)
      simp [hn, hne]
  calc
    exactCount n d m B =
        ∑ C ∈ (univ \ B).powerset, ∑ H ∈ T,
          if Disjoint (H.biUnion id) (B ∪ C) then (-1 : ℤ) ^ C.card else 0 := by
      unfold exactCount
      simp_rw [hexpand, mul_sum, mul_ite, mul_one, mul_zero]
    _ = ∑ H ∈ T, ∑ C ∈ (univ \ B).powerset,
        if Disjoint (H.biUnion id) (B ∪ C) then (-1 : ℤ) ^ C.card else 0 := sum_comm
    _ = _ := by simp_rw [hinner, ← sum_filter]; simp [T]

end OMA.X_mo_118135

open OMA.S_mo_118135

theorem OMA.solution : type_of% @OMA.S_mo_118135.main := by
  classical
  intro n d k m _ _
  constructor
  · rintro ⟨H, hH, hm, hk⟩
    let B := Finset.univ \ H.biUnion id
    refine ⟨B, hk, ?_⟩
    rw [OMA.X_mo_118135.count_eq, Int.natCast_pos, Finset.card_pos]
    exact ⟨H, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hH, hm⟩, rfl⟩⟩
  · rintro ⟨B, hk, hB⟩
    rw [OMA.X_mo_118135.count_eq, Int.natCast_pos, Finset.card_pos] at hB
    obtain ⟨H, hH⟩ := hB
    obtain ⟨hHm, hHB⟩ := Finset.mem_filter.1 hH
    obtain ⟨hHf, hm⟩ := Finset.mem_powersetCard.1 hHm
    exact ⟨H, hHf, hm, hHB ▸ hk⟩
