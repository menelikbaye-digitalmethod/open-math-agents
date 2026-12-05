import OMAStatements.S_mo_127176

namespace OMA.P_mo_127176

open Finset

lemma hall_cond (n m : ℕ) (lo hi : Fin m → ℕ)
    (hcond : ∀ x y : ℕ, (univ.filter (fun b => Icc (lo b) (hi b) ⊆ Icc x y)).card ≤
      (Icc x y ∩ Icc 1 n).card) :
    ∀ S : Finset (Fin m), S.card ≤ (S.biUnion (fun b => Icc (lo b) (hi b))).card := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    set U := S.biUnion (fun b => Icc (lo b) (hi b)) with hU
    rcases U.eq_empty_or_nonempty with hUe | hUn
    · have h10 := hcond 1 0
      have hIcc : Icc 1 0 = (∅ : Finset ℕ) := by simp
      have h0 : (Icc 1 0 ∩ Icc 1 n).card = 0 := by rw [hIcc]; simp
      have h10' : (univ.filter (fun b => Icc (lo b) (hi b) ⊆ Icc 1 0)).card = 0 := by omega
      rw [card_eq_zero] at h10'
      have : S ⊆ univ.filter (fun b => Icc (lo b) (hi b) ⊆ Icc 1 0) := by
        intro b hb
        simp only [mem_filter, mem_univ, true_and]
        intro v hv
        have : v ∈ U := mem_biUnion.mpr ⟨b, hb, hv⟩
        rw [hUe] at this
        exact absurd this (notMem_empty v)
      rw [h10'] at this
      rw [subset_empty] at this
      rw [this]; simp
    · set x := U.min' hUn with hx
      have hex : ∃ z, x ≤ z ∧ z + 1 ∉ U := by
        refine ⟨U.max' hUn, U.min'_le _ (U.max'_mem hUn), ?_⟩
        intro h
        have := U.le_max' _ h
        omega
      classical
      set y := Nat.find hex with hy
      have hyspec : x ≤ y ∧ y + 1 ∉ U := Nat.find_spec hex
      have hrun : ∀ d, x + d ≤ y → x + d ∈ U := by
        intro d
        induction d with
        | zero => intro _; simpa using U.min'_mem hUn
        | succ d ihd =>
          intro hd
          have h1 := ihd (by omega)
          have hlt : x + d < y := by omega
          have hnp := Nat.find_min hex hlt
          simp only [not_and, not_not] at hnp
          have := hnp (by omega)
          rwa [show x + (d + 1) = x + d + 1 by ring]
      have hIccU : Icc x y ⊆ U := by
        intro w hw
        rw [mem_Icc] at hw
        have := hrun (w - x) (by omega)
        rwa [show x + (w - x) = w by omega] at this
      have hAU : ∀ b ∈ S, Icc (lo b) (hi b) ⊆ U := fun b hb v hv => mem_biUnion.mpr ⟨b, hb, hv⟩
      have hin : ∀ b ∈ S, ∀ w ∈ Icc (lo b) (hi b), w ≤ y → Icc (lo b) (hi b) ⊆ Icc x y := by
        intro b hb w hw hwy v hv
        have hvU := hAU b hb hv
        have hxv : x ≤ v := U.min'_le v hvU
        rw [mem_Icc] at hw hv ⊢
        refine ⟨hxv, ?_⟩
        by_contra hvy
        apply hyspec.2
        apply hAU b hb
        rw [mem_Icc]
        omega
      have hout : ∀ b ∈ S, ¬ Icc (lo b) (hi b) ⊆ Icc x y → Icc (lo b) (hi b) ⊆ U \ Icc x y := by
        intro b hb hnot v hv
        rw [mem_sdiff]
        refine ⟨hAU b hb hv, ?_⟩
        intro hvI
        exact hnot (hin b hb v hv (mem_Icc.mp hvI).2)
      set S1 := S.filter (fun b => Icc (lo b) (hi b) ⊆ Icc x y) with hS1
      set S2 := S.filter (fun b => ¬ Icc (lo b) (hi b) ⊆ Icc x y) with hS2
      have hsplit : S1.card + S2.card = S.card := card_filter_add_card_filter_not _
      obtain ⟨b0, hb0S, hb0x⟩ := mem_biUnion.mp (U.min'_mem hUn)
      have hb0in : Icc (lo b0) (hi b0) ⊆ Icc x y :=
        hin b0 hb0S _ hb0x (by rw [← hx]; exact hyspec.1)
      have hS2ss : S2 ⊂ S := by
        refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨b0, hb0S, ?_⟩
        simp only [mem_filter, not_and, not_not]
        intro _; exact hb0in
      have ih2 := ih S2 hS2ss
      have h2 : (S2.biUnion (fun b => Icc (lo b) (hi b))).card ≤ (U \ Icc x y).card := by
        apply card_le_card
        apply biUnion_subset.mpr
        intro b hb
        rw [hS2, mem_filter] at hb
        exact hout b hb.1 hb.2
      have h1 : S1.card ≤ (Icc x y).card := by
        calc S1.card ≤ (univ.filter (fun b => Icc (lo b) (hi b) ⊆ Icc x y)).card := by
              apply card_le_card
              intro b hb
              rw [hS1, mem_filter] at hb
              simp [hb.2]
          _ ≤ (Icc x y ∩ Icc 1 n).card := hcond x y
          _ ≤ (Icc x y).card := card_le_card inter_subset_left
      have hU' : (U \ Icc x y).card + (Icc x y).card = U.card := card_sdiff_add_card_eq_card hIccU
      omega

theorem solution_main : type_of% @OMA.S_mo_127176.main := by
  intro n m lo hi _ hno
  by_contra hcon
  push Not at hcon
  apply hno
  exact (Finset.all_card_le_biUnion_card_iff_exists_injective (fun b => Icc (lo b) (hi b))).mp
    (hall_cond n m lo hi hcon)

end OMA.P_mo_127176

theorem OMA.solution : type_of% @OMA.S_mo_127176.main := OMA.P_mo_127176.solution_main
