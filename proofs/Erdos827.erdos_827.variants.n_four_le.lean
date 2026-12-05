import FormalConjectures.ErdosProblems.«827»

/-!
Martínez and Roldán-Pensado's counting proof of `n 4 ≤ 9`.
-/

open Erdos827 EuclideanGeometry Finset

theorem OMA.solution : type_of% @Erdos827.erdos_827.variants.n_four_le := by
  classical
  refine n_le fun X hX hpos => ?_
  by_contra! hbad
  have h2d {a b c d e : ℝ²} {r s : ℝ} (hab : a ≠ b) (hcd : c ≠ d)
      (h1 : dist c a = r) (h2 : dist d a = r) (h3 : dist e a = r)
      (h4 : dist c b = s) (h5 : dist d b = s) (h6 : dist e b = s) : e = c ∨ e = d :=
    eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd h1 h2 h3 h4 h5 h6
  let Shares (E G : Finset ℝ²) := E ⊆ G ∧ E.card = 2 ∧ ∃ r, ∀ x ∈ G \ E, OnCircleOfRadius (insert x E) r
  have hmatch : ∀ G ∈ X.powersetCard 4, ∃ E, Shares E G := fun G hG => by
    obtain ⟨hGX, hGc⟩ := mem_powersetCard.mp hG
    have hb := hbad G hGX hGc
    unfold HasDistinctCircumradii at hb; push Not at hb
    obtain ⟨T, hT, U, hU, hTc, hUc, hTU, r, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hb
    have hsub : T ∪ U ⊆ G := union_subset hT hU
    have h4 : (T ∪ U).card = 4 := by
      have := card_le_card hsub
      have : 3 < (T ∪ U).card := by
        by_contra! h
        exact hTU ((eq_of_subset_of_card_le subset_union_left (hTc ▸ h)).trans
          (eq_of_subset_of_card_le subset_union_right (hUc ▸ h)).symm)
      omega
    have hfull : T ∪ U = G := eq_of_subset_of_card_le hsub (by omega)
    refine ⟨T ∩ U, inter_subset_left.trans hT, by have := card_union_add_card_inter T U; omega, r,
      fun x hx => ?_⟩
    rcases mem_union.mp (hfull ▸ (mem_sdiff.mp hx).1) with h | h
    · exact ⟨c, fun p hp => hc p (insert_subset h inter_subset_left hp)⟩
    · exact ⟨d, fun p hp => hd p (insert_subset h inter_subset_right hp)⟩
  choose! f hf using hmatch
  let fiber (E : Finset ℝ²) := (X.powersetCard 4).filter (f · = E)
  have hfiber : ∀ E ∈ X.powersetCard 2, (fiber E).card ≤ 3 := fun E hE => by
    obtain ⟨hEX, hEc⟩ := mem_powersetCard.mp hE
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hEc
    have hno4 {u v c : ℝ²} {r : ℝ} (huX : u ∈ X) (hvX : v ∈ X) (hu : u ∉ ({a, b} : Finset ℝ²))
        (hv : v ∉ ({a, b} : Finset ℝ²)) (huv : u ≠ v)
        (huc : ∀ w ∈ insert u ({a, b} : Finset ℝ²), dist w c = r)
        (hvc : ∀ w ∈ insert v ({a, b} : Finset ℝ²), dist w c = r) : False :=
      hpos.2 ((insert u (insert v ({a, b} : Finset ℝ²)) : Finset ℝ²) : Set ℝ²)
        (coe_subset.mpr (insert_subset huX (insert_subset hvX hEX)))
        (by rw [Set.ncard_coe_finset, card_insert_of_notMem (by simp [huv, hu]),
              card_insert_of_notMem hv, card_pair hab])
        ⟨c, r, fun w hw => by
          rcases mem_insert.mp (mem_coe.mp hw) with rfl | hw
          · exact huc _ (mem_insert_self ..)
          · exact hvc w hw⟩
    have hpair : (fiber {a, b} : Set (Finset ℝ²)).PairwiseDisjoint (· \ {a, b}) := by
      intro G hG H hH hGH
      obtain ⟨hG4, hGf⟩ := mem_filter.mp hG; obtain ⟨hH4, hHf⟩ := mem_filter.mp hH
      obtain ⟨hGX, hGc⟩ := mem_powersetCard.mp hG4; obtain ⟨hHX, hHc⟩ := mem_powersetCard.mp hH4
      obtain ⟨hEG, _, r, hr⟩ := hGf ▸ hf G hG4; obtain ⟨hEH, _, s, hs⟩ := hHf ▸ hf H hH4
      refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨hxG, hxE⟩ := mem_sdiff.mp hx
      have hrs : r = s := by
        obtain ⟨c, hc⟩ := hr x hx; obtain ⟨d, hd⟩ := hs x hx'
        by_cases hcd : c = d
        · exact (hc x (by simp)).symm.trans (hcd ▸ hd x (by simp))
        · rcases h2d hcd hab (hc a (by simp)) (hc b (by simp)) (hc x (by simp))
            (hd a (by simp)) (hd b (by simp)) (hd x (by simp)) with h | h <;>
            exact absurd (by simp [h]) hxE
      subst s
      have hother : ∀ S : Finset ℝ², S.card = 2 → x ∈ S → ∃ y ∈ S, y ≠ x ∧ S = {x, y} :=
        fun S hSc hxS => by
          obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hSc
          rcases (by simpa using hxS : x = u ∨ x = v) with rfl | rfl
          · exact ⟨v, by simp, huv.symm, rfl⟩
          · exact ⟨u, by simp, huv, by ext; simp [or_comm]⟩
      obtain ⟨y, hy, hyx, hyS⟩ := hother (G \ {a, b}) (by rw [card_sdiff_of_subset hEG, hGc, card_pair hab]) hx
      obtain ⟨z, hz, hzx, hzS⟩ := hother (H \ {a, b}) (by rw [card_sdiff_of_subset hEH, hHc, card_pair hab]) hx'
      have hyz : y ≠ z := fun h => hGH (by
        rw [← sdiff_union_of_subset hEG, ← sdiff_union_of_subset hEH, hyS, hzS, h])
      obtain ⟨c, hc⟩ := hr x hx; obtain ⟨d, hd⟩ := hr y hy; obtain ⟨e, he⟩ := hs z hz
      obtain ⟨hyG, hyE⟩ := mem_sdiff.mp hy; obtain ⟨hzH, hzE⟩ := mem_sdiff.mp hz
      have hcd : c ≠ d := fun h => hno4 (hGX hxG) (hGX hyG) hxE hyE hyx.symm hc (h ▸ hd)
      rcases h2d hab hcd ((dist_comm ..).trans (hc a (by simp))) ((dist_comm ..).trans (hd a (by simp)))
        ((dist_comm ..).trans (he a (by simp))) ((dist_comm ..).trans (hc b (by simp)))
        ((dist_comm ..).trans (hd b (by simp))) ((dist_comm ..).trans (he b (by simp))) with h | h
      · exact hno4 (hGX hxG) (hHX hzH) hxE hzE hzx.symm hc (h ▸ he)
      · exact hno4 (hGX hyG) (hHX hzH) hyE hzE hyz hd (h ▸ he)
    have hle := card_le_card (show (fiber {a, b}).biUnion (· \ {a, b}) ⊆ X \ {a, b} from
      biUnion_subset.mpr fun G hG => sdiff_subset_sdiff (mem_powersetCard.mp (mem_filter.mp hG).1).1 Subset.rfl)
    rw [card_biUnion hpair, card_sdiff_of_subset hEX, hX, card_pair hab] at hle
    have hsum : ∑ G ∈ fiber {a, b}, (G \ {a, b}).card = (fiber {a, b}).card * 2 := by
      rw [sum_congr rfl fun G hG => by
        obtain ⟨hG4, hGf⟩ := mem_filter.mp hG
        rw [card_sdiff_of_subset (hGf ▸ hf G hG4).1, (mem_powersetCard.mp hG4).2, card_pair hab],
        sum_const, smul_eq_mul]
    omega
  have hsum := card_eq_sum_card_fiberwise (f := f) (s := X.powersetCard 4) (t := X.powersetCard 2)
    fun G hG => mem_powersetCard.mpr ⟨(hf G hG).1.trans (mem_powersetCard.mp hG).1, (hf G hG).2.1⟩
  have hle := (sum_le_sum hfiber).trans_eq (by rw [sum_const, smul_eq_mul, card_powersetCard, hX])
  rw [card_powersetCard, hX] at hsum
  dsimp [fiber] at hle
  have : Nat.choose 9 4 = 126 := by decide
  have : Nat.choose 9 2 = 36 := by decide
  omega
