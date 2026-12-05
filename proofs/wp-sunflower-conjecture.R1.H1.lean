import OMAReductions.R_wp_sunflower_conjecture_R1
open Finset

-- Credit: @Oceanswave

/-!
Proves `wp-sunflower-conjecture.R1.H1`: lifts the reduced constant `C₀` to `C = max C₀ r`,
discharges `k = 0` (at most one empty set) and `k = 1` (any `r` distinct singletons form a
sunflower with core `∅`), and for `k ≥ 2` compresses `F` onto its union `U = F.biUnion id`
via `Fintype.equivFinOfCardEq`, lifting the resulting sunflower back through `map`.
-/

theorem OMA.solution : OMA.R_wp_sunflower_conjecture_R1.H1 := by
  intro h2 r hr
  obtain ⟨C₀, hC₀⟩ := h2 r hr
  refine ⟨max C₀ r, fun k n F hunif hcard => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hle : F.card ≤ 1 := card_le_one.mpr fun A hA B hB => by
      rw [card_eq_zero.mp (hunif A hA), card_eq_zero.mp (hunif B hB)]
    have : (max C₀ r) ^ 0 = 1 := pow_zero _
    omega
  · by_cases hk1 : k = 1
    · subst hk1
      have hrle : r ≤ F.card := by
        have h1 : r ≤ max C₀ r := le_max_right C₀ r
        have h2' : (max C₀ r) ^ 1 = max C₀ r := pow_one _
        omega
      obtain ⟨G, hGF, hGcard⟩ := exists_subset_card_eq hrle
      refine ⟨G, hGF, hGcard, ∅, fun A hA B hB hAB => ?_⟩
      obtain ⟨a, ha⟩ := card_eq_one.mp (hunif A (hGF hA))
      obtain ⟨b, hb⟩ := card_eq_one.mp (hunif B (hGF hB))
      have hab : a ≠ b := fun h => hAB (by rw [ha, hb, h])
      ext x
      simp only [ha, hb, mem_inter, mem_singleton, notMem_empty,
        iff_false, not_and]
      rintro rfl hxb
      exact hab hxb
    · have hk2 : 2 ≤ k := by omega
      have hcard₀ : C₀ ^ k < F.card :=
        lt_of_le_of_lt (Nat.pow_le_pow_left (le_max_left C₀ r) k) hcard
      have hFpos : 0 < F.card := lt_of_le_of_lt (Nat.zero_le _) hcard₀
      obtain ⟨A₀, hA₀⟩ := card_pos.mp hFpos
      have hA₀pos : 0 < A₀.card := by
        rw [hunif A₀ hA₀]
        omega
      obtain ⟨x₀, hx₀⟩ := card_pos.mp hA₀pos
      let U : Finset (Fin n) := F.biUnion id
      let m : ℕ := U.card
      have hm1 : 1 ≤ m := by
        have hx₀U : x₀ ∈ U := mem_biUnion.mpr ⟨A₀, hA₀, hx₀⟩
        exact Nat.succ_le_of_lt (card_pos.mpr ⟨x₀, hx₀U⟩)
      let e : {x : Fin n // x ∈ U} ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe U)
      let ι : Fin m ↪ Fin n :=
        ⟨fun i => (e.symm i).1, fun i j hij => e.symm.injective (Subtype.ext hij)⟩
      let pull : Finset (Fin n) → Finset (Fin m) :=
        fun A => univ.filter (fun i : Fin m => ι i ∈ A)
      have hmap_pull : ∀ A ∈ F, (pull A).map ι = A := by
        intro A hA
        ext x
        simp only [mem_map, mem_filter, mem_univ, true_and, pull]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact hi
        · intro hx
          have hxU : x ∈ U := mem_biUnion.mpr ⟨A, hA, hx⟩
          refine ⟨e ⟨x, hxU⟩, ?_, ?_⟩
          · show (e.symm (e ⟨x, hxU⟩)).1 ∈ A
            rw [e.symm_apply_apply]
            exact hx
          · show (e.symm (e ⟨x, hxU⟩)).1 = x
            rw [e.symm_apply_apply]
      have hinj : Set.InjOn pull (F : Set (Finset (Fin n))) := by
        intro A hA B hB hAB
        have hA' : A ∈ F := mem_coe.mp hA
        have hB' : B ∈ F := mem_coe.mp hB
        rw [← hmap_pull A hA', ← hmap_pull B hB', hAB]
      let F' : Finset (Finset (Fin m)) := F.image pull
      have hF'card : F'.card = F.card := card_image_of_injOn hinj
      have hunif' : ∀ A' ∈ F', A'.card = k := by
        intro A' hA'
        obtain ⟨A, hAF, rfl⟩ := mem_image.mp hA'
        have hcm : ((pull A).map ι).card = (pull A).card := card_map ι
        rw [hmap_pull A hAF] at hcm
        rw [← hcm, hunif A hAF]
      have hcover' : F'.biUnion id = univ := by
        ext i
        simp only [mem_biUnion, id_eq, mem_univ, iff_true]
        have hiU : ι i ∈ U := (e.symm i).2
        obtain ⟨A, hAF, hiA⟩ := mem_biUnion.mp hiU
        refine ⟨pull A, mem_image.mpr ⟨A, hAF, rfl⟩, ?_⟩
        exact mem_filter.mpr ⟨mem_univ i, hiA⟩
      have hcard' : C₀ ^ k < F'.card := by
        rw [hF'card]
        exact hcard₀
      obtain ⟨G', hG'F', hG'card, Y', hY'⟩ := hC₀ k m hk2 hm1 F' hunif' hcover' hcard'
      let mapEmb : Finset (Fin m) ↪ Finset (Fin n) := ⟨map ι, map_injective ι⟩
      refine ⟨G'.map mapEmb, ?_, ?_, Y'.map ι, ?_⟩
      · intro A hA
        obtain ⟨A', hA'G', rfl⟩ := mem_map.mp hA
        obtain ⟨B, hBF, rfl⟩ := mem_image.mp (hG'F' hA'G')
        show (pull B).map ι ∈ F
        rw [hmap_pull B hBF]
        exact hBF
      · rw [card_map, hG'card]
      · intro A hA B hB hAB
        obtain ⟨A', hA'G', rfl⟩ := mem_map.mp hA
        obtain ⟨B', hB'G', rfl⟩ := mem_map.mp hB
        have hA'B' : A' ≠ B' := fun h => hAB (congrArg mapEmb h)
        show A'.map ι ∩ B'.map ι = Y'.map ι
        rw [← map_inter, hY' A' hA'G' B' hB'G' hA'B']
