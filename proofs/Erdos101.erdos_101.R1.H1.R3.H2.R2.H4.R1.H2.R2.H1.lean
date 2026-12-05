import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R2

open Finset EuclideanGeometry
open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R2.H1 := by
  classical
  intro δ hδ n V E hV hEV hsym hDensity
  let d : ℝ := (δ / 4) * n
  let cut (W : Finset ℝ²) := E.filter (fun e => e.1 ∈ W ∧ e.2 ∈ W)
  let family := V.powerset.filter (fun W =>
    (E.card : ℝ) ≤ ((cut W).card : ℝ) + 2 * d * ((V.card : ℝ) - W.card))
  have hFull : cut V = E := by
    apply filter_true_of_mem
    intro e he
    have hp := mem_offDiag.mp (hEV he)
    exact ⟨hp.1, hp.2.1⟩
  have hFamily : V ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl V), ?_⟩
    simp [hFull]
  obtain ⟨U, hU, hmin⟩ := exists_min_image family Finset.card ⟨V, hFamily⟩
  obtain ⟨hUV, hInv⟩ := mem_filter.mp hU
  have hUS : U ⊆ V := mem_powerset.mp hUV
  refine ⟨U, hUS, ?_, ?_⟩
  · change (δ / 2) * (n : ℝ) ^ 2 ≤ ((cut U).card : ℝ)
    have hdiff : (V.card : ℝ) - U.card ≤ n := by
      have hcast : (V.card : ℝ) ≤ n := by exact_mod_cast hV
      linarith [Nat.cast_nonneg (α := ℝ) U.card]
    have hbound := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 2 * d by dsimp [d]; positivity)
    dsimp [d] at hbound hInv
    linarith [show (2 * ((δ / 4) * n)) * n = (δ / 2) * (n : ℝ)^2 by ring]
  · intro v hv
    change d ≤ (((cut U).filter (fun e => e.1 = v)).card : ℝ)
    by_contra! hvd
    let W := U.erase v
    let O := (cut U).filter (fun e => e.1 = v)
    let I := (cut U).filter (fun e => e.2 = v)
    have hswap : I.card ≤ O.card := by
      apply card_le_card_of_injOn Prod.swap
      · intro e he
        obtain ⟨heU, hev⟩ := mem_filter.mp he
        obtain ⟨heE, h1, h2⟩ := mem_filter.mp heU
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hsym _ _ heE, h2, h1⟩, hev⟩
      · exact Prod.swap_injective.injOn
    have hcover : cut U ⊆ cut W ∪ (O ∪ I) := by
      intro e he
      obtain ⟨heE, h1, h2⟩ := mem_filter.mp he
      by_cases he1 : e.1 = v
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨he, he1⟩))
      by_cases he2 : e.2 = v
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨he, he2⟩))
      exact mem_union_left _ (mem_filter.mpr ⟨heE, mem_erase.mpr ⟨he1, h1⟩, mem_erase.mpr ⟨he2, h2⟩⟩)
    have hcards : (cut U).card ≤ (cut W).card + 2 * O.card := by
      have h1 := (card_le_card hcover).trans (card_union_le (cut W) (O ∪ I))
      have h2 := card_union_le O I
      omega
    have hcardsR : ((cut U).card : ℝ) ≤ (cut W).card + 2 * (O.card : ℝ) := by exact_mod_cast hcards
    have hWcard : W.card + 1 = U.card := card_erase_add_one hv
    have hWcardR : (W.card : ℝ) + 1 = U.card := by exact_mod_cast hWcard
    have hWmem : W ∈ family := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hUS), ?_⟩
      change (E.card : ℝ) ≤ (cut W).card + 2 * d * ((V.card : ℝ) - W.card)
      change (E.card : ℝ) ≤ (cut U).card + 2 * d * ((V.card : ℝ) - U.card) at hInv
      change (O.card : ℝ) < d at hvd
      rw [← hWcardR] at hInv
      nlinarith
    have := hmin W hWmem
    omega
