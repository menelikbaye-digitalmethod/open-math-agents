import OMAStatements.S_mo_242605
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_242605.main := by
  intro p n k t hp hk hkn hpt
  classical
  have hsub : OMA.S_mo_242605.selections p n k ⊆
      (((Ioo 0 t).powersetCard (n - k + 1)) ×ˢ ((Ioo 0 p).powersetCard (k - 1))).image
        (fun q => q.1 ∪ q.2) := by
    intro s hs
    simp only [OMA.S_mo_242605.selections, mem_filter, mem_powersetCard] at hs
    obtain ⟨⟨hsp, hsc⟩, -, hprod⟩ := hs
    have hL : (s.filter (fun x => ¬ x < t)).card ≤ k - 1 := by
      by_contra hc
      obtain ⟨u, hu, huc⟩ := exists_subset_card_eq (s := s.filter (fun x => ¬ x < t)) (n := k)
        (by omega)
      have hus : u ⊆ s ∧ u.card = k :=
        ⟨fun x hx => (mem_filter.mp (hu hx)).1, huc⟩
      have h1 := hprod u hus
      have h2 : t ^ k ≤ ∏ x ∈ u, x := by
        rw [← huc, ← prod_const]
        apply prod_le_prod' 
        intro x hx
        have := (mem_filter.mp (hu hx)).2
        omega
      omega
    have hsum := card_filter_add_card_filter_not (s := s) (fun x => x < t)
    obtain ⟨a, ha, hac⟩ := exists_subset_card_eq (s := s.filter (fun x => x < t))
      (n := n - k + 1) (by omega)
    have has : a ⊆ s := fun x hx => (mem_filter.mp (ha hx)).1
    rw [mem_image]
    refine ⟨(a, s \ a), ?_, union_sdiff_of_subset has⟩
    rw [mem_product, mem_powersetCard, mem_powersetCard]
    refine ⟨⟨?_, hac⟩, ⟨fun x hx => hsp (mem_sdiff.mp hx).1, ?_⟩⟩
    · intro x hx
      have hx' := mem_filter.mp (ha hx)
      have := mem_Ioo.mp (hsp hx'.1)
      exact mem_Ioo.mpr ⟨this.1, hx'.2⟩
    · rw [card_sdiff_of_subset has]
      omega
  calc (OMA.S_mo_242605.selections p n k).card ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = _ := by simp [card_product, card_powersetCard]
