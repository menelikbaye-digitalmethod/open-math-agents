import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R1
import Mathlib

-- Credit: @futurum-dev
-- Count ordered pairs before choosing their common sum.

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R1.H1 := by
  classical
  intro N A hN hA
  let P := (A ×ˢ A).filter (fun q => q.2 ≤ q.1)
  have hcover : A ×ˢ A ⊆ P ∪ P.image Prod.swap := by
    intro q hq
    obtain ⟨hx, hy⟩ := mem_product.mp hq
    by_cases h : q.2 ≤ q.1
    · exact mem_union_left _ (mem_filter.mpr ⟨hq, h⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨q.swap, mem_filter.mpr ⟨mem_product.mpr ⟨hy, hx⟩, le_of_lt (lt_of_not_ge h)⟩,
          Prod.swap_swap q⟩)
  have hall : A.card ^ 2 ≤ 2 * P.card := by
    rw [sq, ← card_product, two_mul]
    exact (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  let sums := Icc 2 (2 * N)
  let F (s : ℕ) := P.filter (fun q => q.1 + q.2 = s)
  have hmaps : ∀ q ∈ P, q.1 + q.2 ∈ sums := by
    intro q hq
    obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hq).1
    have h₁ := mem_Icc.mp (hA hx)
    have h₂ := mem_Icc.mp (hA hy)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨s, _, hmax⟩ := exists_max_image sums (fun s => (F s).card)
    ⟨2, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hP : P.card ≤ (2 * N) * (F s).card := by
    have hs : sums.card ≤ 2 * N := by dsimp [sums]; rw [Nat.card_Icc]; omega
    rw [card_eq_sum_card_fiberwise hmaps]
    exact (show ∑ b ∈ sums, (F b).card ≤ sums.card * (F s).card by
      simpa only [smul_eq_mul] using sum_le_card_nsmul sums (fun b => (F b).card) _ hmax).trans
      (Nat.mul_le_mul_right _ hs)
  let D := (F s).image (fun q => q.1 - q.2)
  have hD : D.card = (F s).card := by
    apply card_image_of_injOn
    intro q hq r hr he
    obtain ⟨hq, hs⟩ := mem_filter.mp (mem_coe.mp hq)
    obtain ⟨hr, ht⟩ := mem_filter.mp (mem_coe.mp hr)
    have hq' := (mem_filter.mp hq).2
    have hr' := (mem_filter.mp hr).2
    change q.1 - q.2 = r.1 - r.2 at he
    exact Prod.ext (by omega) (by omega)
  refine ⟨s, D, ?_, ?_⟩
  · rw [hD]
    exact hall.trans ((Nat.mul_le_mul_left 2 hP).trans_eq (by ring))
  · intro d hd
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hd
    obtain ⟨hq, hsum⟩ := mem_filter.mp hq
    obtain ⟨hq, horder⟩ := mem_filter.mp hq
    obtain ⟨hx, hy⟩ := mem_product.mp hq
    exact ⟨q.1, hx, q.2, hy, hsum, by omega⟩
