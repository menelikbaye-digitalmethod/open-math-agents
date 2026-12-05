import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2_H2_R1
import Mathlib

theorem OMA.mod3_aux (a t c : ℕ) (hc : c < 3) (h1 : ¬ a % 3 = c) (h2 : ¬ (a + t) % 3 = c)
    (h3 : ¬ (a + 2 * t) % 3 = c) : 3 ∣ t := by
  have e1 := Nat.add_mod a t 3
  have e2 : (a + 2 * t) % 3 = (a % 3 + 2 * (t % 3)) % 3 := by omega
  rw [e1] at h2
  rw [e2] at h3
  have hu := Nat.mod_lt a (show 0 < 3 by norm_num)
  have hv := Nat.mod_lt t (show 0 < 3 by norm_num)
  apply Nat.dvd_of_mod_eq_zero
  generalize a % 3 = u at *
  generalize t % 3 = v at *
  interval_cases u <;> interval_cases v <;> interval_cases c <;> simp_all

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2_H2_R1.H2 := by
  classical
  intro N A hN hA hAne hT
  have hsum : (A.filter (fun x => x % 3 = 0)).card + (A.filter (fun x => x % 3 = 1)).card +
      (A.filter (fun x => x % 3 = 2)).card = A.card := by
    have h := card_eq_sum_card_fiberwise (s := A) (t := range 3) (f := fun x => x % 3)
      (fun x _ => mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    rw [h]
    simp [sum_range_succ]
  obtain ⟨c, hc3, hc⟩ : ∃ c < 3, 3 * (A.filter (fun x => x % 3 = c)).card ≤ A.card := by
    by_contra hcon
    push_neg at hcon
    have h0 := hcon 0 (by norm_num)
    have h1 := hcon 1 (by norm_num)
    have h2 := hcon 2 (by norm_num)
    omega
  have hApos : 0 < A.card := card_pos.mpr hAne
  set B := A.filter (fun x => ¬ x % 3 = c) with hB
  have hBcard : (A.filter (fun x => x % 3 = c)).card + B.card = A.card :=
    card_filter_add_card_filter_not _
  have hb : 2 * A.card ≤ 3 * B.card := by omega
  have hBA : B ⊆ A := filter_subset _ _
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hBN : B.card ≤ N := by
    have := card_le_card (hBA.trans hA)
    simpa using this
  set E := (B ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B) with hE
  have hEN : E.card ≤ N := by
    refine le_trans (card_le_card ?_) hT
    intro p hp
    simp only [hE, hB, mem_filter, mem_product] at hp ⊢
    obtain ⟨⟨⟨h1, h1'⟩, h2⟩, ⟨h3, h3'⟩, ⟨h4, h4'⟩⟩ := hp
    exact ⟨⟨h1, h2⟩, h3, h4, OMA.mod3_aux _ _ c hc3 h1' h3' h4'⟩
  refine ⟨B, hBA, hBne, N + 1, fun x i => if i.val = x then 1 else 0, E, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hxN : x < N + 1 := by
      have := mem_Icc.mp (hA (hBA hx)); omega
    have := congr_fun hxy ⟨x, hxN⟩
    simp only [if_true] at this
    by_contra hne
    rw [if_neg hne] at this
    exact one_ne_zero this
  · intro a t ht h0 h1 h2 _
    have := mem_Icc.mp (hA (hBA h1))
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h0, mem_Icc.mpr ⟨ht, by omega⟩⟩, h1, h2⟩
  · have himg : (B.image (fun x => ∑ i : Fin (N + 1), (if i.val = x then (1 : ℤ) else 0) ^ 2)).card
        ≤ 1 := by
      refine card_le_one.mpr ?_
      intro u hu v hv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
      have key : ∀ z ∈ B, ∑ i : Fin (N + 1), (if i.val = z then (1 : ℤ) else 0) ^ 2 = 1 := by
        intro z hz
        have hzN : z < N + 1 := by
          have := mem_Icc.mp (hA (hBA hz)); omega
        rw [Finset.sum_eq_single (⟨z, hzN⟩ : Fin (N + 1))]
        · simp
        · intro i _ hi
          have : ¬ i.val = z := fun h => hi (Fin.ext h)
          simp [this]
        · intro h; exact absurd (mem_univ _) h
      rw [key x hx, key y hy]
    have h8 : (2 * A.card) ^ 3 ≤ (3 * B.card) ^ 3 := Nat.pow_le_pow_left hb 3
    have hbe : B.card + E.card ≤ 2 * N := by omega
    have hfin : 8 * (A.card ^ 3 * 1 ^ 2 * (B.card + E.card)) ≤ 8 * (7 * N * B.card ^ 3) := by
      calc 8 * (A.card ^ 3 * 1 ^ 2 * (B.card + E.card))
          = (2 * A.card) ^ 3 * (B.card + E.card) := by ring
        _ ≤ (3 * B.card) ^ 3 * (2 * N) := Nat.mul_le_mul h8 hbe
        _ = 54 * (N * B.card ^ 3) := by ring
        _ ≤ 56 * (N * B.card ^ 3) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 8 * (7 * N * B.card ^ 3) := by ring
    have hfin' := Nat.le_of_mul_le_mul_left hfin (by norm_num)
    refine le_trans ?_ hfin'
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left himg 2))
