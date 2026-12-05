import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R1

open Erdos142 Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1.H2 := fun k M N _ hM hMN => by
  have hr : r k N ≤ (N / M + 1) * r k M := by
    conv_lhs => unfold r Set.IsAPOfLengthFree.maxCard
    refine csSup_le' ?_
    rintro _ ⟨S, hS, hf, rfl⟩
    rw [card_eq_sum_card_fiberwise (f := fun x => (x - 1) / M) (t := range (N / M + 1)) fun x hx => mem_range.2 <| by
      have := mem_Icc.1 (hS hx)
      have : N < M * (N / M + 1) := by rw [mul_add, mul_one, mul_comm M]; exact Nat.lt_div_mul_add hM
      exact Nat.div_lt_of_lt_mul (by omega),
      show (N / M + 1) * r k M = ∑ _ ∈ range (N / M + 1), r k M by simp]
    refine sum_le_sum fun j _ => ?_
    let U := (Icc 1 M).filter fun y => j * M + y ∈ S
    have hSU : (S.filter fun x => (x - 1) / M = j).card ≤ U.card := by
      rw [← card_image_of_injective U (add_right_injective (j * M))]
      refine card_le_card fun x hx => mem_image.2 ⟨x - j * M, ?_, ?_⟩
      · obtain ⟨hxS, rfl⟩ := mem_filter.1 hx
        have := (mem_Icc.1 (hS hxS)).1
        have := Nat.div_add_mod (x - 1) M
        have := Nat.mod_lt (x - 1) hM
        rw [mul_comm M] at *
        exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, by rwa [show (x - 1) / M * M + (x - (x - 1) / M * M) = x by omega]⟩
      · obtain ⟨hxS, rfl⟩ := mem_filter.1 hx
        have := (mem_Icc.1 (hS hxS)).1
        have := Nat.div_add_mod (x - 1) M
        rw [mul_comm M] at *; omega
    unfold r Set.IsAPOfLengthFree.maxCard
    refine hSU.trans (le_csSup ?_ ?_)
    · refine ⟨M, ?_⟩; rintro _ ⟨T, hT, -, rfl⟩; simpa using card_le_card hT
    · refine ⟨U, filter_subset _ _, fun t ht ⟨a, d, hc, heq⟩ => ?_, rfl⟩
      refine hf ((j * M + ·) '' t) (by rintro _ ⟨y, hy, rfl⟩; exact (mem_filter.1 (ht hy)).2)
        ⟨j * M + a, d, ?_, by rw [heq]; ext; simp [Nat.add_assoc]⟩
      rw [← hc]; exact ENat.card_congr (Equiv.Set.image _ t (add_right_injective _)).symm
  have h : M * r k N ≤ 2 * N * r k M := (Nat.mul_le_mul_left M hr).trans <| by
    rw [← mul_assoc, mul_add, mul_one]
    exact Nat.mul_le_mul_right _ (by have := Nat.mul_div_le N M; omega)
  have hR : (M : ℝ) * r k N ≤ 2 * N * r k M := by exact_mod_cast h
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < N)),
    show 2 * ((r k M : ℝ) / M) * N = 2 * N * r k M / M by ring, le_div_iff₀ hMR]
  linarith
