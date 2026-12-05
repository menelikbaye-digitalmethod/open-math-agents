import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R1

open Erdos142 Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1.H2 := fun k M N hM _ => by
  have hr : r k N ≤ (N / M + 1) * r k M := by
    conv_lhs => unfold r Set.IsAPOfLengthFree.maxCard
    refine csSup_le' ?_
    rintro _ ⟨S, hS, hf, rfl⟩
    have hfib : S.card = ∑ j ∈ range (N / M + 1), (S.filter fun x => (x - 1) / M = j).card :=
      card_eq_sum_card_fiberwise fun x hx => mem_range.mpr <| by
        have hx' := mem_Icc.mp (hS hx)
        have hlt : N < M * (N / M + 1) := by
          rw [mul_add, mul_one, mul_comm M]; exact Nat.lt_div_mul_add hM
        exact Nat.div_lt_of_lt_mul (by omega)
    rw [hfib, show (N / M + 1) * r k M = ∑ _ ∈ range (N / M + 1), r k M by simp]
    refine sum_le_sum fun j _ => ?_
    let U := (Icc 1 M).filter fun y => j * M + y ∈ S
    have hSU : (S.filter fun x => (x - 1) / M = j).card ≤ U.card := by
      refine card_le_card_of_injOn (fun x => x - j * M) (fun x hx => ?_) (fun a ha b hb hab => ?_)
      · dsimp only
        obtain ⟨hxS, hxj⟩ := mem_filter.mp hx
        have hx1 := (mem_Icc.mp (hS hxS)).1
        have hd := Nat.div_add_mod (x - 1) M
        have hm := Nat.mod_lt (x - 1) hM
        rw [hxj, mul_comm M j] at hd
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by rwa [show j * M + (x - j * M) = x by omega]⟩
      · obtain ⟨haS, haj⟩ := mem_filter.mp ha
        obtain ⟨hbS, hbj⟩ := mem_filter.mp hb
        have ha1 := (mem_Icc.mp (hS haS)).1
        have hb1 := (mem_Icc.mp (hS hbS)).1
        have da := Nat.div_add_mod (a - 1) M
        have db := Nat.div_add_mod (b - 1) M
        rw [haj, mul_comm M j] at da; rw [hbj, mul_comm M j] at db
        dsimp only at hab; omega
    unfold r Set.IsAPOfLengthFree.maxCard
    refine hSU.trans (le_csSup ⟨M, by rintro _ ⟨T, hT, -, rfl⟩; simpa using card_le_card hT⟩
      ⟨U, filter_subset _ _, fun t ht ⟨a, d, hc, heq⟩ => ?_, rfl⟩)
    refine hf ((j * M + ·) '' t) (by rintro _ ⟨y, hy, rfl⟩; exact (mem_filter.mp (ht hy)).2)
      ⟨j * M + a, d, ?_, by rw [heq]; ext z; simp [Nat.add_assoc]⟩
    rw [← hc]
    exact ENat.card_congr (Equiv.Set.image _ t (add_right_injective _)).symm
  calc M * r k N ≤ M * ((N / M + 1) * r k M) := Nat.mul_le_mul_left _ hr
    _ = (M * (N / M) + M) * r k M := by ring
    _ ≤ (N + M) * r k M := Nat.mul_le_mul_right _ (by have := Nat.mul_div_le N M; omega)
