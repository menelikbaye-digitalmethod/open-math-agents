import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R2.H2 := by
  intro c _ _ a S b u ha _ hS hprime edgePred sole t ht q hpath
  have reach : q ∈ S ∧ q ≤ t := by
    induction hpath with
    | refl => exact ⟨ht, le_rfl⟩
    | @tail x y _ edge ih =>
      have hy : y ∈ S := edge.1.1
      have hd : y ∣ 1 + x := edge.1.2
      have hx3 := (Finset.mem_Icc.mp (hS ih.1)).1
      have hy3 := (Finset.mem_Icc.mp (hS hy)).1
      have hxodd := (hprime x ih.1).1.eq_two_or_odd
      have hyodd := (hprime y hy).1.eq_two_or_odd
      have hle := Nat.le_of_dvd (by omega : 0 < 1 + x) hd
      exact ⟨hy, by omega⟩
  exact ⟨0, Nat.zero_le _, by simpa using Nat.sub_le_sub_right reach.2 1⟩
