import OMAReductions.R_Erdos155_erdos_155_R2

/-! Bound the supremum pointwise, restricting each Sidon set to the initial interval. -/

theorem OMA.solution : OMA.R_Erdos155_erdos_155_R2.H1 := by
  intro h k hk
  obtain ⟨t, ht⟩ := h k hk
  apply Filter.eventually_atTop.2
  refine ⟨t, fun n hn => Finset.sup_le ?_⟩
  intro A hA
  obtain ⟨sub, sid⟩ := Finset.mem_filter.1 hA
  replace sub := Finset.mem_powerset.1 sub
  have bound (B : Finset ℕ) (hb : B ⊆ Finset.Icc 1 n) (hs : IsSidon (B : Set ℕ)) :
      B.card ≤ Erdos155.F n :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hb, hs⟩)
  by_cases big : 2 ≤ (A.filter fun x => n < x).card
  · obtain ⟨B, hb, hs, size⟩ := ht n hn A sub big (by
      intro a ha b hb c hc d hd e
      exact (sid a ha c hc b hb d hd e).imp And.left And.left)
    apply size.trans (Nat.add_le_add_right (bound B hb ?_) 1)
    intro a ha c hc b hb d hd e
    rcases hs a ha b hb c hc d hd e with h | h <;> omega
  · let B := A.filter fun x => ¬ n < x
    have hb : B ⊆ Finset.Icc 1 n := by
      intro x hx
      obtain ⟨ha, hx⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (sub ha)).1, le_of_not_gt hx⟩
    have le := bound B hb (Set.IsSidon.subset sid (Finset.filter_subset _ _))
    have size := Finset.card_filter_add_card_filter_not (s := A) (fun x => n < x)
    change (A.filter fun x => n < x).card + B.card = A.card at size
    omega
