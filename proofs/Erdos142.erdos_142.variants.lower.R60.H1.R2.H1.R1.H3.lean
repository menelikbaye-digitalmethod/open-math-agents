import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1.H3 := by
  classical
  intro N q _ c
  let fibre := fun j : Fin q => (Finset.Icc 1 N).filter (fun n => c n = j)
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun j => (fibre j).card)
    ⟨c 1, Finset.mem_univ _⟩
  refine ⟨j, fibre j, Finset.filter_subset _ _, fun n hn => (Finset.mem_filter.mp hn).2, ?_⟩
  have hlt (n : ℕ) (hn : n ∈ fibre j) : n < 4 * N + 1 := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    omega
  rw [Finset.card_image_of_injOn]
  · calc
      N = ∑ i : Fin q, (fibre i).card := by
        simpa [fibre, Nat.card_Icc] using
          (Finset.sum_card_fiberwise_eq_card_filter (Finset.Icc 1 N) Finset.univ c).symm
      _ ≤ ∑ _i : Fin q, (fibre j).card := Finset.sum_le_sum hj
      _ = q * (fibre j).card := by simp
  · intro a ha b hb hab
    simpa only [ZMod.val_natCast_of_lt (hlt a ha), ZMod.val_natCast_of_lt (hlt b hb)] using
      congrArg ZMod.val hab
