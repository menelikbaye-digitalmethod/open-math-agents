import OMAReductions.R_oeis_a004000_R1

-- Step oeis-a004000.R1.H2: hypothesis H2 of reduction oeis-a004000.R1
-- Credit: @ehsanmok

theorem OMA.iter_bounded_periodic (f : ℕ → ℕ) (m : ℕ) (hB : ∃ B : ℕ, ∀ i : ℕ, f^[i] m ≤ B) :
    ∃ i p : ℕ, 0 < p ∧ f^[i + p] m = f^[i] m := by
  obtain ⟨B, hB⟩ := hB
  have hmap : ∀ i ∈ Finset.range (B + 2), (fun i => f^[i] m) i ∈ Finset.range (B + 1) := by grind
  have hcard : (Finset.range (B + 1)).card < (Finset.range (B + 2)).card := by
    simp
  obtain ⟨x, _, y, _, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · refine ⟨x, y - x, Nat.sub_pos_of_lt h, ?_⟩
    rw [Nat.add_sub_cancel' h.le]
    exact hxy.symm
  · refine ⟨y, x - y, Nat.sub_pos_of_lt h, ?_⟩
    rw [Nat.add_sub_cancel' h.le]
    exact hxy

theorem OMA.solution : OMA.R_oeis_a004000_R1.H2 := by
  intro m _ hB
  exact OMA.iter_bounded_periodic _ m hB
