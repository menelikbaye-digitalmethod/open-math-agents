import OMAStatements.S_mo_365064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_365064.main := by
  intro X Y _ _ adj w wY _ hnn hoff hrow hcol hwY
  classical
  let t : X → Finset Y := fun x => Finset.univ.filter fun y => adj x y
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion t).card := by
    intro s
    set N := s.biUnion t with hN
    have h1 : (s.card : ℝ) = ∑ x ∈ s, ∑ y ∈ N, w x y := by
      have e : ∀ x ∈ s, ∑ y ∈ N, w x y = 1 := by
        intro x hx
        rw [← hrow x]
        apply Finset.sum_subset (Finset.subset_univ N)
        intro y _ hy
        apply hoff
        intro ha
        apply hy
        rw [hN, Finset.mem_biUnion]
        exact ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ha⟩⟩
      rw [Finset.sum_congr rfl e]
      simp
    have h2 : ∑ x ∈ s, ∑ y ∈ N, w x y ≤ ∑ y ∈ N, ∑ x, w x y := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro y _
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun x _ _ => hnn x y)
    have h3 : ∑ y ∈ N, ∑ x, w x y ≤ (N.card : ℝ) := by
      calc ∑ y ∈ N, ∑ x, w x y = ∑ y ∈ N, wY := Finset.sum_congr rfl (fun y _ => hcol y)
        _ ≤ ∑ y ∈ N, (1 : ℝ) := Finset.sum_le_sum (fun y _ => hwY)
        _ = (N.card : ℝ) := by simp
    have h4 : (s.card : ℝ) ≤ (N.card : ℝ) := by linarith
    exact_mod_cast h4
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨f, hf, fun x => ?_⟩
  have := hft x
  simp only [t, Finset.mem_filter] at this
  exact this.2
