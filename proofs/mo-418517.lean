import OMAStatements.S_mo_418517
import Mathlib

open OMA.S_mo_418517
private theorem spec {α β : Type*} [LinearOrder β] (S : Finset α) (f : α → β) (x : α) :
    x ∈ best S f ↔ x ∈ S ∧ ∀ y ∈ S, f y ≤ f x := by
  classical
  by_cases h : S.Nonempty
  · simp only [best, dif_pos h, Finset.mem_filter]
    exact ⟨fun ⟨hx, he⟩ => ⟨hx, fun y hy => he ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem f hy)⟩,
      fun ⟨hx, u⟩ => ⟨hx, le_antisymm (Finset.le_max' _ _ (Finset.mem_image_of_mem f hx))
        (Finset.max'_le _ _ _ fun z hz => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz; exact u y hy)⟩⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, best]
private theorem existsBest {α β : Type*} [LinearOrder β] (S : Finset α) (f : α → β) :
    (best S f).Nonempty ↔ S.Nonempty := by
  classical
  refine ⟨fun ⟨x, hx⟩ => ⟨x, ((spec ..).1 hx).1⟩, fun h => ?_⟩
  obtain ⟨x, hx, hm⟩ := Finset.mem_image.1 ((S.image f).max'_mem (h.image f))
  exact ⟨x, (spec ..).2 ⟨hx, fun y hy => hm ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem f hy)⟩⟩
theorem OMA.solution : type_of% @OMA.S_mo_418517.main := by
  intro n E s t μ C P hμ _
  dsimp only
  refine ⟨fun A => by simp [spec, and_assoc], (existsBest ..).2 ⟨∅, by simp⟩, fun A => by simp [spec, and_assoc],
    by rw [existsBest]; simp [Finset.Nonempty], fun A B hab => Finset.sum_le_sum fun F hf => ?_,
    fun p hp => ⟨fun F hf => mul_nonneg (Finset.prod_nonneg fun e he => (hp e (Finset.mem_powerset.1 hf he)).1)
      (Finset.prod_nonneg fun e he => sub_nonneg.2 (hp e (Finset.mem_sdiff.1 he).1).2), by
        unfold productLaw; rw [← Finset.prod_add]; simp⟩⟩
  have mono := @SimpleGraph.fromEdgeSet_mono (Fin n) (↑(A ∩ F)) (↑(B ∩ F))
    (Finset.inter_subset_inter hab (Finset.Subset.refl _))
  split_ifs with ha hb hb
  · rfl
  · exact (hb (ha.mono mono)).elim
  · exact hμ F hf
  · rfl
