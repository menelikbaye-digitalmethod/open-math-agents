import OMAStatements.S_mo_273966

open Finset OMA.S_mo_273966

-- Take S maximizing the value among k-subsets; swapping i in S for j outside cannot raise it.
theorem OMA.solution : type_of% @OMA.S_mo_273966.main := fun n k hk v w => by
  have e T : inheritanceValue v w T = ∑ i, w i + ∑ i ∈ T, (v i - w i) := by
    rw [inheritanceValue, sum_sub_distrib, ← sum_sdiff (subset_univ T)]; ring
  have ⟨S, hS, h⟩ := (powersetCard k univ).exists_max_image (inheritanceValue v w) (powersetCard_nonempty.2 (by simpa))
  simp at hS
  refine ⟨S, hS, fun i hi j hj => ?_, fun T hT => h T (by simp [hT])⟩
  have := h (insert j (S.erase i)) (by simp [card_insert_of_notMem, hj, card_erase_add_one hi, hS])
  rw [e, e, sum_insert (by simp [hj]), ← sum_erase_add _ _ hi] at this
  linarith
