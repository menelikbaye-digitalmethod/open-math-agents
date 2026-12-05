import OMAStatements.S_arxiv_2108_05420
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_05420.main := by
  intro E k hk
  have hsum : ∑ i ∈ Finset.range k, OMA.S_arxiv_2108_05420.stepError E i = E k - E 0 := by
    unfold OMA.S_arxiv_2108_05420.stepError
    exact Finset.sum_range_sub E k
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum]; ring
  · rw [← hsum]; exact Finset.abs_sum_le_sum_abs _ _
  · have h := Finset.sum_le_card_nsmul (Finset.range k)
      (fun i => |OMA.S_arxiv_2108_05420.stepError E i|)
      (OMA.S_arxiv_2108_05420.maxStepError E k hk) (by
        intro i hi
        unfold OMA.S_arxiv_2108_05420.maxStepError
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun j => |OMA.S_arxiv_2108_05420.stepError E j|) hi))
    rw [Finset.card_range, nsmul_eq_mul] at h
    exact h
