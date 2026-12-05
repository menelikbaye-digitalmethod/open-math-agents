import OMAStatements.S_arxiv_2502_05152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_05152.main := by
  intro I J K _ st ch x _ ha i j hj
  rw [← ha i]
  exact Finset.single_le_sum (f := fun j => ∑ k ∈ ch, x i j k) (fun _ _ => Nat.zero_le _) hj
