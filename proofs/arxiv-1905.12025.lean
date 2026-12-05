import OMAStatements.S_arxiv_1905_12025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12025.main := by
  intro G H _ _ factors π θ
  induction factors using List.reverseRecOn with
  | nil => simp
  | append_singleton l g ih =>
    intro h
    have h1 := ih (fun left right x hx => h left (right ++ [g]) x (by simp [hx]))
    have h2 := h l [] g (by simp)
    simp [List.reverse_append, map_mul, h1, h2]
