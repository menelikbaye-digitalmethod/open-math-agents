import OMAStatements.S_mo_416846
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416846.main := by
  intro ε l m n _ _ _ _ hbound hnull
  have hm := hbound 0 1 0
  have hn := hbound 0 0 1
  norm_num at hm hn
  exact ⟨sub_eq_zero.mp hnull, hm, hn, by linarith⟩
