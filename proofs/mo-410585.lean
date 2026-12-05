import OMAStatements.S_mo_410585

namespace OMA.S_mo_410585

lemma aux (n : ℕ) :
    12 * ((1 : ℚ) / 12 + ∑ k ∈ Finset.range n, ((k : ℚ) + 1)) = 6 * (n : ℚ) ^ 2 + 6 * n + 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith [ih]

end OMA.S_mo_410585

theorem OMA.solution : type_of% @OMA.S_mo_410585.main := fun n => OMA.S_mo_410585.aux n
