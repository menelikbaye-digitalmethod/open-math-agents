import OMAStatements.S_mo_199402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199402.main := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    obtain ⟨h2, h4, h6⟩ := ih
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), h2, h4, h6]
    push_cast
    refine ⟨by ring, by ring, by ring⟩
