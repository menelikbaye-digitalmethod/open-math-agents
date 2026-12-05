import OMAStatements.S_mo_99012
import Mathlib

-- Problem: mo-99012 (existence of a Skolem sequence of quadruplets)
-- An explicit sequence of order 25; each number k occupies positions p, p+k, p+2k, p+3k.

/-- A Skolem sequence of quadruplets of order 25, found by exhaustive search:
entry `i` is the number at position `i` (positions `0, ..., 99`). -/
def OMA.skolemSeq : List ℕ := [
  24, 25, 14, 10, 17, 22, 11, 12, 7, 1, 1, 1, 1, 10, 20, 7, 14, 11, 23, 12,
  16, 17, 7, 10, 24, 21, 25, 22, 11, 7, 14, 12, 5, 10, 20, 15, 16, 5, 17, 11,
  19, 23, 5, 12, 14, 18, 21, 5, 24, 22, 15, 25, 16, 8, 20, 17, 2, 13, 2, 19,
  2, 8, 2, 18, 23, 15, 9, 21, 16, 8, 13, 22, 24, 6, 20, 9, 25, 8, 19, 6,
  15, 18, 4, 13, 9, 6, 4, 23, 21, 3, 4, 6, 3, 9, 4, 3, 13, 19, 3, 18]

/-- `OMA.skolemStart.getD k 0` is the first position of `k` in `OMA.skolemSeq` (index `0` unused). -/
def OMA.skolemStart : List ℕ := [
  0, 9, 56, 89, 82, 32, 73, 8, 53, 66, 3, 6, 7,
  57, 2, 35, 20, 4, 45, 40, 14, 25, 5, 18, 0, 1]

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_99012.main := by
  refine ⟨25, by norm_num, fun i => OMA.skolemSeq.getD i.val 0, ?_, ?_⟩
  · decide
  · intro k hk1 hk2
    refine ⟨OMA.skolemStart.getD k 0, ?_, ?_⟩
    · interval_cases k <;> decide
    · interval_cases k <;> decide
