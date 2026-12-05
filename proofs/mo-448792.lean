import OMAStatements.S_mo_448792
import Mathlib

open OMA.S_mo_448792 in
theorem OMA.P448792.part1 : HasType136 f0 := by
  unfold HasType136
  decide +kernel

set_option maxHeartbeats 20000000 in
open OMA.S_mo_448792 in
theorem OMA.P448792.part2 (a b : GF9) :
    ∀ c d : GF9, mul9 a d - mul9 b c ≠ 0 → ¬ HasType136 (mob a b c d) := by
  unfold HasType136
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_448792.main :=
  ⟨OMA.P448792.part1, fun a b => OMA.P448792.part2 a b⟩
