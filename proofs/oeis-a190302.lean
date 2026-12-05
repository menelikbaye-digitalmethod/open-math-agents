import OMAStatements.S_oeis_a190302
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.SplitIfs

open OMA.S_oeis_a190302

-- One case split covers all leading digits, with the endpoint goals handled together.
theorem OMA.solution : type_of% @OMA.S_oeis_a190302.main := by
  intro n hn
  classical
  let k := Nat.log 10 n
  have hlo : 10 ^ k ≤ n := Nat.pow_log_le_self 10 hn.ne'
  have hhi : n < 10 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
  let m := if n < 2 * 10 ^ k then 1 else if n < 4 * 10 ^ k then 5 else
    if n < 5 * 10 ^ k then 4 else 2
  have hm : (0 < m ∧ BeginsWithOne (m * n)) ∧ m < 6 := by
    simp only [m]
    split_ifs
    · refine ⟨⟨by decide, k, ?_, ?_⟩, by decide⟩ <;> omega
    all_goals refine ⟨⟨by decide, k + 1, ?_, ?_⟩, by decide⟩ <;> omega
  let hex : ∃ m : ℕ, 0 < m ∧ BeginsWithOne (m * n) := ⟨m, hm.1⟩
  exact ⟨Nat.find hex, ⟨Nat.find_spec hex, fun _ hp => Nat.find_min' hex hp⟩,
    (Nat.find_min' hex hm.1).trans_lt hm.2⟩
