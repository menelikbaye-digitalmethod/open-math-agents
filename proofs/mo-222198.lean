import OMAStatements.S_mo_222198
import Mathlib

open OMA.S_mo_222198

theorem OMA.solution : type_of% @OMA.S_mo_222198.main := by
  refine ⟨⟨3, Nat.prime_three, fun _ => 1, fun _ _ => one_ne_zero, ?_⟩,
    ⟨3, Nat.prime_three, fun i => if i = 1 then 1 else 2, ?_, ?_⟩⟩
  · refine ⟨fun k => if k = 1 then 1 else -1, ?_, ?_⟩
    · intro k _; dsimp only; split_ifs <;> decide
    · funext r
      fin_cases r <;> decide
  · intro i _; dsimp only; split_ifs <;> decide
  · rintro ⟨α, hα, hsum⟩
    have h1 := congrFun hsum 1
    have h2 := congrFun hsum 2
    simp +decide [f, Finset.sum_Ico_succ_top] at h1 h2
    have := hα 2 (by decide)
    have := hα 1 (by decide)
    omega
