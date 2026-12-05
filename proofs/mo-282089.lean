import OMAStatements.S_mo_282089

open Finset OMA.S_mo_282089

theorem OMA.solution : type_of% @OMA.S_mo_282089.main := by
  intro n
  have total := sum_range_id (n + 1)
  simp only [sum_range_succ', Nat.add_sub_cancel, mul_comm (n + 1)] at total
  split_ifs <;> simp [ways, weight, generating, prod_one_add, prod_pow_eq_pow_sum] <;>
    [refine congrArg card (filter_congr fun s hs => ?_); refine filter_eq_empty_iff.2 fun s hs => ?_] <;>
    have := sum_sdiff (f := fun i => i + 1) (mem_powerset.1 hs) <;> omega
