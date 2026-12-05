import OMAStatements.S_mo_385374
import Mathlib

/-!
Proof for mo-385374: a finite check. For each n ≤ 8 the partitions of n and their standard Young
tableaux (1116 in all) are enumerated, and the two lists of statistics are compared as multisets;
the kernel evaluates the decision procedure.
-/

open OMA.S_mo_385374

theorem OMA.solution : type_of% @OMA.S_mo_385374.main := by
  intro n hn
  interval_cases n <;> decide +kernel
