import OMAStatements.S_mo_230187
import Mathlib

open OMA.S_mo_230187

theorem OMA.solution : type_of% @OMA.S_mo_230187.main := by
  intro n hn
  have h : (3 : ℤ) ≤ n := by exact_mod_cast hn
  constructor
  · refine ⟨(2,1), ?_, ?_⟩
    · refine ⟨?_, by decide, ?_, Or.inr ?_⟩
      · intro d hd2 hd1
        exact isUnit_of_dvd_one hd1
      all_goals dsimp [det]; omega
    · norm_num [Crepant]
  · refine ⟨(1,1), (1,2), ?_, ?_, rfl, rfl, by decide⟩
    · refine ⟨?_, by decide, ?_, Or.inr ?_⟩
      · intro d hd1 hd2
        exact isUnit_of_dvd_one hd1
      all_goals dsimp [det]; omega
    · refine ⟨?_, by decide, ?_, Or.inl (by decide)⟩
      · intro d hd1 hd2
        exact isUnit_of_dvd_one hd1
      · dsimp [det]; omega
