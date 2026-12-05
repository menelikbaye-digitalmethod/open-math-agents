import OMAStatements.S_oeis_a374192

open OMA.S_oeis_a374192

theorem OMA.solution : type_of% @OMA.S_oeis_a374192.main := by
  have back {n} : ReachesCycle (step n) → ReachesCycle n := fun ⟨k, h⟩ => ⟨k + 1, h⟩
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih hn
  by_cases n < 4
  · exact ⟨n / 2, by interval_cases n <;> decide⟩
  · repeat' first
    | apply ih <;> omega
    | apply back; unfold step; split_ifs
