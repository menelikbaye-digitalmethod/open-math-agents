import OMAStatements.S_oeis_a079047

open OMA.S_oeis_a079047 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a079047.main) := by
  intro h
  have:1∈{m| (∃ n,1≤n∧a n=m)∧IsSquare m}:=⟨⟨1,le_rfl,by simp[a,Nat.sub_self,Nat.nth_prime_zero_eq_two];decide⟩,1,rfl⟩
  simpa[h] using this
