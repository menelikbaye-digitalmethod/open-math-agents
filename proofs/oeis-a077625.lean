import OMAStatements.S_oeis_a077625
theorem OMA.solution : type_of% @OMA.S_oeis_a077625.main := fun n hn => ⟨fun ⟨m, hm⟩ => by
  obtain _ | _ | k := n <;> simp_all [pow_succ]
  have := k.one_le_two_pow
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m <;> ring_nf at hm <;> omega, by rintro rfl; decide⟩
