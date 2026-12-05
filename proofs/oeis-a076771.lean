import OMAStatements.S_oeis_a076771

theorem OMA.solution : type_of% @OMA.S_oeis_a076771.main := by
  rintro ⟨N,h⟩
  obtain ⟨a,b,ha,-,-,-,-,-,hab,e⟩ := h (2^(N+1))
    ((Nat.lt_succ_self _).trans Nat.lt_two_pow_self) ⟨2^N,by simp [pow_succ,Nat.mul_two]⟩
  exact hab (Nat.coprime_self_add_right.1 (e ▸ ha.coprime_two_right.pow_right _))
