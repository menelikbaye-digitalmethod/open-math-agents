import OMAStatements.S_oeis_a215461

theorem OMA.solution : type_of% @OMA.S_oeis_a215461.main := by
  intro n h
  refine ⟨2*(n%3)+3,3*(2*(n/3)-1),⟨n%3+1,by omega⟩,
    ⟨3*(n/3)-2,by omega⟩,?_,Nat.not_prime_mul (by omega) (by omega),by omega⟩
  exact (by decide : ∀ i : Fin 3, (2*i.1+3).Prime) (Fin.ofNat 3 n)
