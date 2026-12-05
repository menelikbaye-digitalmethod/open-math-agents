import OMAStatements.S_oeis_a125148

theorem OMA.solution : type_of% @OMA.S_oeis_a125148.main := by
  rintro x - h d
  obtain ⟨p,l,P,e⟩ := Nat.forall_exists_prime_gt_and_modEq x (by decide : 10 ≠ 0)
    (h.coprime_two_right.mul_right ((Nat.prime_five.coprime_iff_not_dvd.2 d).symm))
  exact ⟨p,p-x,P,by omega,(Nat.modEq_iff_dvd' l.le).mp e.symm,by omega⟩
