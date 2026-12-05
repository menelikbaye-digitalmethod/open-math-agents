import OMAStatements.S_mo_211890

open OMA.S_mo_211890

theorem OMA.solution : type_of% @OMA.S_mo_211890.main := by
  intro F R _ _ _ _ _ N M _ _
  suffices H : Antitone (quotientLoewyLength N M) by
    obtain ⟨k,h⟩ := WellFoundedLT.antitone_chain_condition H
    exact ⟨k,fun n hn => (h n hn).symm⟩
  apply antitone_nat_of_succ_le
  intro k
  apply sInf_le_sInf
  apply Set.image_mono
  intro j hj
  let m := IsLocalRing.maximalIdeal R
  change m^j*(m^k*M) ≤ m^k*N at hj
  change m^j*(m^(k+1)*M) ≤ m^(k+1)*N
  simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
    (Ideal.mul_mono_right (I := m) hj)
