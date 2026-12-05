import OMAStatements.S_oeis_a147802

open UniqueFactorizationMonoid in
theorem OMA.solution : type_of% @OMA.S_oeis_a147802.main := by
  intro n m hm hlt
  have hn : n ≠ 0 := by rintro rfl; simp_all
  have h := hm.pow_right n
  rw [radical_mul (Nat.coprime_iff_isRelPrime.mp (h.mul_left ((Nat.coprime_self_sub_left hlt.le).2 h))),
    radical_pow _ hn, radical_of_prime (a := (3 : ℕ)) (Nat.prime_iff.mp (by norm_num)), mul_comm]
  simp
