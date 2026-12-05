import OMAStatements.S_oeis_a016789

theorem OMA.solution : type_of% @OMA.S_oeis_a016789.main := fun y => by
  have h := Nat.pow_mod y 3 3
  have : y % 3 < 3 := Nat.mod_lt _ (by norm_num)
  simp only [OMA.S_oeis_a016789.a, ← Nat.cast_pow]
  interval_cases hy : y % 3 <;> norm_num at h <;>
    exact ⟨fun ⟨n, hn⟩ => ⟨(y ^ 3 / 3 : ℕ), by omega⟩, fun ⟨k, hk⟩ => ⟨y / 3, by omega⟩⟩
