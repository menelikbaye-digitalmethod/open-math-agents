import OMAStatements.S_oeis_a087372

open Nat in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087372.main) := by
  rintro ⟨M, hM⟩
  have : 3 ^ M % 2 = 1 := by simp [pow_mod]
  have h3 k (hk : k < M) : 0 < 3 ^ k ∧ 3 ^ k < 3 ^ M := ⟨by positivity, pow_lt_pow_right₀ (by omega) hk⟩
  generalize e : 3 ^ M = B at *
  have h := exists_infinite_primes (B ! + B + 1)
  have ⟨_, hp⟩ := Nat.find_spec h
  have h4 := @Nat.find_min' _ _ h
  generalize Nat.find h = p at *
  have := self_le_factorial B
  have := hp.eq_two_or_odd
  obtain ⟨n, rfl⟩ : ∃ n, p = B + 2 * n := ⟨p / 2 - B / 2, by omega⟩
  obtain ⟨t, h5, hs⟩ : ∃ t, (0 < t ∧ t < B) ∧ (t + 2 * n).Prime :=
    ⟨_, h3 _ (hM n (by omega)), Nat.sInf_mem (s := {k | (3 ^ k + 2 * n).Prime}) ⟨M, by simpa [e]⟩⟩
  have := mt (h4 ⟨·, hs⟩) (by omega)
  rw [← Nat.add_sub_cancel' (show B ! ≤ t + 2 * n by omega)] at hs
  have := hs.eq_one_or_self_of_dvd _ (dvd_add (dvd_factorial (by omega) (by omega)) dvd_rfl)
  omega
