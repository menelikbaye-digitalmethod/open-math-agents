import OMAStatements.S_oeis_a256370

open OMA.S_oeis_a256370 in
theorem OMA.solution : type_of% @OMA.S_oeis_a256370.main := by
  rintro n ⟨-, hp⟩
  by_contra c
  have h : f n % 6 = f (n % 6) % 6 := by simp [f, Nat.add_mod, Nat.pow_mod]
  have : 4 ^ 4 ≤ (n + 4) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have : 3 < f n := by unfold f; norm_num at this; omega
  rcases (by decide : ∀ r < 6, r ≠ 1 → f r % 2 = 0 ∨ f r % 3 = 0) _ (n.mod_lt (by omega)) c with g | g
  · exact absurd (hp.eq_one_or_self_of_dvd 2 (by omega)) (by omega)
  · exact absurd (hp.eq_one_or_self_of_dvd 3 (by omega)) (by omega)
