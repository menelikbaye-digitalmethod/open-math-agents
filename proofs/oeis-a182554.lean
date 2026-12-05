import OMAStatements.S_oeis_a182554

/-!
Robert Israel's observation in OEIS A182554, July 22, 2015.
The original Lean proof and statement credit their contributors.
https://github.com/lefttosolve2/open-math-agents/blob/3e75fae8411eb591585063c34d4fb4ec5b1dbcbe/proofs/oeis-a182554.lean
https://github.com/lefttosolve2/open-math-agents/blob/3e75fae8411eb591585063c34d4fb4ec5b1dbcbe/statements/oeis-a182554.lean
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a182554.main := by
  rintro k ⟨hk, -, h⟩ hs
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p, hp, hpp⟩ := hs
  have hpk := (dvd_mul_right p p).trans hpp
  rw [← pow_two] at hpp
  obtain ⟨j, hj, hf⟩ : ∃ j, k.Coprime j ∧ k ∣ Nat.fib j := by
    rcases h with h | h
    · exact ⟨k + 1, by simp [Nat.coprime_self_add_right], h⟩
    · exact ⟨k - 1, by simp [Nat.coprime_self_sub_right hk.le], h⟩
  exact ⟨p, ⟨hp, j, hp.coprime_iff_not_dvd.mp (hj.coprime_dvd_left hpk), hpp.trans hf⟩, hpp⟩
