import OMAStatements.S_oeis_a288205

-- Every iterate from the second on starts with 0,0,1,0,0,1, so position 5 is a one. The conjecture at n = 1, 2
-- gives nth IsOne 0 = 2 and nth IsOne 1 = 6, but then 5 < nth IsOne 1 forces 5 <= nth IsOne 0.
open OMA.S_oeis_a288205 Nat in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288205.main) := fun h => by
  have P : ∀ M ≥ 2, ∃ q, sr^[M] [0, 0] = [0, 0, 1, 0, 0, 1] ++ q :=
    le_induction ⟨[0, 0], rfl⟩ fun _ _ ⟨q, e⟩ => ⟨_, by rw [Function.iterate_succ_apply', e]; rfl⟩
  have h1 : (nth IsOne 0 : ℤ) + 1 = 3 := h 1 le_rfl
  have h2 : (nth IsOne (0 + 1) : ℤ) + 1 = 7 := h 2 (by simp)
  have : 5 ≤ nth IsOne 0 := le_nth_of_lt_nth_succ (by omega) ⟨2, fun M hM => let ⟨q, e⟩ := P M hM; e ▸ rfl⟩
  omega
