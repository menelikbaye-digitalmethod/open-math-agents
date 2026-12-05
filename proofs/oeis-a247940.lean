import OMAStatements.S_oeis_a247940

/-! With `A = 0`, `v 0 m` is `0` or `2` and `v 0 6 = 2`, so no `m + 6 ≥ 7` divides `v 0 m + v 0 6`:
the set is empty, not infinite. -/

open OMA.S_oeis_a247940

lemma r : ∀ m, v 0 m = 0 ∨ v 0 m = 2
  | 0 | 1 => by simp [v]
  | m + 2 => by simpa [v] using r m

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a247940.main) := fun h => by
  obtain ⟨m, hm, hd⟩ := (h 0 (by decide) 6 (by norm_num)).nonempty
  rcases r m with e | e <;> rw [e, show v 0 6 = 2 by simp [v]] at hd <;>
    have := Int.le_of_dvd (by norm_num) hd <;> omega
