import OMAStatements.S_oeis_a076087

-- Credit: @Cameron-Lyons

open OMA.S_oeis_a076087 Filter

theorem OMA.solution : type_of% @OMA.S_oeis_a076087.main := by
  intro h
  choose! j hj using h
  let b (i : ℕ) := collatz^[(2 * j i) % 3] 1
  have cycle : Function.IsPeriodicPt collatz 3 1 := rfl
  have ev i (hi : 0 < i) : ∀ᶠ k : ℕ in atTop, collatz^[3 * k] i = b i := by
    refine eventually_atTop.2 ⟨j i, fun k hk => ?_⟩
    rw [show 3 * k = (3 * k - j i) + j i by omega, Function.iterate_add_apply, hj i hi,
      ← cycle.iterate_mod_apply, show (3 * k - j i) % 3 = (2 * j i) % 3 by omega]
  refine ⟨b, fun i hi => ⟨?_, fun c => ⟨fun hc => ?_, fun e => e ▸ ev i hi⟩⟩, fun n _ => ?_⟩
  · dsimp [b]
    have := Nat.mod_lt (2 * j i) (by decide : 0 < 3)
    interval_cases (2 * j i) % 3 <;> decide
  · obtain ⟨_, u, v⟩ := (hc.and (ev i hi)).exists
    exact u.symm.trans v
  · filter_upwards [(eventually_all_finset (Finset.Icc 1 n)).2 fun i hi => ev i (Finset.mem_Icc.mp hi).1] with k hk
    simpa [term] using Finset.sum_congr rfl (fun i hi => congrArg Nat.cast (hk i hi))
