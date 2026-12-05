import OMAReductions.R_oeis_a055940_R1
-- Step oeis-a055940.R1.H3: hypothesis H3 of reduction oeis-a055940.R1
-- Credit: @muhuuh

theorem OMA.solution : OMA.R_oeis_a055940_R1.H3 := by
  intro h2 hinf
  have hmono : StrictMono (fun m : ℕ => (5 * m + 1) * (20 * m + 13)) := by
    intro a b hab
    dsimp only
    nlinarith
  have hinj : Set.InjOn (fun m : ℕ => (5 * m + 1) * (20 * m + 13))
      {m : ℕ | (5 * m + 1).Prime ∧ (20 * m + 13).Prime} :=
    fun a _ b _ hab => hmono.injective hab
  refine Set.Infinite.mono ?_ (Set.Infinite.image hinj hinf)
  rintro _ ⟨m, ⟨hp, hq⟩, rfl⟩
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · norm_num at hp
    · exact h
  exact h2 m hm hp hq
