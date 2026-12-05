import OMAReductions.R_Erdos665_erdos_665_R1

-- Credit: @Oceanswave
/-! Pairwise-balanced-design reconstruction and `Real.sqrt` squaring bridge
(`Erdos665.erdos_665.R1.H1`). -/

open Filter

theorem OMA.solution : OMA.R_Erdos665_erdos_665_R1.H1 := by
  rintro ⟨C, N, hC1, hN⟩
  refine ⟨(C : ℝ), by exact_mod_cast (by omega : 0 < C), ?_⟩
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨H, hblocks, hpair⟩ := hN n hn
  refine ⟨H, ⟨fun e he => (hblocks e he).1, ?_⟩, ?_⟩
  · intro S hScard
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hScard
    obtain ⟨e, ⟨heH, hxe, hye⟩, huniq⟩ := hpair x y hxy
    refine ⟨e, ⟨heH, ?_⟩, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · intro e' ⟨he'H, hsub⟩
      exact huniq e' ⟨he'H, hsub (Finset.mem_insert_self x {y}),
        hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩
  · intro e he
    obtain ⟨_, hlt_n, hsq⟩ := hblocks e he
    refine ⟨hlt_n, ?_⟩
    have hsq_r : (n : ℝ) < ((e.card : ℝ) + (C : ℝ)) ^ 2 := by exact_mod_cast hsq
    have hsqrt : Real.sqrt (n : ℝ) < (e.card : ℝ) + (C : ℝ) :=
      (Real.sqrt_lt' (by positivity)).mpr hsq_r
    linarith
