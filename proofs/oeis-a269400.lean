import OMAStatements.S_oeis_a269400

-- Original disproof: @IgorReszczynski (#58220); finite-certificate shortening: @adamwoodland-personal (#87048).
-- Uses the statement's P directly to avoid repeating its polynomial condition.
open OMA.S_oeis_a269400

set_option synthInstance.maxSize 2000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a269400.main) := fun h => by
  have k : ∀ w < 16, ∀ x < 16, ∀ y < 16, ∀ z < 16,
      P 231 w x y z → (w, x, y, z) = (5, 11, 2, 9) := by
    intro w hw
    interval_cases w <;> simp only [P, and_imp] <;> decide +kernel
  have : a 231 = 1 := by
    rw [a, Set.ncard_eq_one]
    refine ⟨(5, 11, 2, 9), Set.ext fun ⟨w, x, y, z⟩ => ⟨fun hp => ?_, ?_⟩⟩
    · apply k <;> first | exact hp | nlinarith [hp.2.1]
    · rintro ⟨⟩; exact ⟨by decide, rfl, 309, rfl⟩
  rcases (h 231 (by decide)).2 this with hk | ⟨_ | k, hk⟩ | ⟨k, hk⟩ <;> simp [pow_succ] at hk <;> omega
