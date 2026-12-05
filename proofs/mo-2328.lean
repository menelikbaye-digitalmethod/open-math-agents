import OMAStatements.S_mo_2328

theorem OMA.solution : type_of% @OMA.S_mo_2328.main := by
  constructor
  · intro f
    refine ⟨f 1, ?_, ?_⟩
    · intro x
      simpa only [smul_eq_mul, mul_one, mul_comm] using map_rat_smul f x (1 : ℚ)
    · intro q h
      simpa using (h 1).symm
  · let S : Submodule ℤ ℚ := (Algebra.linearMap ℤ ℚ).range
    have hs : (1 : ℚ) ∈ S := ⟨1, by simp⟩
    have hhalf : (1/2 : ℚ) ∉ S := by
      rintro ⟨z,hz⟩
      change (z : ℚ) = 1/2 at hz
      have hh : ((2*z : ℤ) : ℚ) = 1 := by
        push_cast
        linarith
      have hn : 2*z = 1 := by exact_mod_cast hh
      omega
    refine ⟨S, ?_, ?_⟩
    · intro h
      rw [h] at hs
      simpa only [Submodule.mem_bot, one_ne_zero] using hs
    · intro h
      apply hhalf
      rw [h]
      exact Submodule.mem_top
