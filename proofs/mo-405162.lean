import OMAStatements.S_mo_405162

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_405162.main := by
  refine ⟨⟨0, -(4 : ℝ) ^ ((1 : ℝ) / 3), ?_⟩, fun p hp => ?_⟩
  · have h : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linear_combination -h
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨t, ht, -⟩ := hensels_lemma (p := p)
      (F := 4 * X ^ 4 + (p : ℤ_[p][X]) * X ^ 2 + X + (p : ℤ_[p][X]) ^ 4) (a := 0) (by
        simpa [derivative_pow] using inv_lt_one_of_one_lt₀ (one_lt_pow₀ (Nat.one_lt_cast.2 hp.one_lt) (by norm_num)))
    have h2 := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) ht
    norm_num [show ((4 : ℤ_[p]) : ℚ_[p]) = 4 from rfl] at h2
    have t0 : (t : ℚ_[p]) ≠ 0 := by
      rintro h
      simp [h, hp.ne_zero] at h2
    refine ⟨p / t, 1 / t, ?_⟩
    field_simp
    linear_combination h2
