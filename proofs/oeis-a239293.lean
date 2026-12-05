import OMAStatements.S_oeis_a239293

theorem OMA.solution : type_of% @OMA.S_oeis_a239293.main := by
  intro n hn
  have h0 : (n : ℤ) ≡ -1 [ZMOD (n + 1 : ℕ)] := (Int.modEq_iff_dvd.2 (by simp)).symm
  have h1 := h0.pow (n + 1)
  constructor
  · intro (h : sInf _ = _)
    obtain ⟨-, hc, hm⟩ := h ▸ Nat.sInf_mem (Nat.nonempty_of_sInf_eq_succ h)
    refine ⟨Nat.not_even_iff_odd.1 fun he => ?_, hc⟩
    rw [he.neg_one_pow] at h1
    obtain rfl : n = 1 := (hm.symm.trans (by exact_mod_cast h1)).eq_of_lt_of_lt (by omega) (by omega)
    exact hc.2 Nat.prime_two
  · rintro ⟨ho, hc⟩
    rw [ho.neg_one_pow] at h1
    exact IsLeast.csInf_eq ⟨⟨by omega, hc, by exact_mod_cast h1.trans h0.symm⟩, fun _ h => h.1⟩
