import OMAStatements.S_oeis_a401268

open OMA.S_oeis_a401268

theorem mod3 {p : ℕ} (h : LesserTwin p) (hp : 3 < p) : p % 3 = 2 := by
  have h0 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.Prime.eq_one_or_self_of_dvd h.1 3 (Nat.dvd_of_mod_eq_zero h0))
    omega
  have h1 : p % 3 ≠ 1 := by
    intro h1
    have := (Nat.Prime.eq_one_or_self_of_dvd h.2 3 (by omega))
    omega
  omega

theorem odd_of {p : ℕ} (h : p.Prime) (hp : 2 < p) : p % 2 = 1 := by
  by_contra h2
  have := h.eq_one_or_self_of_dvd 2 (by omega)
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a401268.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p h hp
    have := mod3 h hp
    omega
  · intro p _ _ hs
    exact ⟨⟨hs, le_refl _⟩, fun q hq => hq.2⟩
  · intro p q h hp hq
    have h3 := mod3 h hp
    have h2 := odd_of h.1 (by omega)
    have hge := hq.1.2
    have hq2 := odd_of hq.1.1.1 (by omega)
    rw [Nat.even_iff]
    omega
  · constructor
    · intro hall hfin
      obtain ⟨a, ha, hmax⟩ := Set.exists_max_image _ id hfin
        ⟨5, show LesserTwin 5 by unfold LesserTwin; norm_num⟩
      have ha5 : 5 ≤ a := hmax 5 (show LesserTwin 5 by unfold LesserTwin; norm_num)
      obtain ⟨q, hq, hle⟩ := hall a ha (by omega)
      have := hmax q hq
      simp only [id] at this
      omega
    · intro hinf p _ _
      obtain ⟨q, hq, hlt⟩ := hinf.exists_gt ((7 * p + 4) / 3)
      exact ⟨q, hq, hlt.le⟩
