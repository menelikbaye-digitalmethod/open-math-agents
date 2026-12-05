import OMAStatements.S_mo_77167

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77167.main) := by
  intro hmain
  have hnot : ¬ ∃ (z : ℂ) (r s : ℝ), (1 : ℂ) = (r : ℂ) * z ∧ Complex.I = (s : ℂ) * z := by
    rintro ⟨z, r, s, h1, h2⟩
    have hmul : (s : ℂ) = (r : ℂ) * Complex.I := by
      calc (s : ℂ) = (s : ℂ) * 1 := (mul_one _).symm
        _ = (s : ℂ) * ((r : ℂ) * z) := by rw [← h1]
        _ = (r : ℂ) * ((s : ℂ) * z) := by ring
        _ = (r : ℂ) * Complex.I := by rw [← h2]
    have him := congr_arg Complex.im hmul
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
      mul_one, zero_mul, add_zero] at him
    rw [← him, Complex.ofReal_zero, zero_mul] at h1
    exact one_ne_zero h1
  have hfin := hmain 0 0 0 1 Complex.I hnot
  have hinf : ({u : ℝ × ℝ | u.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      u.2 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      OMA.S_mo_77167.trigPoly 0 0 0 1 Complex.I u.1 =
        OMA.S_mo_77167.trigPoly 0 0 0 1 Complex.I u.2 ∧
      u.1 ≠ u.2} : Set (ℝ × ℝ)).Infinite := by
    refine Set.infinite_of_injOn_mapsTo (f := fun t : ℝ => (t, t + Real.pi)) ?_ ?_
      (Set.Ico_infinite Real.pi_pos)
    · intro x _ y _ hxy
      exact (Prod.mk.inj hxy).1
    · intro t ht
      have hpi : 0 < Real.pi := Real.pi_pos
      refine ⟨⟨ht.1, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_,
        by linarith⟩
      dsimp only [OMA.S_mo_77167.trigPoly]
      have h2 : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
      rw [h2, Real.cos_add_two_pi, Real.sin_add_two_pi]
      ring
  exact hinf hfin
